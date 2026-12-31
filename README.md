# Envoy verification

TLA+ models and Lean proofs for selected behaviors in [upstream Envoy](https://github.com/envoyproxy/envoy).

## Lua dynamic metadata writes

A rejected `streamInfo():dynamicMetadata():set(...)` preserves both namespace membership and field values. A successful write stores the converted value at the requested namespace and key, preserves all other fields, and adds only the target namespace if needed.

| Model operation | Envoy implementation at the pinned revision |
| --- | --- |
| Reject while an iterator is active | [`luaSet` checks the iterator before writing](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/extensions/filters/http/lua/wrappers.cc#L338-L344). |
| Reject if value conversion fails | [`loadValue` runs before the metadata lookup that can create a namespace](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/extensions/filters/http/lua/wrappers.cc#L346-L356). |
| Write a single field | [`mutableMetadataValue` identifies the destination of the converted value](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/extensions/filters/http/lua/wrappers.cc#L354-L356). |

The model takes conversion success or failure and iterator activity as inputs. Its scope is the metadata effect of a single call, repeated over a sequence of calls. Lua stack handling, conversion internals, iterator lifetime, allocation failures, and C++ execution are outside that scope. The correspondence to Envoy is by source inspection.

## Run the checks

Use Java and [TLA+ Tools v1.7.4](https://github.com/tlaplus/tlaplus/releases/tag/v1.7.4), and Lean 4.19.0 (selected by `lean-toolchain` when using Elan). Run from the repository root:

```sh
lean lean/LuaDynamicMetadata.lean
java -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -config tla/LuaDynamicMetadata.cfg tla/LuaDynamicMetadata.tla
```

Set `TLA2TOOLS_JAR` to the downloaded jar. Lean checks the write properties for arbitrary namespace, key, and value types with decidable equality on namespaces and keys. It also proves that removing every rejected attempt from a sequence leaves the final metadata unchanged, the last successful write to a field wins, and successful writes to distinct fields commute. TLC explores two namespaces, two keys, and two values. The positive configuration reached 730 distinct states with all invariants holding.

The negative control moves namespace creation before conversion:

```sh
java -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -config tla/EagerInsert.cfg tla/LuaDynamicMetadata.tla
```

Expect TLC to report `RejectedWriteIsAtomic is violated`. In the counterexample, a failed conversion changes the namespace set from empty to containing one namespace, while leaving the fields unchanged. Envoy's pinned implementation already uses the conversion-first ordering.

## Lua stream-handle route metadata

The [stream-handle metadata helper](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/extensions/filters/http/lua/lua_filter.cc#L114-L135) looks up an explicit namespace exactly. For a default request, the configured name wins when present, and the legacy Lua name is the fallback. A missing route returns the empty default struct. An existing empty struct still counts as a present namespace.

The model represents absence separately from any stored value. The Lean proof handles arbitrary lookup functions, including equal configured and legacy names. The TLC configuration checks 216 states with three distinct namespaces. Its negative control applies legacy fallback to an explicit miss and violates the exact-lookup invariant. Lua wrapper caching and route changes between calls are outside the model.

## Lua histogram units

The [stats wrapper](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/extensions/filters/http/lua/wrappers.cc#L623-L649) defaults an omitted or nil unit to unspecified, accepts the documented strings, and treats `ms` as an alias of `milliseconds`. Lean proves rejection for every other string. TLC checks 11 states, including representative invalid names. Its negative control changes the omitted unit to milliseconds and violates the default-unit invariant. The model starts after Lua argument conversion and covers unit selection before histogram creation.

## Run the whole suite

Put Java and Lean on `PATH` and use the absolute path to the TLA+ jar:

```sh
TLA2TOOLS_JAR=/path/to/tla2tools.jar ./scripts/check.sh
```

The runner checks all Lean files and requires each TLC negative control to fail on its named invariant.

## EDF scheduler peeks and picks

Envoy's [scheduler interface](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/envoy/upstream/scheduler.h#L15-L34) lets callers peek several hosts ahead. In the [EDF implementation](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/common/upstream/edf_scheduler.h#L33-L58), a peek advances the heap and queues the selected host. A pick first scans the queue for a live reservation. Returning that host consumes one reservation without advancing the heap again.

While reservations remain live, the sequence selected from the heap equals the sequence delivered to callers followed by the pending queue. Lean proves this for every finite sequence of successful operations from an empty history, including repeated selections of the same host. TLC checks two hosts and up to five successful heap selections (321 states). A mutation that records a second heap selection when consuming a reservation violates the invariant after one peek and one pick.

Lean separately proves that the queue scan skips any expired prefix, returns the first live host with the exact remaining suffix, and signals fallback when every reservation has expired. Host liveness is an input to this scan. The heap selection itself is abstract, so this proof covers reservation bookkeeping without modeling weights or floating-point deadlines. Envoy's [scheduler tests](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/test/common/upstream/edf_scheduler_test.cc#L137-L180) exercise expiry and consecutive peeks in C++.

## EDF queue ordering

Envoy's [EDF heap entry comparator](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/common/upstream/edf_scheduler.h#L201-L214) gives priority to the earliest deadline, then the lowest insertion counter. Lean proves irreflexivity, transitivity, comparability of distinct key pairs, and FIFO priority for equal deadlines while insertion counters preserve arrival order. The model represents finite deadline comparisons by natural-number ranks. It assumes comparable deadlines and covers the ordering of stored keys. Deadline arithmetic, counter rollover during assignment, and equal-key entries with different host identities are outside the claim.

TLC starts from all 512 subsets of nine possible keys and checks every subsequent pop. Every nonempty queue has an eligible winner. TLC explores 1,023 states and detects a reversed tie-breaker. To check the connection to the implementation, run the following with a local Envoy checkout containing the pinned revision:

```sh
python3 scripts/check-edf-comparator.py /path/to/envoy
```

The script compiles the pinned C++ entry definition and checks its pop order in a standard priority queue for all 720 permutations of six entries. The fixture includes equal deadlines and insertion counts on both sides of the unsigned 64-bit high bit.

## EDF warm starts

[`createWithPicks`](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/common/upstream/edf_scheduler.h#L78-L167) initializes the heap as if a number of picks had already occurred. It reduces the count modulo 429496729, estimates each host's completed picks, then executes the residual picks. The following checks cover different aspects of that calculation.

- **Equal weights.** With a positive reduced pick count P and N hosts, the exact-arithmetic model skips floor((P − 1)/N) complete rounds. Lean proves that one to N residual picks remain and that removing the complete rounds preserves the index of every subsequent host in a round-robin sequence. TLC simulates the deadline heap through the residual picks and two more cycles for one to four hosts and P from zero to twelve. Skipping the residual loop fails with just two hosts and one requested pick.
- **Integer weights.** For positive P, host weight w, and total weight W, the strict quota is floor((P × w − 1)/W). Lean proves that a positive event index k falls inside that quota exactly when k × W < P × w. Summing the quotas across any nonempty list of positive integer weights leaves between one and the host count in residual picks. TLC compares a fast start against repeated picks for three hosts with independently chosen weights from one to three. It checks the earliest deadline through six subsequent picks, allowing the two schedulers to choose different hosts at ties. Adding a round beyond the strict quota violates the pick budget.
- **C++ behavior.** The executable check below compiles the complete pinned scheduler and its interface, using standard assertions. It checks the next two cycles plus one pick against a round-robin oracle in 4,250 equal-weight fixtures. The inputs cover one to ten hosts, five weights, counts zero through 80, and four large counts around the modulus or at UINT32_MAX. A further 5,100 fixtures exercise every ordered unequal triple of weights from one to four over the same pick counts. An integer periodic reference checks each returned host against the deadline at that rank and checks that a host appears only once within a tie.

```sh
python3 scripts/check-edf-warm-start.py /path/to/envoy
```

The mathematical models use exact arithmetic. Envoy snapshots perturbed floating-point weights, corrects rounded floor estimates, and uses the original weight callback for residual picks. The C++ fixtures sample that implementation. A general floating-point error bound remains open.

## Counter latching under concurrent updates

Envoy's [counter interface](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/envoy/stats/stats.h#L138-L149) exposes cumulative and periodic counts. In [CounterImpl](https://github.com/envoyproxy/envoy/blob/70a60076aaa1fb8eb9444c45ee3ad5e5fb740193/source/common/stats/allocator.cc#L152-L166), an add updates the cumulative count and then the pending count with separate atomic operations. A latch exchanges the pending count with zero. A reset clears the cumulative count.

The invariant tracks each issued amount in one of three places: the sum of completed latch returns, pending credit, or the portion of adds between the two atomic updates. A concurrent latch may return before an add reaches its pending update. Lean proves conservation after every finite sequence of modeled operations modulo 2⁶⁴. When pending and in-flight credit are both zero, the sum returned by latches equals the issued amount modulo 2⁶⁴. Reset can interleave at any step. The Lean credit transition permits any word transfer from in-flight to pending, a superset of the transfers chosen by real producers.

TLC models each of two producers separately, using increments of one or two and two-bit counters so that wraparound occurs in short executions. The negative control splits the atomic exchange into a load and a later clear. TLC finds an interleaving that loses credit when a producer updates the pending count between those steps. The correspondence to C++ is by inspection of the integer atomics. The model omits the independent used flag, counter lifetime, and sink delivery after the latch returns.

## Hot-restart gauges and late parent snapshots

In Envoy [a138a38](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/stat_merger.cc#L162-L179), the merger checks the gauge's import mode before writing a snapshot. A child can initialize the gauge as `NeverImport` between those operations. Although initialization clears the stored parent contribution, a previously admitted snapshot can repopulate it. [GaugeImpl::value()](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/allocator.cc#L216) then includes that contribution in the visible count.

The proposed read rule samples the parent value and returns only the child value when the sampled parent is zero or the gauge mode is `NeverImport`. Lean proves that a late write and an early write give the same visible result after promotion, and that an importing gauge still exposes the sum modulo 2⁶⁴. TLC checks 96 states with child and parent values from zero to two. The `UnmaskedGauge` configuration represents the pinned upstream read rule and violates `ChildOnly`. The mode transition is abstracted at completion; the property concerns observations after `NeverImport` takes effect. For sampled 64-bit values the proposed and upstream reads differ exactly when the gauge is NeverImport and the sampled parent is nonzero. In the C++ regression on unpatched a138a38, the child held 7 and a late parent snapshot of 5 yielded 12. Applying the fix yielded 7 in the same test.

## Gauge adjustments

[Gauge::adjust](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/envoy/stats/stats.h) combines an increase and a decrease into at most one child-counter update. Lean proves the three branches implement the net change modulo 2⁶⁴, including when the two amounts cancel. Two completed net adjustments commute arithmetically. For an actual decrease, the child must hold at least the net decrease when the subtraction runs. The arithmetic commutativity result assumes both orders are admissible when applied to the implementation.

TLC checks that an isolated adjustment exposes only the original or final value and finishes at the net value. It explores every admissible adjustment of a two-bit counter, including wrapping increases. A negative control uses separate gross-add and gross-subtract steps. Even when both amounts equal one and the net change is zero, an observer can see the temporary increase. The model abstracts the used flag and assumes a single adjusting writer during the observation.

## Hot-restart counter transfer

A parent sends nonzero latched deltas for used counters, and the child adds each received delta to its counter. The accounting starts at the parent's last pre-restart latch and includes any child value already present. [Protocol](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/server/hot_restart.proto#L70-L76) · [Parent export](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/server/hot_restarting_parent.cc#L266-L279) · [Child merge](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/stat_merger.cc#L77-L104)

Lean proves a 64-bit conservation law throughout a sequence of parent increments, child increments, exports, and merges. The child's visible count plus outstanding messages and unexported parent credit equals its local baseline and increments plus all parent credit produced during the modeled interval. Once drained, the child holds the whole sum. The model assumes one consistently identified counter, no resets, exclusive latching by this exporter, and exactly-once ordered processing of the messages that are delivered. Eventual delivery is a condition of draining. TLC uses two-bit words and space for two outstanding deltas. Its negative control overwrites the child with an incoming delta, losing pre-existing credit.

## Gauge snapshots and merger teardown

For an importing gauge, each parent snapshot replaces the previous parent contribution and adds its name to the merger's cleanup set. Retention removes that name. A subsequent import adds it back, so retaining the hot-restart generation gauge just before releasing the merger matters. Teardown clears only tracked parent contributions. [Pinned merger](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/stat_merger.cc#L10-L20) · [Import and retention](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/stat_merger.cc#L173-L185) · [Child call site](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/server/hot_restarting_child.cc#L242-L250)

Lean proves that bulk cleanup gives the same per-name result in any traversal order, including lists with duplicate names. It also distinguishes retaining after the last snapshot from retaining before another import. TLC interleaves child updates with imports, retention and individual cleanup steps for two names. Clearing every known name at teardown violates the retained-value property. This model assumes a single merger and stable import modes; the separate late-import model covers mode promotion.

For the generation gauge specifically, Lean also proves that a chain of successful handoffs advances the starting generation by the number of restarts modulo 2⁶⁴. Each process increments once, imports its predecessor's final generation at least once, and retains it before closing the merger. Repeating that snapshot any number of times preserves the result. Envoy's integration test checks the concrete example of generation three after epoch one exits, alongside an ordinary gauge whose parent contribution is removed. [Initialization](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/server/hot_restarting_parent.cc#L201-L202) · [Integration assertions](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/integration/hotrestart_test.sh#L249-L264)

## Hot-restart stat-name span round trip

Envoy sends a flat stat name plus inclusive ranges identifying dynamic components. Two adjacent one-part dynamic components must remain distinct from one two-part dynamic component, even though joining the parts gives the same text. [Range encoder](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/symbol_table.cc#L413-L436) · [Range decoder](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/stat_merger.cc#L24-L74)

Lean proves reconstruction of the original ordered sequence of symbolic and dynamic components for arbitrary part values, using well-formed encoder output. The part count supplies enough decoder fuel. As a consequence, identical flat parts and span ranges imply identical component sequences. A dynamic component has one or more parts, each of which can itself be empty. TLC models the streaming decoder one part at a time, including buffering, adjacent spans, and inclusive endpoints. It considers up to three components and two parts per dynamic component. A mutation that treats a one-part dynamic component as symbolic keeps its text but fails the identity check. These models begin with split parts and assume representable span indexes. Envoy's C++ tests additionally exercise the string and symbol-table representation. [Upstream round-trip tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/stat_merger_test.cc#L232-L302)

## Lua timestamp resolution

The [Lua timestamp wrappers](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/extensions/filters/http/lua/lua_filter.cc#L962-L1018) convert a sampled time since the epoch using integer duration casts. For a clock represented in nanoseconds, Lean proves that converting to microseconds and then to milliseconds gives the same count as converting directly to milliseconds, for every signed input. The discarded difference is strictly between −1000 and 1000 microseconds. Both claims compare conversions of a single instant.

TLC checks both APIs’ resolution choices after argument parsing at signed boundary cases. Lean also checks the counts in the upstream fixture. For signed 64-bit nanosecond clocks, the full millisecond range fits within ±9,223,372,036,854, inside binary64’s exact integer range. Microsecond counts can exceed 2⁵³; the string API preserves the decimal count. Its negative control rounds negative milliseconds down, exposing a one-millisecond discrepancy near the epoch. These checks cover the integer counts before decimal formatting or Lua number conversion. [Envoy's timestamp tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/filters/http/lua/lua_filter_test.cc#L3859-L3946)

## Lua route setup refresh

At header processing, the Lua filter assigns the most-specific route configuration from decoder callbacks to its cached pointer, including a null result. It then selects the disabled, named, inline, or default script. A missing named script returns null. The presence of per-route context independently overrides the filter-level context, even if the supplied struct is empty. [Selection and context](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/extensions/filters/http/lua/lua_filter.h#L749-L778) · [Named lookup](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/extensions/filters/http/lua/lua_filter.h#L544-L553)

Lean proves the resolved route supersedes any earlier sequence of resolutions, including when a null result restores both defaults. It also proves script selection and context selection are independent. TLC explores repeated refreshes and calls that preserve the cache. Its negative control keeps an old override when the resolver returns no route. This model treats the most-specific resolver result as input and equates no route with an inherited script and absent context for purposes of the two observations.

## Lua VM gauge and shared ownership

A successful registry lookup returns a reference to an existing setup. On a miss, constructing a setup charges the VM gauge before checking Lua initialization status, and destroying it subtracts the same stored amount. Thus a rejected script can contribute transiently during construction and unwinding. [Registry](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/extensions/filters/http/lua/lua_filter.cc#L269-L300) · [Construction and destruction](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/extensions/filters/http/lua/lua_filter.cc#L302-L365)

Lean proves that across construction, sharing, release, and final destruction, the gauge equals the sum of the stored contributions of live setups modulo 2⁶⁴. TLC tracks three configuration slots, two registry keys, and a temporary reference for failed construction. Charging the gauge again on a cache hit breaks the invariant. These models cover accounting at the atomic gauge updates, assuming each owner operates on its actual setup and the gauge is dedicated to these contributions. At fixed setup liveness, Lean also proves that sweeping expired weak entries and publishing one fresh setup preserves every other key’s observable lookup. Registry-key computation and Lua parsing are abstract inputs. All ten upstream shared-VM tests passed on the pinned source with the staged stats fix. [C++ tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/filters/http/lua/lua_filter_test.cc#L5100-L5330)

## Lua stats argument validation

The Lua stats wrapper checks the signed result of `luaL_checkinteger` before casting to an unsigned amount or calling a metric mutator. This applies to counter add, gauge add, gauge subtract, gauge set, and histogram recording. [Pinned C++ wrappers](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/extensions/filters/http/lua/wrappers.cc#L546-L609)

Lean proves that deleting rejected calls from a sequence of separate invocations preserves the resulting metric state. Accepted calls apply the requested update, with 64-bit word arithmetic and a trace of recorded samples. TLC checks the same rejection boundary for two-bit words, arguments from −2 to 2, and at most two histogram samples. The negative control applies the unsigned mutation before reporting the error.

The input is the integer after Lua argument conversion. The models describe calls on existing metrics and assume Envoy's preconditions for successful native mutations, including subtracting only available child gauge credit. They omit metric creation, the used flag, and histogram sink behavior. All 12 upstream Lua stats-wrapper tests passed in the pinned checkout, including success and negative-argument errors at the Lua entry points. The assertions in the negative-argument tests check the error messages. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/filters/http/lua/wrappers_test.cc#L1927-L2267)

## Recent stats lookup retention

`RecentLookups` retains the most recently used **distinct names**, with counts for the current residency of each name. A hit increments the existing count and moves the name to the front. Insertion into a full cache evicts the least recently used name. Shrinking capacity discards the oldest retained entries and preserves the aggregate count. Clearing resets the aggregate count, while lookups at zero capacity still increment it. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/recent_lookups.cc) · [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/recent_lookups_test.cc#L42-L101)

Lean proves the capacity bound, placement of the touched key, and preservation of other entries when the front key is hit. It also exhibits a concrete mismatch with the pinned header's wording: after lookups of `a`, `b`, and `b` at capacity two, both names are retained. An event-count window would retain only `b`. The existing upstream tests likewise expect repeated lookups to share one entry. [Pinned header](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/recent_lookups.h#L13-L43)

TLC checks the list-and-count model against an independent timestamp oracle through hits, misses, resizing, and clearing. The finite instance uses three keys and five successive lookups between clears. Evicting the most recent name on insertion instead violates the oracle. The proof models observe retained names and counts and abstract the C++ storage and 64-bit counter overflow.

## Histogram timespan recording

Envoy captures a monotonic start time when constructing a histogram timespan. Reading `elapsed()` returns milliseconds. Calling `complete()` records the elapsed duration in the target histogram's unit, or zero for a null histogram. Each explicit completion records a sample. Destroying a timespan does not record one. [Implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/timespan_impl.cc#L9-L55) · [Timespan interface and start time](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/timespan_impl.h#L10-L32)

Lean proves monotonic sample counts, the microsecond truncation bounds, and agreement between direct millisecond conversion and conversion through microseconds at the same clock instant. TLC checks observations, completion, and destruction with a finite monotonic clock, including exact unit boundaries and repeated completion. The model explores 22,896 distinct states. The negative control rounds microseconds up and violates the interval defining truncation. The models assume representable elapsed durations and cover only successfully constructed timespans. Envoy's C++ tests also cover rejection of non-time histogram units. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/timespan_impl_test.cc#L22-L82)

## Custom stat namespace stripping

Envoy splits the stat name at its first dot and removes that first component only if it is registered. A name with no dot yields no match, and a trailing dot can yield a present but empty suffix. Lean proves that the decision depends only on the first component and that appending to the suffix preserves the decision. TLC models registrations and lookups with up to three components, including empty components and similar names. Its negative control consults the final separator and breaks the first-component contract. The model uses split name components and assumes a serial registration and lookup sequence. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/custom_stat_namespaces_impl.cc#L10-L29) · [Upstream test](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/custom_stat_namespaces_impl_test.cc)

## Deferred stats across configuration reloads

Deferred stats normally initialize on first access. A newly constructed wrapper instead initializes immediately when the shared initialization gauge already records local or inherited setup credit. This preserves an initialized stats block across a same-name reload when the replacement is created before the older wrapper is destroyed. Lean proves the cold and warm constructor decisions and how completed initialization and destruction contribute to the gauge. TLC checks creation, access, destruction, and removal of imported credit across three wrapper slots. Its negative control always defers construction, losing the warm-start guarantee. The model covers completed operations with a shared scope and stable stat identity. Atomic pointer publication and concurrent construction are outside the model. [Pinned wrapper](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/deferred_creation.h#L29-L81) · [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/deferred_creation_stats_test.cc)

## Exponential backoff and odd caps

The intended next jitter window is the lesser of twice the current window and the configured cap. Envoy uses division before multiplication to keep the multiplication in range. The strict comparison with half the cap truncates early when an odd cap is reached from its integer half. With base 2, cap 5, and a fixed random word of 4, upstream returns delays 0, 4, 4. Allowing equality yields 0, 0, 4 because the windows are 2, 4, 5. I verified that the pinned header and implementation match the corresponding blobs on upstream main at the revision linked below. [Upstream implementation](https://github.com/envoyproxy/envoy/blob/3354616d0acbf2f9c40654978d1c12bef4be5b10/source/common/common/backoff_strategy.cc#L13-L19) · [Upstream class and limit](https://github.com/envoyproxy/envoy/blob/3354616d0acbf2f9c40654978d1c12bef4be5b10/source/common/common/backoff_strategy.h#L19-L50)

Lean proves the inclusive guard implements capped doubling without 64-bit overflow and characterizes precisely when it differs from the strict guard. TLC checks advancement, reset, and jitter bounds over small bases, caps, and random words. The strict-guard configuration represents the upstream boundary behavior and fails the window invariant. The C++ check below compiles the checkout's actual class declaration and method definitions with stand-in interfaces and a fixed random value. It returns failure on the upstream version and success after the correction.

```sh
python3 scripts/check-exponential-backoff.py /path/to/envoy
```

## Closed interval values

Lean verifies integer clamping bounds and idempotence, and proves that reflecting an in-range value is bounded, reverses ordering, and is an involution. TLC checks repeated reflection of all clamped inputs across small signed ranges, including degenerate intervals. Omitting the lower offset breaks the range property. The model describes exact arithmetic with representable intermediates. It abstracts floating-point rounding and the C++ endpoint shortcuts, which agree with the reflection formula in exact arithmetic. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/common/interval_value.h#L7-L34)

## Persistent map snapshots

Envoy's persistent hash map shares nodes between versions. An insertion of an existing key preserves its stored value, and erasing an absent key preserves the mapping. Lean proves those contracts, the two inverse operations on a single key, and preservation of a separate snapshot through any finite sequence of writer updates. [Pinned interface and implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/common/persistent_hash_map.h#L21-L87)

TLC compares two versions of a small copy-on-write store with an independent functional map for each version. It checks lookup and size across copies, inserts, and erases. The model clones a shared page before mutation and treats the actual trie path as one abstract page. A negative control overwrites a duplicate key and disagrees with the reference. Atomic reference counts, memory ordering, and hash-trie layout remain outside the models. Envoy's C++ suite exercises the production implementation, including snapshot isolation, deep paths, collisions, and concurrency. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/common/persistent_hash_map_test.cc)

## Lower-bound jitter

The lower-bound retry strategy adds an offset to the configured minimum. Right shift makes the offset window half the minimum rounded down. Lean proves the exact set of attainable integer delays, the enclosing documented upper bound, and a sufficient condition for the sum to fit in an unsigned 64-bit word. For every delay in the integer window, its offset from the minimum is itself a random word that yields that delay. The model assumes a minimum of at least two and that the modeled integer result fits the C++ representation. It makes no claim about the probabilities of the outcomes. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/common/backoff_strategy.cc#L23-L33)

TLC checks delay bounds and reachability for minimums from two through eleven and 32 possible random words at each minimum. Rounding the half-window up for an odd minimum stays within the documented real-valued range, but breaks the exact integer range used by Envoy. The upstream tests use deterministic random words to exercise the low and high endpoints. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/common/backoff_strategy_test.cc#L86-L100)

## Compiled string map dispatch

Envoy groups keys by length, narrows candidates at selected byte positions, and compares the entire key at a leaf. Lean proves that length and byte filtering preserves exact lookup across any sequence of branch positions. It also proves that the final comparison rejects a different key even when there is only one candidate. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/common/compiled_string_map.h#L34-L112)

TLC compares candidate narrowing with direct lookup for all tables over the seven strings of length zero through two on a two-byte alphabet, with two possible present values. The mutation omits the zero-length bucket and fails for a stored empty key. I also compiled the pinned C++ header against the same 2,187 input tables and checked 26,244 lookups, including additional misses. Both existing upstream tests passed. The models cover a single compilation of unique keys with valid branch positions and abstract the heuristic and node representation used to choose those positions. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/common/compiled_string_map_test.cc)

## Inline map storage and lookup

Envoy routes registered names to inline slots and other names to a dynamic map. The generic lookup checks dynamic storage first. Lean proves that routed writes preserve the storage condition that makes this lookup agree with direct handle lookup, and that updating or removing a value refines the corresponding functional map operation. It also proves that insertion preserves an existing value and returns it on a duplicate. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/common/inline_map.h#L198-L383)

TLC checks lookups, partitioning, and size across inserts, erases, and clears, for every registration subset of three keys. It tracks a default-valued entry separately from an absent entry. The negative control stores a default value but skips incrementing the inline count, breaking the size invariant. The models assume a finalized descriptor and handles obtained from that descriptor. They abstract the representation of slots and the lifetime of references returned by the C++ map. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/common/inline_map_test.cc)

## Allocator metric catalog and sink membership

The allocator deduplicates counters, gauges, and text readouts by name within each metric kind. Installing a sink predicate builds the sink sets from the existing catalog. Subsequent registrations and removals update both views. Lean proves that sink membership equals the live entries selected by a fixed predicate through any sequence of registrations and removals after installation. [Pinned registration and sink filtering](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/allocator.cc#L323-L467) · [Pinned deletion paths](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/stats/allocator.cc#L469-L511)

TLC models three names and three metric kinds, arbitrary fixed eligibility, and installation before or after entries exist. Dropping a metric from the catalog without removing its sink membership violates the invariant. The model covers completed catalog changes and the explicit-predicate path. It assumes stable eligibility for a registered metric and abstracts reference lifetimes, callback behavior, and the fallback iteration used without a predicate. Seven relevant upstream tests passed, covering duplicate names and sink iteration. [Upstream allocator tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/allocator_test.cc)

## Histogram bucket conservation

Envoy converts cumulative histogram counts to disjoint buckets by subtracting adjacent counts. It computes the overflow count as the total sample count minus the final cumulative bucket. Lean proves that the disjoint buckets telescope and, with that overflow count, sum to the sample count for any nondecreasing sequence of cumulative counts bounded by the total.

TLC checks all combinations of zero to two samples in three modeled finite buckets and one overflow bucket. The negative control includes the last finite bucket again in overflow, which double-counts its samples. This represents the boundary overlap addressed by already-merged Envoy PR #49649. The proof covers arithmetic over valid cumulative counts and abstracts the histogram library's estimates and unit conversions. A standalone C++ check compiled the current upstream differencing method and overflow formula. All 6,561 input vectors with counts from zero through eight matched the original disjoint counts. [Upstream bucket differencing and overflow calculation](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/common/stats/histogram_impl.cc#L34-L42) · [Upstream fix](https://github.com/envoyproxy/envoy/pull/49649)

## Histogram settings precedence

Bucket boundaries and bin counts each use the first matching rule that specifies the requested field. A rule defining only bins leaves bucket selection to later rules or the default. Lean proves that appending later rules preserves an existing winner and supplies a result only when the earlier rules left that field unset. Its input is the matcher result for one stat name.

TLC independently picks the lowest eligible index for each field, comparing it with the first-match scan for up to three rules. Stopping at a match that omits the queried field breaks the rule. Envoy's focused settings tests exercise default selection, overlapping prefixes, and independently configured fields. [Pinned implementation](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/common/stats/histogram_impl.cc#L132-L164) · [Settings tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/histogram_impl_test.cc#L31-L121)

## OpenTelemetry histogram aggregation

The aggregator groups histogram data by resource, metric name, and attributes. Within a group it merges only points with identical explicit boundaries and compatible bucket-vector lengths. It sums the bucket counts and sample count, skips empty delta batches, and uses the first nonempty batch's extrema when a cumulative point was initially empty. [Current upstream merge](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/extensions/stat_sinks/open_telemetry/open_telemetry_impl.cc#L120-L165)

Lean proves conservation and shape for the sum of compatible points. It also proves that a boundary mismatch preserves the original point and that the extrema of a nonempty merged point enclose samples from either input. TLC models one group, two boundary configurations, and sample histories of at most five values. Its independent history oracle detects an omitted overflow contribution on a subsequent merge. The proofs assume valid input points and representable integer sums. Floating-point accumulation and request serialization are outside their scope.

A standalone C++ harness compiled the current upstream merge method against deterministic histogram fixtures and lightweight interfaces. It passed all 144 cases, checking bucket counts, empty batches, mismatched boundaries, extrema, and isolation across resources and attributes.

## OpenTelemetry request batching

Envoy checks the request's point count before adding a point. A positive limit causes a full request to be sent before another point is accepted. A zero limit leaves the request unbounded. A filtered input can trigger a flush of a full request but does not advance the point count. The final send skips empty requests. [Current upstream batching](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/extensions/stat_sinks/open_telemetry/open_telemetry_impl.cc#L179-L196) · [Final send](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/extensions/stat_sinks/open_telemetry/open_telemetry_impl.cc#L354-L359)

Lean proves that an arbitrary sequence of accepted and filtered points, followed by a flush, preserves accepted points in order and emits only nonempty batches that respect the configured limit. TLC checks the same properties for up to seven inputs and limits from zero to three. A mutation that flushes only after the request is already over its cap violates the limit. The model covers batch accounting and callback payloads at handoff. It treats metric serialization and transport as separate from that accounting.

A C++ harness compiled the current upstream request preparation and send methods against a lightweight request type and verified all 4,608 combinations of acceptance masks, limits, and optional intermediate flushes. It checked both the flattened sequence and the count of points in each emitted request. [Existing upstream streamer tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/stats_sinks/open_telemetry/open_telemetry_impl_test.cc#L2495-L2567)

## OpenTelemetry flush timestamp windows

On each flush, Envoy passes the previous snapshot time as the delta start and the sink creation time as the cumulative start. The first flush uses creation time for both. The sink updates the previous snapshot time after the flusher returns, even if no point was emitted. Every point in that flush uses the current snapshot time as its end. Gauges leave the start field at its default. [Current upstream sink](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/extensions/stat_sinks/open_telemetry/open_telemetry_impl.h#L539-L555) · [Point timestamp fields](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/extensions/stat_sinks/open_telemetry/open_telemetry_impl.cc#L233-L243)

Lean proves these selection rules, preservation of the cumulative start across earlier flushes, and telescoping of consecutive delta durations through any flush history. TLC models beginning a flush, emitting points, and finishing, with zero or more points per flush. It rejects the mutation that advances the previous snapshot time before assigning the delta start. The formal checks concern the timestamps handed to the export point under sequential flushes. The TLC clock advances monotonically. A standalone harness compiled the current C++ sink and timestamp assignment with lightweight interfaces. It passed all 192 flush windows, including empty flushes, multiple batches, repeated snapshot times, and all three temporalities.

## OpenTelemetry resource registry

The resource registry sorts a conversion's attribute pairs and uses that sequence as the resource's identity. Different conversions can reuse the same index, including the sink resource's reserved index zero. The conversion-and-tag cache is a second lookup path and should resolve to the same attribute identity. [Current upstream registry](https://github.com/envoyproxy/envoy/blob/5fc88c2f52b0aaf4218ccd97c115af996194eba3/source/extensions/stat_sinks/open_telemetry/open_telemetry_impl.cc#L26-L78)

Lean proves that sorting with a total, transitive, antisymmetric comparator produces the same key exactly when two attribute lists are permutations. It also proves that registering a resource preserves earlier IDs and resolving the same canonical key twice reuses its ID. TLC models three conversions, two tag values, a sink resource, and cached resolutions, comparing resource equality against an independent attribute multiset. Skipping attribute sorting can assign two IDs to the same multiset.

A standalone C++ harness compiled the current registry methods with lightweight containers and protobuf interfaces. It passed 512 resource resolutions covering sink reuse, reordered attributes, cache hits, and distinct resource identities. The model treats attribute pairs as ordered values and covers their multiplicities. It abstracts hash behavior, storage lifetime, and sink configuration validation. [Upstream registry tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/stats_sinks/open_telemetry/open_telemetry_impl_test.cc#L2888-L2962)

## Scaled timer queue ordering

Envoy groups activated timers by the duration between the minimum and maximum timeouts. Every timer in one queue uses the same scaled offset, added to its own activation time. The manager appends new activations in clock order and dispatches the expired prefix. [Pinned deadline and queue operations](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/event/scaled_range_timer_manager_impl.cc#L187-L241) · [Dispatch loop](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/source/common/event/scaled_range_timer_manager_impl.cc#L255-L276)

Lean proves that adding a common offset preserves order, that activation and cancellation preserve a sorted queue, and that the expired prefix equals the result of filtering all due entries. TLC interleaves activation, cancellation, clock advances, scale changes and dispatch for a single duration queue. It compares dispatch with an independent filter and catches a mutation that inserts the newest timer at the front.

The proofs assume monotonic activation times, representable deadlines, and callbacks that leave this queue's examined state alone during a dispatch. The scaled offset is an input representing the already-converted duration. The dispatcher clock, floating-point conversion and reentrant callback behavior are outside the model. All 30 tests in Envoy's timer-manager target passed, including scale changes, cancellation and callback behavior. [Upstream tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/event/scaled_range_timer_manager_impl_test.cc)

The tested implementation also matches the current upstream timer-manager source byte for byte. [Latest change to the upstream file](https://github.com/envoyproxy/envoy/blob/5a404d1bbf9245b8c7f2a26d53b75cf2ebaf2765/source/common/event/scaled_range_timer_manager_impl.cc)

## Overload action and timeout scale

An overload action takes the highest state across its resource triggers. A timeout action gives its timer manager the complement of that state. Lean proves the scaled trigger's endpoints and monotonicity on an integer grid, that the folded maximum covers every trigger, and that a saturated trigger forces the inverted timer scale to zero. TLC checks interleaved updates to two scaled triggers and compares the action, timeout scale, and gauges after every update. The model uses integer pressure steps and abstracts floating-point rounding and worker-thread propagation. [Upstream trigger, action aggregation, and timer wiring](https://github.com/envoyproxy/envoy/blob/bc3dc71cdc6745df0f0e4df6f5c02d68e19a09a8/source/server/overload_manager_impl.cc)

The latest upstream action method updates the gauges from the most recently changed trigger. When one resource recovers and another is still saturated, it reports `active=0` and `scale_percent=0` even though the action stays saturated. TLC catches this by enabling `ReportLastTrigger`. A standalone C++ harness compiled the exact upstream update method and the proposed patch with lightweight trigger and gauge interfaces. It found 92 gauge mismatches in 250 transitions upstream and zero with the patch. [Action metric definitions](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/docs/root/configuration/operations/overload_manager/overload_manager.rst#L654-L662)

## Buffer watermark hysteresis

A buffer raises its high-watermark callback only after its length exceeds the high watermark. It stays latched until the length reaches half the high watermark, rounded down, or the watermark is disabled. Lean proves the high and low boundaries, latch retention in between, and why growth needs only the high check and shrinkage only the low check when starting from a consistent state. [Upstream watermark implementation](https://github.com/envoyproxy/envoy/blob/9fba5f25b852044dd04952e119aa8584cbaa2dba/source/common/buffer/watermark_buffer.cc#L125-L168)

TLC checks growth, drain, and watermark reconfiguration against an independent hysteresis rule, including an overflow callback that can fire once per buffer. It rejects a comparison that fires the high callback at equality. The model tracks buffer length and assumes callbacks do not change that buffer while a check is running. It assumes the configured overflow threshold product is representable. The native suite passed all 27 tests, including exact boundary values, moves between buffers, and disabling an unrepresentable overflow threshold. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/buffer/watermark_buffer_test.cc)

## Buffer memory-account size classes

Envoy shifts an account's byte balance by the configured minimum tracking exponent. A zero result stays untracked. Otherwise the highest set bit determines the bucket, capped at the largest class. Lean proves that reaching any class requires exactly the corresponding power-of-two byte threshold and that increasing the balance cannot move an account into a smaller class. It also proves that removing the old membership and adding the new one gives the expected result. [Upstream classification and account updates](https://github.com/envoyproxy/envoy/blob/9fba5f25b852044dd04952e119aa8584cbaa2dba/source/common/buffer/watermark_buffer.cc#L273-L313) · [Upstream bucket operations](https://github.com/envoyproxy/envoy/blob/9fba5f25b852044dd04952e119aa8584cbaa2dba/source/common/buffer/watermark_buffer.cc#L177-L204)

TLC compares cached ranks and bucket sets against independent balance intervals for two accounts and three size classes. It interleaves balance updates and downstream detachment, including balance changes after detachment. Keeping the old bucket membership produces a counterexample. The model assumes valid balance changes and abstracts slice ownership and pressure-triggered stream resets. The pinned source matches upstream, and all 25 native memory-account tests passed, including moves in both directions, saturation in the largest bucket, and unregistering an account. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/buffer/buffer_memory_account_test.cc)

## Upstream priority load allocation

When some upstream capacity is available, Envoy assigns from a 100-point budget in priority order, visiting every healthy slot before visiting degraded slots. It rounds each scaled capacity down and gives any residual load to the first available slot in that order. Lean proves that provisional assignments and unspent load conserve the budget, that the residual is strictly smaller than the number of slots, and that a first-available award gives away the whole residual. [Upstream allocation and rounding](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L229-L280)

TLC checks two priorities with healthy and degraded slots and an eight-point budget. It compares assigned prefixes with separately calculated capacity sums, and checks that unavailable slots get zero. Dropping the rounding residual violates conservation. The model takes availability as input and leaves panic-mode routing, host selection, and the zero-availability fallback outside its scope.

The relevant allocation code matches the pinned checkout. A standalone C++ harness compiled the exact upstream assignment logic with lightweight types and compared 20,735 nonzero availability vectors against the prefix specification, using Envoy's 100-point budget. It found no mismatch. All 26 native load-balancer base tests passed, including the case that gives the rounding point to priority zero. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/load_balancing_policies/common/load_balancer_impl_base_test.cc)

## Upstream priority selection

Envoy maps a hash to a one-based ticket from 1 through 100 and returns the first slot whose cumulative load reaches the ticket. Healthy slots come first, followed by degraded slots with the healthy load still in the running total. Lean proves the exact interval for any slot, including the healthy prefix for a degraded slot, and that a total load of 100 makes the fallback unreachable. [Upstream selector](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L67-L94)

TLC interleaves load changes and hash selection for two healthy and two degraded slots. It checks all load vectors with a total of eight points and compares the selector with a table that repeats each slot according to its weight. Resetting the running total before the degraded pass breaks that agreement. Both models assume a complete load vector and abstract host selection after the priority is chosen.

The selector matches the pinned checkout, where all 26 native load-balancer base tests passed. A standalone C++ harness compiled the exact upstream selector and compared every residue and the maximum 64-bit hash for every four-slot load vector totaling 100. All 17,861,951 selections matched the ticket table. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/load_balancing_policies/common/load_balancer_impl_base_test.cc)

## Total panic and empty priority fallback

When every upstream priority is in panic and hosts remain, Envoy apportions load by total host counts and gives the rounding remainder to the first nonempty priority. Lean proves that the rounded shares fit the budget and that assigning the remainder conserves it. It also proves that a full fallback reset assigns exactly the budget to priority zero, while replacing only the first entry can retain positive load beyond it. [Upstream panic and fallback paths](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L291-L376)

TLC models two priorities, host-count changes, and enabling or disabling panic. It checks conservation, fallback load and cleared panic flags. It treats a nonzero available slot as fully available and abstracts mixed availability, host exclusion and per-host selection. The model of the current fallback violates conservation. The corrected fallback replaces both load vectors and clears the panic flags when panic is disabled.

A standalone C++ harness compiled the exact upstream panic and fallback methods. With two equally weighted unhealthy priorities, disabling panic left healthy load at `[100, 50]` and both panic flags set. Removing the last host from a cluster with prior degraded load retained `[0, 100]` in the degraded vector. The proposed reset produced healthy load `[100, 0]` and degraded load `[0, 0]` in both cases and cleared the flags when panic was disabled.

## Adaptive-concurrency gradient limit

Envoy divides the buffered baseline latency by the sampled latency, clamps the gradient to 0.5 through 2, and multiplies the current concurrency limit by it. It adds square-root headroom before enforcing the configured limits. Lean proves that the discretized update stays within ordered bounds and that a slower sample cannot raise the next limit when the current limit and buffered baseline are held fixed. [Upstream limit calculation](https://github.com/envoyproxy/envoy/blob/b12dbfaae98b3dcc7eafb56e6c725aa3f59d18a4/source/extensions/filters/http/adaptive_concurrency/controller/gradient_controller.cc#L191-L214)

The exact headroom comparison uses quarter units. An integer candidate fits if its excess above the scaled limit, squared, is at most four times the scaled work. TLC uses positive sample times whose clamped gradients are exact quarter values. It compares potential updates from the same prior limit and rejects a mutation that skips the final clamp. The model assumes representable results and ordered configuration bounds. It abstracts floating-point rounding outside the selected ratios, sampling timers, and concurrent admission.

The pinned calculation matches upstream. A standalone C++ harness compiled the exact upstream method and matched the integer reference for 27,000 updates. All 25 native gradient-controller tests passed. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/filters/http/adaptive_concurrency/controller/gradient_controller_test.cc)

## Minimum-RTT probe lifecycle

An adaptive-concurrency probe saves the current limit and caps it at the probe concurrency, without raising a limit that is already lower. Envoy ignores duplicate probe starts and excludes requests sent before the probe epoch. When enough eligible samples arrive, the controller restores the saved limit. Lean proves the entry and duplicate-entry behavior, the effect of any sequence of eligible samples below the target, and restoration on the completion that reaches the target. [Upstream probe entry and restoration](https://github.com/envoyproxy/envoy/blob/b12dbfaae98b3dcc7eafb56e6c725aa3f59d18a4/source/extensions/filters/http/adaptive_concurrency/controller/gradient_controller.cc#L106-L157) · [Sample epoch check](https://github.com/envoyproxy/envoy/blob/b12dbfaae98b3dcc7eafb56e6c725aa3f59d18a4/source/extensions/filters/http/adaptive_concurrency/controller/gradient_controller.cc#L242-L265)

TLC checks three request identities, a two-sample probe, bounded time, ordinary limit changes outside a probe, and cancellation. It tracks eligible completions independently of the sample counter. Counting a completion from before the epoch breaks the invariant. The model treats sample filtering and recording as one transition. It abstracts admission, histograms, timer scheduling, and synchronization between threads.

All 25 native tests passed on the pinned controller, which matches upstream. The suite covers stale samples, probe caps, restoring the prior limit, and rescheduling. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/filters/http/adaptive_concurrency/controller/gradient_controller_test.cc)

## Adaptive-concurrency admission

Envoy snapshots the limit before checking the number of outstanding requests. A successful compare-and-swap increments the count only when the observed count is below that snapshot and still matches the shared count. Lean proves the successful admission bound, that a retry refreshes the observed count without changing the shared count, and that release preserves the bound. The proof also supports a common upper bound when individual attempts use different limit snapshots. [Upstream admission and release](https://github.com/envoyproxy/envoy/blob/b12dbfaae98b3dcc7eafb56e6c725aa3f59d18a4/source/extensions/filters/http/adaptive_concurrency/controller/gradient_controller.cc#L216-L265)

TLC interleaves three workers' reads, attempts, retries, and releases at fixed limits of one and two. It models spurious CAS failures and checks that the counter equals the number of admitted requests and never exceeds the fixed limit. A deliberately incorrect attempt that increments after a mismatched observation violates the capacity bound. The model assumes exactly one release for each admitted request and abstracts the C++ memory model, limit changes, and retry liveness.

The pinned implementation matches upstream. All 25 native gradient-controller tests passed on a fresh run, including the multithreaded test that pauses a worker before CAS while another worker takes the last place. [Native multithreaded regression](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/filters/http/adaptive_concurrency/controller/gradient_controller_test.cc#L1078-L1117)

## Weighted-locality availability

Envoy removes excluded hosts from each locality's denominator, then multiplies the configured weight by the capped, overprovisioned availability ratio. Lean proves the exact rational upper bound, when the weight is positive, and monotonicity in the eligible host count. It also proves that excluding more unavailable hosts cannot decrease the effective ratio when both denominators are positive. [Upstream effective weight calculation](https://github.com/envoyproxy/envoy/blob/8873877583e66f8ada8dd6d53e51da0189eae901/source/extensions/load_balancing_policies/common/locality_wrr.cc#L84-L106)

TLC checks weights and scheduler membership for healthy and degraded hosts across two localities. It checks the saturated and unsaturated ratios independently by cross multiplication and rejects counting excluded hosts in the denominator. The model assumes aligned locality lists and excludes the ordering of picks within the scheduler.

The pinned calculation matches upstream. A standalone C++ harness compiled the exact upstream method and matched 29,070 cases against the rational reference, including omitted exclusion lists and zero eligible counts. All 10 native weighted-locality tests passed on a fresh run. [Scheduler construction](https://github.com/envoyproxy/envoy/blob/8873877583e66f8ada8dd6d53e51da0189eae901/source/extensions/load_balancing_policies/common/locality_wrr.cc#L28-L69) · [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/load_balancing_policies/common/locality_wrr_test.cc)

## Zone-aware residual routing

When the local zone cannot absorb all demand, Envoy uses an integer ratio for the local share. The residual path assigns each other zone the positive part of its upstream supply minus local demand, builds cumulative capacities, and selects the first capacity strictly above a zero-based ticket. The Lean selector proof now covers these intervals, shows a positive residual pool always gives a valid selection, and proves that a local supply deficit gives a gate strictly below the full scale. [Upstream residual capacity construction](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L543-L610) · [Upstream selection](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L785-L833)

TLC checks three zones at a three-point scale and compares the cumulative selector with an expanded ticket table. It includes the direct route and zero-residual fallback. Accepting a ticket equal to a bucket's upper boundary breaks the match. The model assumes zone routing was enabled, takes rounded supply and demand as inputs, and abstracts the force-local override and host choice within a selected zone.

The pinned residual builder and selector match upstream. A standalone C++ harness compiled their exact routing logic and matched 1,630,818 selections against the reference at the native 10,000-point scale. All 95 native round-robin tests passed on a fresh run. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/load_balancing_policies/round_robin/round_robin_lb_test.cc)

## UDP StatsD batching

Envoy adds a newline between buffered metric lines and flushes the packet before an addition would exceed the byte budget. A line at or above the budget goes directly to the writer while the pending packet stays buffered. Lean proves the packet length formula, that an addition keeps the pending packet within budget, and that a complete flush preserves the input lines with their multiplicities. Direct writes can precede earlier buffered lines. [Upstream batch writer](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L113-L139)

TLC checks four metric identities, byte budgets zero through six, and explicit flushes. It checks packet bounds and line conservation and rejects skipping the separator byte in the admission check. The model assumes nonempty, already-formatted lines, representable lengths, and successful calls to the writer. It abstracts metric selection, tagging, socket errors, and delivery order.

The batching methods are identical in the pinned and current upstream source. A standalone C++ harness compiled the exact methods and checked line conservation and packet sizes for 16,848 batches. All 16 native UDP StatsD tests passed on a fresh run, including buffering, overflow to a second packet, and oversized lines. [Native UDP tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/stats_sinks/common/statsd/udp_statsd_test.cc)

## TCP StatsD gauge traversal and slice rollover

The TCP sink should emit each used regular gauge once and each host gauge once, even if there are no regular gauges. Lean proves that the proposed traversal preserves the host gauge list exactly, including multiplicity and order. It also proves that the current nested traversal emits one copy per regular snapshot entry, including entries whose gauges are unused. TLC checks both traversals and rejects the nested loop. A standalone C++ harness compiled the exact upstream flush method with lightweight metric interfaces. It reported 39 mismatches across 60 snapshots, and zero with the host-gauge loop moved outside the regular loop. [Upstream flush traversal](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L260-L286)

The sink commits the bytes already written before reserving another slice. Lean proves that a line fits after the reservation choice when its byte estimate bounds its encoded size. A second TLC model checks that rollover and final commit preserve line order and stay within each slice's capacity. It rejects reserving only the default size for a larger line. The models abstract byte encoding, the allocator, and connection writes. [Upstream slice operations](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L319-L377)

## StatsD histogram unit conversion

StatsD encodes percent histograms using the fixed-point percent scale and the histogram suffix. Other samples use the timer suffix. When unit scaling is enabled, nanoseconds and microseconds are divided by 1,000,000 and 1,000 respectively. Lean proves equality of the exact rational result across equivalent time units, including submillisecond samples. TLC checks dispatch and both transport choices against a separate nanosecond reference. It rejects truncating fractional timers and, using an illustrative four-bit signed range, narrowing an unscaled TCP sample. The model abstracts floating-point arithmetic and decimal formatting. [Upstream conversion and UDP dispatch](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L46-L64) · [UDP histogram output](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L140-L167)

The current TCP sink converts raw samples to a signed duration before formatting. Lean proves that the upper half of the unsigned range becomes negative under that conversion. An extracted upstream C++ handler produced `-1` for `18446744073709551615`; preserving the unsigned sample emitted the original value. The native regression failed before the fix and passed with it. All 11 tests in the patched pinned TCP target passed, as did all 16 tests in the pinned UDP target. [Upstream TCP path](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L289-L308)

## StatsD tag precedence and placement

Current upstream StatsD emits fixed tags first, omitting any whose names are present on the metric, and then emits the metric tags in their original order. Lean proves fixed-tag precedence and that metric tags are preserved as a suffix. It also proves that empty or disabled tags leave no delimiter. TLC checks precedence and placement for DogStatsD and Graphite, and rejects leaving a shadowed fixed tag in the output. [Upstream tag assembly and placement](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/extensions/stat_sinks/common/statsd/statsd.cc#L168-L227)

A standalone C++ harness used the exact upstream merge and message builder with lightweight string helpers and matched 256 lines against the format reference. The pinned UDP suite tests DogStatsD and Graphite formatting. Current upstream's fixed-tag behavior is covered by its newer test source and the standalone harness. The models assume tag text will be passed through as supplied and abstract the transport. [Upstream fixed-tag tests](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/test/extensions/stats_sinks/common/statsd/udp_statsd_test.cc#L534-L592)

## StatsMatcher fast and slow decisions

Envoy moves case-sensitive prefixes ending in a dot into the symbolic fast path. The prefix can match the entire symbolic name or a leading sequence of its tokens. A dynamic token in that sequence cannot satisfy a symbolic-prefix comparison. Lean proves that the comparison matches exactly when the symbolic tokens are a prefix, and that the fast result and slow fallback together implement the configured inclusion or exclusion predicate. [Upstream matcher](https://github.com/envoyproxy/envoy/blob/e9803678a290905a3b44a40468604308f541373f/source/common/stats/stats_matcher_impl.cc#L46-L107) · [Symbolic comparison](https://github.com/envoyproxy/envoy/blob/0c067a3ab6e826216e7f3c165d8c771f4b283fe5/source/common/stats/symbol_table.cc#L194-L218)

TLC compares the token-by-token result with a prefix slice and checks the combined predicate for inclusive and exclusive modes, with and without slow matches. It rejects a mutation that denies fast inclusion hits. The models take the string matcher's result as input and abstract regex execution, configuration parsing, and symbol interning.

The pinned implementation matches upstream. A standalone C++ harness compiled the exact decision and prefix methods with lightweight token and matcher interfaces. All 4,080 decisions matched the combined predicate. All 28 native StatsMatcher tests passed on a fresh run. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/stats_matcher_impl_test.cc)

## Stat-name byte removal

Tag extractors mark half-open byte spans for removal from the stat name. Envoy merges overlapping or adjacent spans, then copies the intervening pieces of the original name. Lean proves that a merged hull covers exactly the bytes covered by its two touching inputs and that repeated insertion preserves the union of the removed positions. TLC checks canonical interval storage and exact coverage for every sequence of insertions over six byte positions. Keeping adjacent spans separate violates the canonical representation. [Upstream interval insertion](https://github.com/envoyproxy/envoy/blob/5a6591ac4875558fefb374dfe01e24a60bf1f214/source/common/common/utility.h#L616-L664) · [Byte removal](https://github.com/envoyproxy/envoy/blob/2aa8287adb223f0facf4adca3f0ac39f81e20e21/source/common/common/utility.cc#L690-L705) · [Tag extraction caller](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/common/stats/tag_producer_impl.cc#L135-L159)

The models assume in-range byte spans and abstract regex matching and how the extractor chooses each span. The pinned interval and byte-removal methods match upstream. A standalone C++ harness compiled those exact methods and compared 11,520 updates against a byte-by-byte reference, including the rendered stat name. All 55 native utility tests and all 12 native tag-producer tests passed.

## Duplicate stat-tag extractors

Envoy visits unprefixed extractors first and then the bucket for a stat name's first dotted component. When extractors share a tag name, the first successful extractor contributes its value and removal span. A failed extractor does not reserve the name. Lean proves that behavior for one tag name, including the path that skips duplicate bookkeeping for a singleton. TLC checks up to three registrations across two named buckets and the unprefixed group. It compares each emitted extractor with an independent first-success predicate and rejects remembering a failed match. [Upstream registration and visitation](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/common/stats/tag_producer_impl.cc#L100-L160)

The pinned extraction loop matches upstream. A standalone C++ harness compiled the exact registration and traversal methods with scripted extractor outcomes. All 5,184 cases returned the expected tag and removal-span identities. All 12 native tag-producer tests passed. The models take matching outcomes as inputs and abstract regex compilation and byte-span construction. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/common/stats/tag_producer_impl_test.cc)

## Fixed-tag registration

Current upstream Envoy registers fixed tags from the command line before those from bootstrap and keeps the first value for each name. Lean proves that looking up a registered name gives the first occurrence in the combined input and that a command-line value takes precedence over every bootstrap value for that name. TLC checks ordered registration with repeated names and catches a mutation that lets bootstrap replace an existing value. [Upstream registration](https://github.com/envoyproxy/envoy/blob/2219c8e6ddc84c400cce4ccd8002113722c438e2/source/common/stats/tag_producer_impl.cc#L26-L73)

A standalone C++ harness compiled the exact current constructor with lightweight configuration interfaces. All 7,225 command-line and bootstrap pairs matched an independent first-occurrence reference, with non-fixed bootstrap entries mixed in. This behavior was introduced after the pinned Envoy revision. The harness validates the new path and the upstream tests document its contract. The model takes parsed name-value pairs as input and abstracts tag extraction and sink rendering. [Upstream fixed-tag tests](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/test/common/stats/tag_producer_impl_test.cc#L134-L181)

## ORCA endpoint weight fallback

Envoy uses reported weights after the blackout period and through the expiration boundary. Hosts without a usable report get the median usable weight in their priority, or one when no report is usable. Lean proves that the two time boundaries are inclusive and that the rounded average of the two middle weights stays between them and fits in 32 bits. [Upstream report validity](https://github.com/envoyproxy/envoy/blob/fe5a2ca8f1b66cc8a3acaffd10aaa21e9cb3340c/source/extensions/load_balancing_policies/common/orca_weight_manager.h#L100-L116) · [Upstream fallback calculation](https://github.com/envoyproxy/envoy/blob/fe5a2ca8f1b66cc8a3acaffd10aaa21e9cb3340c/source/extensions/load_balancing_policies/common/orca_weight_manager.cc#L171-L235)

TLC compares a partition-based selection with independent rank counting for snapshots of four hosts. It rejects using only the upper middle weight when the usable count is even. The models take report weights and timestamps as inputs and abstract concurrent report updates and the utilization-to-weight calculation.

The pinned implementation matches upstream. A standalone C++ harness compiled the exact weight refresh and validity methods and checked 13,122 snapshots against a sorted median, including maximum unsigned weights. All 34 native ORCA weight-manager tests passed on a fresh run. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/load_balancing_policies/common/orca_weight_manager_test.cc)

## ORCA utilization and report weights

Envoy takes the maximum requested metric from an ORCA report. The runtime preference determines whether that positive result or positive application utilization wins, with CPU utilization as the fallback. Lean proves the preference cases, the output cap, and that raising a nonnegative error penalty cannot raise the exact weight. The weight model multiplies the utilization denominator by QPS before integer division, preserving the rational calculation. [Upstream selection and weight calculation](https://github.com/envoyproxy/envoy/blob/fe5a2ca8f1b66cc8a3acaffd10aaa21e9cb3340c/source/extensions/load_balancing_policies/common/orca_weight_manager.cc#L36-L103) · [Requested metric scan](https://github.com/envoyproxy/envoy/blob/89d485de2bdf741e4c010eccad9539db18e61202/source/common/orca/orca_load_metrics.cc#L45-L95)

TLC checks the preferred signal and verifies the resulting weight against integer quotient bounds. Ignoring the named-metrics preference violates the model. The proofs cover finite, nonnegative inputs under exact arithmetic and abstract floating-point rounding and report parsing.

The pinned calculation matches upstream. A standalone C++ harness compiled the exact metric scan and weight methods and matched 245,760 cases against independent signal and rational weight references, including wildcard and missing metrics. All 38 native ORCA weight and metric tests passed.

## Out-of-band ORCA session accounting

Each ORCA manager keeps at most one session per host object. Adding an already registered host leaves its session intact. Transient failures schedule another connection attempt on the same session. Removing a host, terminating its session, or destroying the manager reduces the shared gauge by the number of registry entries removed. Lean proves duplicate registration is idempotent, reconnect preserves membership, and independent adjustments preserve the sum of the managers' counts. [Upstream session registry and gauge updates](https://github.com/envoyproxy/envoy/blob/0c067a3ab6e826216e7f3c165d8c771f4b283fe5/source/extensions/load_balancing_policies/common/orca_oob_manager.cc#L84-L156)

TLC interleaves operations on two managers with two host identities. It checks that the gauge equals the combined registry size and that destroyed managers retain no entries. Counting a duplicate add breaks the gauge invariant. The models assume serialized lifecycle callbacks and abstract connection and timer details.

The pinned source matches upstream. A standalone C++ harness compiled the exact registry and accounting methods and checked 28,561 operation sequences with lightweight session objects. All 35 native out-of-band ORCA tests passed, including the test for a gauge shared by two managers. [Native tests](https://github.com/envoyproxy/envoy/blob/a138a3833ad86bc082689d14d6a6cf9a02369b5f/test/extensions/load_balancing_policies/common/orca_oob_manager_test.cc)

## ORCA report expiry and recovery

A report received after a refresh has expired the host starts a new blackout period. Reports within an active epoch replace the weight and last-update timestamp while preserving the start of the epoch. A refresh checks blackout before expiry, so it can leave an already stale report in place until the blackout boundary. Lean proves these transitions and the inclusive eligibility window for the first report of an epoch. [Upstream timestamp methods](https://github.com/envoyproxy/envoy/blob/fe5a2ca8f1b66cc8a3acaffd10aaa21e9cb3340c/source/extensions/load_balancing_policies/common/orca_weight_manager.h#L91-L116)

TLC explores serialized reports, refreshes, and time advances across 16 pairs of blackout and expiration durations, including zero and cases where expiry precedes the end of blackout. It compares both the reported weight and the epoch timestamp against an age-based reference. The negative case retains an expired epoch and shows a recovered weight escaping its new blackout period. Concurrent atomic accesses are outside this model.

The pinned source matches the current upstream timestamp methods. A standalone C++ harness compiled those methods and checked 262,144 serialized histories against the reference. All 34 native ORCA weight-manager tests passed.

## Concurrent ORCA reports and weight refreshes

Envoy shares a host's ORCA data across worker threads and the main thread. A valid weight update publishes a weight and two timestamps. The main thread reads that state and may clear the first-report timestamp when a report expires. The upstream methods use separate atomics. A refresh can observe the previous report as expired and then clear the timestamp after publication of a fresh report. The resulting state cannot come from either serial order. [Upstream implementation](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/extensions/load_balancing_policies/common/orca_weight_manager.h#L73-L129)

Lean proves that resetting the epoch before publication starts a new epoch and that resetting after publication differs. TLC explores one report and one refresh, with initial states spanning empty, expired, usable, and blackout cases. It requires the final state and refresh result to agree with one serial order. The split-atomics configuration violates this requirement. The proposed fix protects both operations with the same per-host mutex.

A C++ harness compiled the upstream methods with instrumented atomics and confirmed that an overlapping refresh can discard the fresh report's epoch. It also compiled the patched methods with Abseil's mutex and checked 2,000 concurrent runs against the two serial outcomes.

## Load-aware locality remote probes

When eligible remote hosts exist, the load-aware locality policy can transfer weight from the local locality to reach a configured probe fraction. It allocates each remote locality a share of the transfer proportional to its eligible host count. This also applies after local preference would have assigned all weight to the local locality. The all-overloaded path falls back to host counts. [Upstream weight calculation](https://github.com/envoyproxy/envoy/blob/b4b9841b98a5390aa6f2e8b62fdc4122645def79/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L264-L318)

Lean proves conservation, the remote weight floor, and equal gain per remote host in exact arithmetic. TLC checks nonnegative weights, conservation, the remote floor, proportional gains, and direct-local routing across bounded locality populations and weights. An equal split across remote localities violates the proportional-gain invariant when their eligible host counts differ.

The pinned weight calculation matches upstream. A C++ harness compiled the upstream method and matched 829,440 computations against a rational reference, including stale reports, empty eligible localities, local preference, and the all-overloaded fallback. All 53 native load-aware locality tests passed.

## Load-aware locality utilization history

Envoy smooths fresh locality utilization with an exponentially weighted moving average. A locality's first usable sample seeds the average. When all its reports are stale, the policy retains the average for locality comparisons and uses eligible host count for the base routing weight. The history follows locality identity as the topology changes. A removed locality loses its history. [Upstream history update](https://github.com/envoyproxy/envoy/blob/b4b9841b98a5390aa6f2e8b62fdc4122645def79/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L220-L268)

Lean proves the convex bounds in exact arithmetic and the seed, retention, removal, and reorder rules. TLC checks four refreshes over two slots and three available locality identities, using exactly representable half-weighted samples. The positional-history variant violates the identity invariant. The model treats freshness as an input to the history update.

The pinned source matches upstream. A C++ harness compiled the upstream weight computation and checked 703,040 three-refresh histories against an identity-keyed reference. It included reordered, removed, and returning localities, missing and expired reports, five smoothing factors, and localities with zero eligible hosts. All 53 native load-aware locality tests passed.

## Load-aware locality sampling at the rounded endpoint

The worker samples from cumulative locality weights. Floating-point conversion can make the target equal the total, so the strict upper-bound lookup finds no bucket. Upstream then selected the final locality by index, even when it had zero weight. Selecting the first prefix equal to the total instead finds the final nonempty sampling interval. The subsequent live-child fallback starts at that locality and scans cyclically if the preferred child disappeared. [Upstream lookup and fallback](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L602-L626) · [Upstream sampling](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L747-L778)

Lean proves that an interior ticket selects a positive-weight bucket and that the first prefix at the total has a positive increment. TLC checks endpoint and interior tickets across bounded weight vectors and verifies that wrapped fallback skips no earlier live child. The upstream endpoint rule violates the positive-preference invariant. The model applies that invariant to the weighted preference before the live-child fallback.

A C++ harness compiled the upstream and patched lookup, the upstream random mixing function, and the unchanged fallback. It checked 32,768 weighted picks and all 64 combinations of preferred locality and live-child mask for four localities. The patch corrected 63 endpoint picks that had selected a trailing zero-weight locality.

## Preconnect draw replay

The load-balancer base queues one random draw per allowed peek. An actual pick consumes the oldest queued draw, or asks the generator for a new draw when the queue is empty. Rebuilding dirty priorities clears the queue. The load-aware locality worker applies the healthy-host lookahead limit before it asks for a draw, and reuses that draw for its priority and locality decisions. [Upstream replay](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L395-L407) · [Upstream rebuild](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L130-L141) · [Locality peek](https://github.com/envoyproxy/envoy/blob/b4b9841b98a5390aa6f2e8b62fdc4122645def79/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L780-L795)

Lean proves the lookahead bound, FIFO replay, and the difference between a dirty rebuild and an idle flush. TLC checks draw accounting under bounded lookahead, picks, and capacity-changing rebuilds. A rebuild that preserves queued draws violates the pending-draw invariant. The model follows draws rather than host predictions, which depend on the live routing snapshot and child load balancer.

A C++ harness compiled the pinned-equivalent upstream draw, cap, and dirty-priority rebuild methods. It matched 1,119,744 operation sequences against a separate draw-history reference. All 26 native base load-balancer tests passed.

## Worker locality snapshot projection

A load-aware locality worker projects each advisory weight map onto its current ordering of locality identities, with a separate prefix table for each selection source. A locality missing from the snapshot contributes zero. Membership updates invalidate the cached projection even when the locality count is unchanged, so the next pick can use the same published snapshot with the new order. [Upstream membership sync](https://github.com/envoyproxy/envoy/blob/b4b9841b98a5390aa6f2e8b62fdc4122645def79/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L557-L598) · [Upstream cache and projection](https://github.com/envoyproxy/envoy/blob/b4b9841b98a5390aa6f2e8b62fdc4122645def79/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L717-L745)

Lean proves that reordering preserves projected total weight and that inserting a locality absent from the snapshot inserts a zero-width interval. TLC covers publication, membership changes, and picks across three selection sources. Keeping the index-aligned cache on a same-size membership update violates the live-order invariant.

The pinned implementation matches upstream. A C++ harness compiled the upstream cache refresh and priority sync methods with lightweight host sets. It matched 279,936 histories against an identity-based prefix reference, including missing-priority snapshots, same-size reorders, removals, and empty-delta updates with unchanged membership. All 54 native load-aware locality tests passed.

## Worker locality child membership

Each locality has separate child load balancers for healthy, degraded, and all-host selection. Envoy creates a child when its eligible set first becomes nonempty, reuses it while the set remains nonempty, and destroys it before releasing its priority set when the source empties. Existing children receive the new host list and pointer-identity membership deltas, including updates with empty deltas so they see in-place weight and metadata changes. [Upstream child synchronization](https://github.com/envoyproxy/envoy/blob/b4b9841b98a5390aa6f2e8b62fdc4122645def79/source/extensions/load_balancing_policies/load_aware_locality/load_aware_locality_lb.cc#L479-L538)

Lean proves delta membership, reconstruction, and delivery of an unchanged nonempty list. TLC checks allocation, retained child identity, membership, and update delivery over four refreshes. Skipping empty-delta updates violates the freshness invariant.

The pinned implementation matches upstream. A C++ harness compiled the upstream synchronization method with lightweight child and priority-set stand-ins. It checked 262,144 three-refresh histories, including host order changes, absent eligible slices, attribute refreshes, and child teardown ordering. All 54 native load-aware locality tests passed.

## Least-request active and pending counts

Envoy can count pending requests together with active requests when picking a least-request host. Its weighted path already saturates the subsequent increment used in the bias denominator, but the upstream active-plus-pending sum could wrap before reaching that guard. The proposed fix saturates the request sum at the unsigned limit and preserves the active-only path when pending requests are disabled. [Upstream count and weighted calculation](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/extensions/load_balancing_policies/least_request/least_request_lb.cc#L6-L47)

Lean proves the saturated sum, positive divisor, and monotonicity of bias-one weighting. TLC checks both flag states and all representable inputs at a reduced counter width. Modular addition violates the saturated-sum invariant.

A C++ harness compiled the upstream and patched methods. It confirmed that the upstream sum wraps at the unsigned boundary and checked 131,072 counts and bias-one weights against a 128-bit reference, including values close to zero and the counter maximum.

## Least-request unweighted selection

In the unweighted path, full scan visits every available host and uses a reservoir tie-break among hosts seen at the current minimum. A new lower count resets the tie counter to one. The N-choices path visits a sampled list and keeps the first host encountered at the minimum count. Both paths compare effective request counts. [Upstream selection loops](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/extensions/load_balancing_policies/least_request/least_request_lb.cc#L83-L139)

Lean proves that selecting over a list returns an element with minimum load, independent of how ties are resolved. TLC checks both traversal modes across bounded stable loads and all tie-break outcomes. Keeping the old tie count after discovering a lower load violates the full-scan tie invariant. The model abstracts random draws as inputs and does not measure their distribution.

A C++ harness compiled both upstream loops and matched 524,288 stable-load and random-draw combinations against independent minimum and tie-count references.

## Least-request weights at large bias values

The weighted least-request policy divides the configured host weight by a power of the active-request count plus one. If that power overflows, the upstream calculation returns zero. The EDF scheduler requires a positive weight and uses its reciprocal as an interval. The proposed fix floors the final effective weight after slow start so the reciprocal stays finite and leaves room for deadline accumulation. [Upstream weight calculation](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/extensions/load_balancing_policies/least_request/least_request_lb.cc#L14-L53) · [EDF interval calculation](https://github.com/envoyproxy/envoy/blob/66f759bb083321b51631ba013822462a462fb602/source/common/upstream/edf_scheduler.h#L58-L65)

Lean proves that the floor preserves higher weights and monotonicity, bounds the reciprocal, and leaves exponent headroom over a 64-bit insertion budget. TLC checks a reduced-precision model of weighting and slow start. Returning a rounded-zero weight violates positivity.

A C++ harness compiled the upstream and patched calculations. It exercised 10,400 cases, corrected 5,264 zero weights, and checked that the patched intervals and accumulated interval budgets were finite. The harness supplied slow-start factors directly.

## Slow-start weight ramp

The EDF load balancer applies slow start to a healthy host with a known health-check timestamp while it is inside the configured window. It uses at least one millisecond of elapsed time, shapes the resulting fraction using the aggression parameter, and respects the configured minimum weight. The full weight applies at the window boundary and to hosts outside the slow-start gate. [Upstream slow-start calculation](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L1173-L1209)

Lean proves the bounds and monotonicity of the ramp given a bounded, monotone shaped factor. TLC checks the boundary and floor with exact linear and quadratic curves. Ignoring the configured minimum violates the floor invariant. A C++ harness compared 302,400 calls to the pinned-equivalent upstream methods with an independent time-ramp calculation, covering absent timestamps, health states, aggression, and elapsed-time boundaries. All 53 native least-request tests passed, including its slow-start tests.

## EDF slow-start tracking and expiry rebuild

Envoy tracks the latest observed, still-relevant health timestamp across hosts. A healthy host without a timestamp gets one from the current monotonic time. The tracker can conservatively keep the slow-start path active, but it cannot skip that path while an observed healthy host is still ramping. Lean proves this for a scan of any length. TLC checks time advances and host observations. Ignoring health timestamps supplied by active health checks gives a counterexample. [Upstream tracking and expiry check](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L1011-L1034)

Current upstream also marks EDF schedules built during slow start for a later refresh. When the runtime guard is enabled, the first pick or peek after expiry clears the mark, rebuilds the schedules, and discards queued random draws from the old schedules. Lean proves that the guarded refresh is one-shot without a new mark. TLC checks that picks and peeks cannot carry old draws into the new generation. The expiry rebuild is newer than the pinned checkout. [Upstream rebuild and pick entry points](https://github.com/envoyproxy/envoy/blob/8a5f4513bf27209017ae182df50b3dc460ecf165/source/extensions/load_balancing_policies/common/load_balancer_impl.cc#L1106-L1180)

A standalone C++ harness compiled the upstream tracker, expiry check, and guarded rebuild methods against lightweight clock and scheduler stand-ins. It checked 400,000 histories, including 67 expiry rebuilds. The pinned tracker matches the upstream tracker. All 53 native least-request tests on the pinned implementation passed, including its active health-check slow-start cases.

## Retry-budget request window

Envoy can calculate the retry budget from in-flight requests or a recent-request window. The recent-request counter includes requests whose second atomic update is still pending, the current slot, closed slots, and a slot waiting to be subtracted during expiry. Empty timer slots advance the window just like nonempty slots. [Upstream retry budget](https://github.com/envoyproxy/envoy/blob/8873877583e66f8ada8dd6d53e51da0189eae901/source/common/upstream/resource_manager_impl.h#L176-L247)

Lean proves conservation across request recording, rotation, and expiry. It also proves the minimum and monotonicity of the budget in exact arithmetic. TLC checks interleavings of the split request and expiry updates with one timer callback at a time. Skipping empty slots violates the rolling-window invariant.

The pinned recording and expiry methods match upstream. A C++ harness checked 131,072 operations against a timestamp-based reference using the ten production slots, and checked selection of the in-flight, recent-window, and fixed-budget modes. The native resource-manager test target passed.

## Retry-budget percentage rounding

Envoy's upstream calculation divides the percentage by 100 before multiplying by the request count. Rounding the intermediate ratio can put an integral result below its boundary, so truncating 29 percent of 100 requests can produce 28 retries. The proposed calculation multiplies first and constrains the result before converting it to an unsigned retry limit. [Upstream budget calculation](https://github.com/envoyproxy/envoy/blob/5c9134cb42dcf8296e4bfa0d37911f32ab12df74/source/common/upstream/resource_manager_impl.h#L183-L212)

Lean proves exact whole-hundred boundaries and the lower and upper clamps. TLC uses a reduced fixed-point example to check the effect of early quantization. The model captures the order of operations and does not model all binary64 rounding.

A C++ harness compiled the upstream and proposed methods and compared them against exact rational arithmetic for every quarter-point percentage from zero to 100 and every request count from zero to 4,096. Across 1,642,897 cases, the proposed calculation matched every reference result and corrected 468 early-rounding errors. It also passed the maximum-count and nonnumeric runtime-value checks with floating-point conversion sanitization enabled.

## Circuit-breaker concurrent admission

Envoy checks whether a resource has capacity and increments usage in separate atomic operations. Several workers can pass the check before any increments. For a fixed cap and at most one outstanding positive check per worker, the combined number of active and reserved resources is bounded by the cap plus the worker count minus one. [Upstream resource methods](https://github.com/envoyproxy/envoy/blob/5c9134cb42dcf8296e4bfa0d37911f32ab12df74/source/common/common/basic_resource_impl.h#L25-L37)

Lean proves the bound at reservation time, conservation when a reservation becomes active, and the single-worker case. TLC checks all interleavings with three workers and bounded fixed caps. Allowing a check at capacity violates the bound. The model assumes each resource increment follows a successful check and that releases match acquired resources.

The pinned admission methods match upstream. A C++ harness compiled the upstream resource and verified the derived bound in 400 coordinated three-worker runs. Each run let all workers check one remaining slot before any worker incremented.

## Circuit-breaker limit changes

Envoy samples the resource count and runtime limit in its admission check and increments usage separately. Lowering a limit rejects subsequent checks whose sampled count meets or exceeds the new limit. Usage already acquired remains live, and a successful check based on the old limit may still lead to an increment. [Upstream resource-limit methods](https://github.com/envoyproxy/envoy/blob/8873877583e66f8ada8dd6d53e51da0189eae901/source/common/common/basic_resource_impl.h#L25-L46)

Lean proves the comparison rules for a lower limit and conservation when a previously granted admission becomes active. TLC allows count and limit reads in either order. While the limit is zero, live usage plus outstanding checks that sampled a positive limit and outstanding grants stays within the exposure inherited at closure. Permitting a zero-limit check violates that bound.

The pinned resource methods match current upstream. A C++ harness compiled those methods and checked 512 coordinated close, drain, and reopen histories, including two older admissions committing after closure. All five native basic resource-limit tests passed.

## Resource guard ownership

Envoy's resource guard increments a resource at construction and decrements it at destruction. Copying the underlying guard previously created a second destructor without a second increment. The proposed change deletes copying and leaves ownership transfer to the existing `unique_ptr`. [Upstream resource guard](https://github.com/envoyproxy/envoy/blob/5c9134cb42dcf8296e4bfa0d37911f32ab12df74/envoy/upstream/resource_manager.h#L20-L32)

Lean proves that moving ownership preserves the source charge and releases any destination charge. TLC checks construction, release, and transfer for two ownership slots and two resources. Copying the guard violates the count invariant.

A C++ harness compiled both guard definitions. It confirmed the extra decrement when copying the upstream guard and checked 262,144 ownership histories with the proposed guard. The Envoy call sites inspected hold the guard through a unique pointer.
