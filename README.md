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
