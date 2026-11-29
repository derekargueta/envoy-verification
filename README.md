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

Set `TLA2TOOLS_JAR` to the downloaded jar. Lean checks the write properties for arbitrary namespace, key, and value types with decidable equality on namespaces and keys. TLC explores two namespaces, two keys, and two values. The positive configuration reached 730 distinct states with all invariants holding.

The negative control moves namespace creation before conversion:

```sh
java -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
  -config tla/EagerInsert.cfg tla/LuaDynamicMetadata.tla
```

Expect TLC to report `RejectedWriteIsAtomic is violated`. In the counterexample, a failed conversion changes the namespace set from empty to containing one namespace, while leaving the fields unchanged. Envoy's pinned implementation already uses the conversion-first ordering.
