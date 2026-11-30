namespace EnvoyVerification.LuaHistogramUnit

inductive Unit where
  | unspecified | milliseconds | microseconds | nanoseconds | bytes
  deriving DecidableEq

def parse (arg : Option String) : Option Unit :=
  match arg with
  | none => some .unspecified
  | some name =>
    if name = "ms" ∨ name = "milliseconds" then some .milliseconds
    else if name = "bytes" then some .bytes
    else if name = "microseconds" then some .microseconds
    else if name = "nanoseconds" then some .nanoseconds
    else if name = "unspecified" then some .unspecified
    else none

theorem omitted_is_unspecified : parse none = some .unspecified := rfl

theorem supported_names :
    parse (some "ms") = some .milliseconds ∧
    parse (some "milliseconds") = some .milliseconds ∧
    parse (some "bytes") = some .bytes ∧
    parse (some "microseconds") = some .microseconds ∧
    parse (some "nanoseconds") = some .nanoseconds ∧
    parse (some "unspecified") = some .unspecified := by decide

theorem unknown_is_rejected (name : String)
    (unknown : name ≠ "ms" ∧ name ≠ "milliseconds" ∧ name ≠ "bytes" ∧
      name ≠ "microseconds" ∧ name ≠ "nanoseconds" ∧ name ≠ "unspecified") :
    parse (some name) = none := by
  obtain ⟨ms, millis, bytes, micros, nanos, unspecified⟩ := unknown
  simp [parse, ms, millis, bytes, micros, nanos, unspecified]

end EnvoyVerification.LuaHistogramUnit
