namespace EnvoyVerification.LuaRouteMetadata

def lookup {Name Value : Type} (route : Option (Name → Option Value))
    (configured legacy : Name) (requested : Option Name) : Option Value :=
  match route, requested with
  | none, _ => none
  | some metadata, some name => metadata name
  | some metadata, none =>
    match metadata configured with
    | some value => some value
    | none => metadata legacy

variable {Name Value : Type}
variable (configured legacy : Name) (metadata : Name → Option Value)

theorem no_route (request : Option Name) :
    lookup (Value := Value) none configured legacy request = none := by
  cases request <;> rfl

theorem explicit_is_exact (name : Name) :
    lookup (some metadata) configured legacy (some name) = metadata name := rfl

theorem configured_wins (value : Value) (present : metadata configured = some value) :
    lookup (some metadata) configured legacy none = some value := by
  simp [lookup, present]

theorem default_falls_back (missing : metadata configured = none) :
    lookup (some metadata) configured legacy none = metadata legacy := by
  simp [lookup, missing]

theorem equal_names_need_no_fallback :
    lookup (some metadata) configured configured none = metadata configured := by
  cases present : metadata configured <;> simp [lookup, present]

end EnvoyVerification.LuaRouteMetadata
