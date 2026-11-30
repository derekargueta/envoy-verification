namespace EnvoyVerification.LuaRouteSetup

inductive Choice (Name Script : Type) where
  | inherit
  | disabled
  | named (name : Name)
  | inlineCode (script : Script)

structure Route (Name Script Context : Type) where
  choice : Choice Name Script
  context : Option Context

variable {Name Script Context : Type}
abbrev Config (N S C : Type) := Option (Route N S C)

-- The outer option indicates whether decoder callbacks are available. Their
-- resolver can return none, replacing a previously cached route.
def refresh (cache : Config Name Script Context)
    (resolved : Option (Config Name Script Context)) :=
  resolved.getD cache

def setup (global : Option Script) (named : Name → Option Script) :
    Config Name Script Context → Option Script
  | none => global
  | some r =>
    match r.choice with
    | .inherit => global
    | .disabled => none
    | .named n => named n
    | .inlineCode s => some s

def context (global : Context) (route : Config Name Script Context) :=
  (route.bind Route.context).getD global

theorem resolved_discards_history (previous : Config Name Script Context)
    (updates : List (Config Name Script Context)) (current : Config Name Script Context) :
    refresh (updates.foldl (fun s r => refresh s (some r)) previous) (some current) =
      current := rfl

theorem missing_named_is_absent (global : Option Script) (named : Name → Option Script)
    (n : Name) (ctx : Option Context) (missing : named n = none) :
    setup global named (some ⟨.named n, ctx⟩) = none := missing

theorem independent_overrides (global : Option Script) (named : Name → Option Script)
    (base : Context) (c d : Choice Name Script) (x y : Option Context) :
    setup global named (some ⟨c, x⟩) = setup global named (some ⟨c, y⟩) ∧
    context base (some ⟨c, x⟩) = context base (some ⟨d, x⟩) := ⟨rfl, rfl⟩

theorem cleared_route_uses_defaults (old : Config Name Script Context) (global : Option Script)
    (named : Name → Option Script) (base : Context) :
    setup global named (refresh old (some none)) = global ∧
    context base (refresh old (some none)) = base := ⟨rfl, rfl⟩

end EnvoyVerification.LuaRouteSetup
