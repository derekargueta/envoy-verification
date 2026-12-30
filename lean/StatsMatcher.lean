import Std

namespace StatsMatcher

inductive Result where
  | rejects | matches | noMatch
  deriving DecidableEq

-- The inclusive flag describes the default disposition. A matching rule reverses it.
def fast (inclusive hasSlow prefixMatch : Bool) : Result :=
  if (inclusive || !hasSlow) && (prefixMatch == inclusive) then .rejects
  else if prefixMatch then .matches
  else .noMatch

def decideRejection (result : Result) (inclusive slowMatch : Bool) : Bool :=
  match result with
  | .rejects => true
  | .matches => false
  | .noMatch => slowMatch == inclusive

theorem fast_and_slow_agree (inclusive hasSlow prefixMatch slowMatch : Bool)
    (sound : hasSlow = false → slowMatch = false) :
    decideRejection (fast inclusive hasSlow prefixMatch) inclusive slowMatch =
      ((prefixMatch || slowMatch) == inclusive) := by
  cases inclusive <;> cases hasSlow <;> cases prefixMatch <;> cases slowMatch <;>
    simp_all [fast, decideRejection]

inductive Token where
  | symbolic (key : Nat)
  | dynamic (text : String)
  deriving DecidableEq

def startsWithSymbols : List Nat → List Token → Bool
  | [], _ => true
  | _ :: _, [] => false
  | key :: rest, .symbolic first :: tail => key == first && startsWithSymbols rest tail
  | _ :: _, .dynamic _ :: _ => false

theorem starts_with_symbolic_prefix_iff (keys : List Nat) (name : List Token) :
    startsWithSymbols keys name = true ↔ ∃ suffix, name = keys.map Token.symbolic ++ suffix := by
  induction keys generalizing name with
  | nil => simp [startsWithSymbols]
  | cons key rest ih =>
    cases name with
    | nil => simp [startsWithSymbols]
    | cons first tail =>
      cases first with
      | dynamic text => simp [startsWithSymbols]
      | symbolic actual =>
        simp only [startsWithSymbols, Bool.and_eq_true, beq_iff_eq, ih,
          List.map_cons, List.cons_append, List.cons.injEq, Token.symbolic.injEq]
        constructor
        · rintro ⟨same, suffix, ending⟩
          exact ⟨suffix, same.symm, ending⟩
        · rintro ⟨suffix, same, ending⟩
          exact ⟨same.symm, suffix, ending⟩

end StatsMatcher
