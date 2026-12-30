import Std

namespace LeastRequestSelection

-- The full scan visits every host; N choices uses the same minimum update on
-- its sampled list. Which host wins a tie has no effect on the chosen load.
def select (chooseTie : Nat → Bool) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | entry :: rest =>
    match select chooseTie rest with
    | none => some entry
    | some current =>
      if entry.2 < current.2 || (entry.2 == current.2 && chooseTie entry.1)
      then some entry else some current

theorem chosen_minimum (chooseTie : Nat → Bool) (hosts : List (Nat × Nat))
    (picked : Nat × Nat) (selected : select chooseTie hosts = some picked) :
    picked ∈ hosts ∧ ∀ other ∈ hosts, picked.2 ≤ other.2 := by
  induction hosts generalizing picked with
  | nil => simp [select] at selected
  | cons host rest ih =>
    cases tail : select chooseTie rest with
    | none =>
      have empty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons entry more =>
          cases h : select chooseTie more <;> simp [select, h] at tail
          split at tail <;> contradiction
      subst rest
      simp [select] at selected
      subst picked
      simp
    | some current =>
      have ⟨member, minimum⟩ := ih current tail
      simp only [select, tail] at selected
      split at selected
      · rename_i replace
        injection selected with equal
        subst picked
        have le : host.2 ≤ current.2 := by
          simp at replace
          omega
        constructor
        · exact List.mem_cons_self
        · intro other entry
          rcases List.mem_cons.mp entry with same | restEntry
          · subst other
            omega
          exact Nat.le_trans le (minimum other restEntry)
      · rename_i keep
        injection selected with equal
        subst picked
        have le : current.2 ≤ host.2 := by
          by_cases less : host.2 < current.2
          · simp [less] at keep
          · omega
        constructor
        · exact List.mem_cons_of_mem _ member
        · intro other entry
          rcases List.mem_cons.mp entry with same | restEntry
          · simpa [same] using le
          exact minimum other restEntry

def tieCountStep (best ties next : Nat) : Nat :=
  if next < best then 1 else if next = best then ties + 1 else ties

theorem new_minimum_resets_reservoir (best ties next : Nat) (smaller : next < best) :
    tieCountStep best ties next = 1 := by simp [tieCountStep, smaller]

theorem equal_minimum_expands_reservoir (best ties : Nat) :
    tieCountStep best ties best = ties + 1 := by simp [tieCountStep]

end LeastRequestSelection
