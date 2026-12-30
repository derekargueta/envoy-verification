import Std

namespace OrcaOobSessions

inductive Phase where
  | scheduled | streaming | retry
  deriving DecidableEq

def register (existing : Option Phase) : Option Phase :=
  existing.orElse (fun _ => some .scheduled)

def connect : Option Phase → Option Phase
  | some _ => some .streaming
  | none => none

def transientFailure : Option Phase → Option Phase
  | some _ => some .retry
  | none => none

theorem duplicate_preserves_session (phase : Phase) :
    register (some phase) = some phase := rfl

theorem reconnect_does_not_add_session (phase : Option Phase) :
    (connect (transientFailure phase)).isSome = phase.isSome := by
  cases phase <;> rfl

-- Each manager accounts for the difference between its old and new registry sizes.
def adjust (gauge oldSize newSize : Nat) : Nat :=
  if oldSize ≤ newSize then gauge + (newSize - oldSize)
  else gauge - (oldSize - newSize)

theorem adjustment_preserves_shared_count (others oldSize newSize : Nat) :
    adjust (others + oldSize) oldSize newSize = others + newSize := by
  unfold adjust
  split <;> omega

theorem removing_manager_preserves_others (others oldSize : Nat) :
    adjust (others + oldSize) oldSize 0 = others := by
  simpa using adjustment_preserves_shared_count others oldSize 0

theorem replacing_one_manager_count (a b oldA oldB : Nat) :
    adjust (adjust (oldA + oldB) oldA a) oldB b = a + b := by
  rw [Nat.add_comm oldA oldB, adjustment_preserves_shared_count, Nat.add_comm oldB a,
    adjustment_preserves_shared_count]

end OrcaOobSessions
