import Std

namespace LeastRequestCount

def effective (limit active pending : Nat) (countPending : Bool) : Nat :=
  if countPending then
    if limit - pending < active then limit else active + pending
  else active

theorem counted_is_saturating (limit active pending : Nat) (pendingFits : pending ≤ limit) :
    effective limit active pending true = min limit (active + pending) := by
  unfold effective
  simp only [if_true]
  split <;> omega

theorem disabled_ignores_pending (limit active pending : Nat) :
    effective limit active pending false = active := rfl

theorem pending_never_reduces_load (limit active pending : Nat)
    (activeFits : active ≤ limit) (pendingFits : pending ≤ limit) :
    active ≤ effective limit active pending true := by
  rw [counted_is_saturating limit active pending pendingFits]
  omega

theorem more_pending_never_reduces_load (limit active before after : Nat)
    (ordered : before ≤ after) (fits : after ≤ limit) :
    effective limit active before true ≤ effective limit active after true := by
  rw [counted_is_saturating limit active before (Nat.le_trans ordered fits),
      counted_is_saturating limit active after fits]
  omega

def denominator (limit count : Nat) : Nat :=
  if count = limit then count else count + 1

theorem denominator_is_saturating_successor (limit count : Nat) (fits : count ≤ limit) :
    denominator limit count = min limit (count + 1) := by
  unfold denominator
  split <;> omega

theorem counted_denominator_positive (limit active pending : Nat)
    (positive : 0 < limit) (fits : pending ≤ limit) :
    0 < denominator limit (effective limit active pending true) := by
  rw [counted_is_saturating limit active pending fits,
      denominator_is_saturating_successor _ _ (Nat.min_le_left _ _)]
  omega

-- For bias one the denominator is the only term that changes for a fixed host weight.
theorem more_pending_cannot_increase_weight (limit weight active before after : Nat)
    (ordered : before ≤ after) (fits : after ≤ limit) :
    weight * denominator limit (effective limit active before true) ≤
      weight * denominator limit (effective limit active after true) := by
  rw [counted_is_saturating limit active before (Nat.le_trans ordered fits),
      counted_is_saturating limit active after fits,
      denominator_is_saturating_successor _ _ (Nat.min_le_left _ _),
      denominator_is_saturating_successor _ _ (Nat.min_le_left _ _)]
  apply Nat.mul_le_mul_left
  omega

end LeastRequestCount
