import Std

namespace RetryBudgetPercentage

def exactBudget (percent requests : Nat) : Nat := (percent * requests) / 100

def boundedBudget (floor limit percent requests : Nat) : Nat :=
  min limit (max floor (exactBudget percent requests))

theorem integral_boundary (percent groups : Nat) :
    exactBudget percent (100 * groups) = percent * groups := by
  unfold exactBudget
  rw [Nat.mul_left_comm percent 100, Nat.mul_comm 100]
  omega

theorem bounded_at_both_ends (floor limit percent requests : Nat) (valid : floor ≤ limit) :
    floor ≤ boundedBudget floor limit percent requests ∧
      boundedBudget floor limit percent requests ≤ limit := by
  unfold boundedBudget
  omega

theorem preserves_in_range (floor limit percent requests : Nat)
    (aboveFloor : floor ≤ exactBudget percent requests)
    (belowLimit : exactBudget percent requests ≤ limit) :
    boundedBudget floor limit percent requests = exactBudget percent requests := by
  simp [boundedBudget, Nat.max_eq_right aboveFloor, Nat.min_eq_right belowLimit]

theorem early_quantization_can_lose_a_retry :
    ((29 * 256 : Nat) / 100) * 100 / 256 = 28 ∧ exactBudget 29 100 = 29 := by
  decide

end RetryBudgetPercentage
