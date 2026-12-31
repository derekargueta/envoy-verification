import Std

namespace LeastRequestWeightFloor

def boundedWeight (minimum raw : Nat) : Nat := max minimum raw

theorem positive (minimum raw : Nat) (valid : 0 < minimum) :
    0 < boundedWeight minimum raw := by
  unfold boundedWeight
  omega

theorem preserves_representable_weight (minimum raw : Nat) (fits : minimum ≤ raw) :
    boundedWeight minimum raw = raw := Nat.max_eq_right fits

theorem monotone (minimum before after : Nat) (ordered : before ≤ after) :
    boundedWeight minimum before ≤ boundedWeight minimum after := by
  unfold boundedWeight
  omega

theorem reciprocal_is_bounded (ticks minimum raw : Nat) (positiveFloor : 0 < minimum) :
    ticks / boundedWeight minimum raw ≤ ticks / minimum := by
  exact Nat.div_le_div_left (Nat.le_max_left _ _) positiveFloor

-- Binary64 has a minimum positive normal value 2^-1022. The implementation
-- scales that value by 2^64 and bounds deadlines by reciprocal intervals.
theorem deadline_budget_headroom :
    (2 : Nat)^64 * 2^(1022 - 64) < 2^1023 := by native_decide

end LeastRequestWeightFloor
