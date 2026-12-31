import Std

namespace SlowStartWeight

-- The shaped time factor and configured floor share a fixed denominator.
def ramp (scaledBase floor shaped : Nat) : Nat :=
  scaledBase * max floor shaped

def effective (eligible : Bool) (elapsed window scale base floor shaped : Nat) : Nat :=
  if eligible && elapsed < window then ramp base floor shaped else base * scale

theorem ramp_bounds (base floor shaped scale : Nat)
    (floorFits : floor ≤ scale) (shapedFits : shaped ≤ scale) :
    base * floor ≤ ramp base floor shaped ∧ ramp base floor shaped ≤ base * scale := by
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
  · apply Nat.mul_le_mul_left
    omega

theorem ramp_monotone (base floor before after : Nat) (ordered : before ≤ after) :
    ramp base floor before ≤ ramp base floor after := by
  unfold ramp
  apply Nat.mul_le_mul_left
  omega

theorem expired_uses_full_weight (elapsed window scale base floor shaped : Nat)
    (expired : window ≤ elapsed) :
    effective true elapsed window scale base floor shaped = base * scale := by
  simp [effective, show ¬elapsed < window by omega]

theorem ineligible_uses_full_weight (elapsed window scale base floor shaped : Nat) :
    effective false elapsed window scale base floor shaped = base * scale := rfl

theorem reaches_full_weight_monotonically (early late window scale base floor first next : Nat)
    (ageOrder : early ≤ late) (shapeOrder : first ≤ next)
    (floorFits : floor ≤ scale) (shapeFits : first ≤ scale) :
    effective true early window scale base floor first ≤
      effective true late window scale base floor next := by
  by_cases still : late < window
  · have earlier : early < window := by omega
    simpa [effective, earlier, still] using ramp_monotone base floor first next shapeOrder
  · by_cases earlier : early < window
    · simpa [effective, earlier, still] using (ramp_bounds base floor first scale floorFits shapeFits).2
    · simp [effective, earlier, still]

end SlowStartWeight
