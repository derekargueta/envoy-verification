namespace EnvoyVerification.GaugeAdjust

abbrev Word := BitVec 64

def adjust (child add sub : Word) :=
  if add > sub then child + (add - sub)
  else if add < sub then child - (sub - add)
  else child

theorem net_delta (child add sub : Word) :
    adjust child add sub = child + add - sub := by
  unfold adjust
  split
  · simp only [BitVec.sub_toAdd, BitVec.add_assoc]
  · rename_i notGreater
    split
    · rw [BitVec.sub_toAdd child, BitVec.neg_sub, BitVec.sub_toAdd]
      ac_rfl
    · rename_i notLess
      have eq : add = sub := BitVec.le_antisymm (BitVec.not_lt.mp notGreater)
        (BitVec.not_lt.mp notLess)
      simp [eq, BitVec.add_sub_cancel]

theorem commute (child a b c d : Word) :
    adjust (adjust child a b) c d = adjust (adjust child c d) a b := by
  simp only [net_delta, BitVec.sub_toAdd]
  ac_rfl

-- GaugeImpl::sub asserts on an underflow. For an integer interpretation,
-- this predicate compares the net decrease with the available child balance.
theorem can_decrease (child add sub : Nat) :
    sub - add ≤ child ↔ sub ≤ child + add := by omega

end EnvoyVerification.GaugeAdjust
