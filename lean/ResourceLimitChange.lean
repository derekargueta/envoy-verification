import Std

namespace ResourceLimitChange

def accepted (sampledCount sampledLimit : Nat) : Bool := decide (sampledCount < sampledLimit)

theorem lower_limit_cannot_admit_more (count low high : Nat) (lower : low ≤ high)
    (allowed : accepted count low = true) : accepted count high = true := by
  unfold accepted at *
  have below : count < low := of_decide_eq_true allowed
  exact decide_eq_true (Nat.lt_of_lt_of_le below lower)

theorem closed_limit_rejects (count : Nat) : accepted count 0 = false := by
  simp [accepted]

theorem at_or_over_rejects (count limit : Nat) (over : limit ≤ count) :
    accepted count limit = false := by
  simp [accepted, show ¬ count < limit by omega]

theorem closing_does_not_revoke_old_success (count limit : Nat) (before : count < limit) :
    accepted count limit = true ∧ accepted count 0 = false :=
  ⟨decide_eq_true before, closed_limit_rejects count⟩

theorem committing_old_admission_keeps_exposure (used inherited : Nat) (pending : 0 < inherited) :
    used + 1 + (inherited - 1) = used + inherited := by omega

theorem draining_without_new_admissions (used inherited budget : Nat)
    (openExposure : used + inherited ≤ budget) :
    used - 1 + inherited ≤ budget := by omega

end ResourceLimitChange
