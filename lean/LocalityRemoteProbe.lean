import Std

namespace LocalityRemoteProbe

-- The weights and target share a denominator. Nat subtraction implements the
-- no-transfer case when the existing remote weight already meets the target.
def transfer (localWeight remoteWeight target : Nat) : Nat :=
  min (target - remoteWeight) localWeight

theorem reaches_floor (localWeight remoteWeight target : Nat)
    (feasible : target ≤ localWeight + remoteWeight) :
    remoteWeight + transfer localWeight remoteWeight target = max remoteWeight target := by
  unfold transfer
  rw [Nat.min_eq_left (by omega : target - remoteWeight ≤ localWeight)]
  omega

theorem conserves_weight (localWeight remoteWeight target : Nat) :
    (localWeight - transfer localWeight remoteWeight target) +
      (remoteWeight + transfer localWeight remoteWeight target) = localWeight + remoteWeight := by
  have feasible := Nat.min_le_right (target - remoteWeight) localWeight
  unfold transfer
  omega

theorem positive_local_weight_stays_positive (localWeight remoteWeight target : Nat)
    (localPositive : 0 < localWeight) (belowTotal : target < localWeight + remoteWeight) :
    0 < localWeight - transfer localWeight remoteWeight target := by
  unfold transfer
  rw [Nat.min_eq_left (by omega : target - remoteWeight ≤ localWeight)]
  omega

-- Remote gains use common denominator equal to the total remote host count.
def gainNumerator (moved eligibleHosts : Nat) : Nat := moved * eligibleHosts

theorem splits_entire_transfer (moved hostsA hostsB : Nat) :
    gainNumerator moved hostsA + gainNumerator moved hostsB =
      moved * (hostsA + hostsB) := by
  exact (Nat.mul_add moved hostsA hostsB).symm

theorem same_gain_per_remote_host (moved hostsA hostsB : Nat) :
    gainNumerator moved hostsA * hostsB = gainNumerator moved hostsB * hostsA := by
  simp only [gainNumerator, Nat.mul_assoc]
  rw [Nat.mul_comm hostsA hostsB]

theorem empty_remote_gets_no_gain (moved : Nat) :
    gainNumerator moved 0 = 0 := Nat.mul_zero moved

end LocalityRemoteProbe
