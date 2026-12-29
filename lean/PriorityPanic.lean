import Std

namespace PriorityPanic

def fallback (budget : Nat) (previous : List Nat) : List Nat :=
  budget :: (previous.drop 1).map (fun _ => 0)

def legacyFallback (budget : Nat) (previous : List Nat) : List Nat :=
  budget :: previous.drop 1

theorem fallback_sum (budget : Nat) (previous : List Nat) :
    (fallback budget previous).sum = budget := by
  have zeros : ((previous.drop 1).map (fun _ : Nat => (0 : Nat))).sum = 0 := by
    generalize previous.drop 1 = rest
    induction rest with
    | nil => rfl
    | cons head tail ih => simp [ih]
  simp only [fallback, List.sum_cons, zeros, Nat.add_zero]

theorem legacy_retains_positive_tail (budget : Nat) (previous : List Nat)
    (stale : 0 < (previous.drop 1).sum) : budget < (legacyFallback budget previous).sum := by
  simp only [legacyFallback, List.sum_cons]
  omega

def share (budget total hosts : Nat) : Nat := budget * hosts / total

def shares (budget total : Nat) (hosts : List Nat) : List Nat :=
  hosts.map (share budget total)

theorem shares_floor_bound (budget total : Nat) (hosts : List Nat) :
    (shares budget total hosts).sum * total ≤ budget * hosts.sum := by
  induction hosts with
  | nil => simp [shares]
  | cons head rest ih =>
    have item := Nat.div_mul_le_self (budget * head) total
    simp only [shares, List.map_cons, List.sum_cons, share, Nat.add_mul, Nat.mul_add] at ih ⊢
    omega

theorem shares_fit (budget : Nat) (hosts : List Nat) (nonempty : 0 < hosts.sum) :
    (shares budget hosts.sum hosts).sum ≤ budget := by
  have bound := shares_floor_bound budget hosts.sum hosts
  exact Nat.le_of_mul_le_mul_right bound nonempty

def award (budget total remainder : Nat) : List Nat → List Nat
  | [] => []
  | count :: rest =>
    if count = 0 then 0 :: award budget total remainder rest
    else (share budget total count + remainder) :: shares budget total rest

theorem award_sum (budget total remainder : Nat) (hosts : List Nat)
    (nonempty : 0 < hosts.sum) :
    (award budget total remainder hosts).sum = (shares budget total hosts).sum + remainder := by
  induction hosts with
  | nil => simp at nonempty
  | cons head rest ih =>
    by_cases empty : head = 0
    · have restNonempty : 0 < rest.sum := by simpa [empty] using nonempty
      simp [award, shares, share, empty, ih restNonempty]
    · simp [award, shares, empty, Nat.add_right_comm]

def totalPanic (budget : Nat) (hosts : List Nat) : List Nat :=
  let total := hosts.sum
  if total = 0 then fallback budget hosts
  else award budget total (budget - (shares budget total hosts).sum) hosts

theorem total_panic_conserves (budget : Nat) (hosts : List Nat) :
    (totalPanic budget hosts).sum = budget := by
  by_cases empty : hosts.sum = 0
  · simp [totalPanic, empty, fallback_sum]
  · have nonempty : 0 < hosts.sum := by omega
    have fits := shares_fit budget hosts nonempty
    simp only [totalPanic, if_neg empty, award_sum _ _ _ _ nonempty]
    omega

end PriorityPanic
