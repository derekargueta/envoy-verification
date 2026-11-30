namespace EnvoyVerification.EdfWarmStart

-- Strictly before the ideal cutoff: complete rounds at an equal positive weight.
def rounds (p n : Nat) := (p - 1) / n

theorem remaining_eq (p n : Nat) (hp : 0 < p) :
    p - rounds p n * n = (p - 1) % n + 1 := by
  have split := Nat.mod_add_div (p - 1) n
  unfold rounds
  rw [Nat.mul_comm] at split
  omega

theorem correction_bound (p n : Nat) (hp : 0 < p) (hn : 0 < n) :
    1 ≤ p - rounds p n * n ∧ p - rounds p n * n ≤ n := by
  rw [remaining_eq p n hp]
  have := Nat.mod_lt (p - 1) hn
  omega

theorem next_host (p n later : Nat) (hp : 0 < p) :
    ((p - rounds p n * n) + later) % n = (p + later) % n := by
  have lower : rounds p n * n ≤ p := by
    have h := Nat.div_mul_le_self (p - 1) n
    unfold rounds
    omega
  calc
    _ = ((p - rounds p n * n + later) + rounds p n * n) % n := by simp
    _ = _ := by congr 1; omega

-- For an integer weight w, target = P*w. Compare scaled deadlines without division.
theorem strict_quota_brackets (target total : Nat) (positive : 0 < target)
    (nonempty : 0 < total) :
    let q := (target - 1) / total
    q * total < target ∧ target ≤ (q + 1) * total := by
  have split := Nat.mod_add_div (target - 1) total
  rw [Nat.mul_comm total] at split
  have rem := Nat.mod_lt (target - 1) nonempty
  simp only [Nat.add_mul, Nat.one_mul]
  omega

theorem strict_quota_counts_events (target total event : Nat) (positive : 0 < target)
    (nonempty : 0 < total) :
    event ≤ (target - 1) / total ↔ event * total < target := by
  rw [Nat.le_div_iff_mul_le nonempty]
  omega

-- Sum the strict per-host quotas using the same divisor for every host.
private def quotaSum (p total : Nat) (weights : List Nat) : Nat :=
  (weights.map (fun w => (p * w - 1) / total)).sum

private theorem scaled_quota_bounds (p total : Nat) (weights : List Nat)
    (hp : 0 < p) (ht : 0 < total) (hw : ∀ w ∈ weights, 0 < w) :
    quotaSum p total weights * total + weights.length ≤ p * weights.sum ∧
    p * weights.sum ≤ (quotaSum p total weights + weights.length) * total := by
  induction weights with
  | nil => simp [quotaSum]
  | cons w ws ih =>
    have bounds := strict_quota_brackets (p * w) total
      (Nat.mul_pos hp (hw w (by simp))) ht
    have tails := ih (fun v hv => hw v (by simp [hv]))
    simp only [Nat.add_mul, Nat.one_mul] at bounds tails
    simp only [quotaSum, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.mul_add, Nat.succ_mul] at *
    omega

theorem weighted_correction_bound (weights : List Nat) (p : Nat)
    (hp : 0 < p) (ht : 0 < weights.sum) (hw : ∀ w ∈ weights, 0 < w) :
    let skipped := (weights.map (fun w => (p * w - 1) / weights.sum)).sum
    1 ≤ p - skipped ∧ p - skipped ≤ weights.length := by
  have bounds := scaled_quota_bounds p weights.sum weights hp ht hw
  have lengthPos : 0 < weights.length := by
    cases weights <;> simp_all
  have strict : quotaSum p weights.sum weights * weights.sum < p * weights.sum := by omega
  have lower := Nat.lt_of_mul_lt_mul_right strict
  have upper := Nat.le_of_mul_le_mul_right bounds.2 ht
  unfold quotaSum at lower upper
  dsimp
  omega

end EnvoyVerification.EdfWarmStart
