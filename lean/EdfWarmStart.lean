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

end EnvoyVerification.EdfWarmStart
