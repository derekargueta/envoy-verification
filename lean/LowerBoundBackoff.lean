namespace EnvoyVerification.LowerBoundBackoff

def width (minimum : Nat) : Nat := minimum / 2

def delay (minimum random : Nat) : Nat := minimum + random % width minimum

theorem delay_bounds (minimum random : Nat) (valid : 2 ≤ minimum) :
    minimum ≤ delay minimum random ∧ delay minimum random < minimum + width minimum := by
  have positive : 0 < width minimum := by unfold width; omega
  have offset := Nat.mod_lt random positive
  unfold delay
  omega

theorem every_delay_reachable (minimum desired : Nat)
    (lower : minimum ≤ desired) (upper : desired < minimum + width minimum) :
    delay minimum (desired - minimum) = desired := by
  have small : desired - minimum < width minimum := by omega
  unfold delay
  rw [Nat.mod_eq_of_lt small]
  omega

theorem exact_range (minimum desired : Nat) (valid : 2 ≤ minimum) :
    (∃ random, delay minimum random = desired) ↔
      minimum ≤ desired ∧ desired < minimum + width minimum := by
  constructor
  · rintro ⟨random, rfl⟩
    exact delay_bounds minimum random valid
  · rintro ⟨lower, upper⟩
    exact ⟨desired - minimum, every_delay_reachable minimum desired lower upper⟩

theorem within_documented_upper_limit (minimum random : Nat) (valid : 2 ≤ minimum) :
    2 * delay minimum random < 3 * minimum := by
  have upper := (delay_bounds minimum random valid).2
  unfold width at upper
  omega

theorem no_machine_wrap (minimum random : Nat) (valid : 2 ≤ minimum)
    (fits : minimum + width minimum ≤ 2^64) : delay minimum random < 2^64 := by
  have upper := (delay_bounds minimum random valid).2
  omega

end EnvoyVerification.LowerBoundBackoff
