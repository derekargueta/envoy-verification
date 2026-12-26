namespace EnvoyVerification.ExponentialBackoff

def step (cap next : Nat) : Nat :=
  if next ≤ cap / 2 then 2 * next else cap

theorem matches_exponential_cap (cap next : Nat) :
    step cap next = min (2 * next) cap := by
  unfold step
  split <;> omega

theorem multiplication_is_bounded (cap next : Nat) (bounded : cap < 2^64)
    (doubles : next ≤ cap / 2) : 2 * next < 2^64 := by omega

theorem step_nondecreasing (cap next : Nat) (valid : next ≤ cap) : next ≤ step cap next := by
  rw [matches_exponential_cap]
  omega

theorem delay_bound (next random : Nat) (positive : 0 < next) : random % next < next :=
  Nat.mod_lt _ positive

def oldStep (cap next : Nat) : Nat := if next < cap / 2 then 2 * next else cap

theorem changed_exactly_at_odd_half (cap next : Nat) :
    oldStep cap next ≠ step cap next ↔ next = cap / 2 ∧ cap % 2 = 1 := by
  unfold oldStep step
  split <;> split <;> omega

end EnvoyVerification.ExponentialBackoff
