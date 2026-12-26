namespace EnvoyVerification.HistogramTimespan

inductive Unit where
  | nanoseconds | microseconds | milliseconds | null

def ticks (unit : Unit) (ns : Nat) : Nat :=
  match unit with
  | .nanoseconds => ns
  | .microseconds => ns / 1000
  | .milliseconds => ns / 1000000
  | .null => 0

def elapsed (start now : Nat) : Nat := (now - start) / 1000000

def complete (unit : Unit) (start now : Nat) (samples : List Nat) : List Nat :=
  ticks unit (now - start) :: samples

theorem elapsed_matches_millisecond_sample (start now : Nat) (samples : List Nat) :
    (complete .milliseconds start now samples).head? = some (elapsed start now) := rfl

theorem micros_coarsen_to_elapsed (start now : Nat) :
    ticks .microseconds (now - start) / 1000 = elapsed start now := by
  simp [ticks, elapsed, Nat.div_div_eq_div_mul]

theorem micros_bound (ns : Nat) :
    1000 * ticks .microseconds ns ≤ ns ∧ ns < 1000 * (ticks .microseconds ns + 1) := by
  have h := Nat.mod_add_div ns 1000
  have hr := Nat.mod_lt ns (by decide : 0 < 1000)
  simp only [ticks]
  omega

theorem sample_monotone (unit : Unit) (start before after : Nat) (h : before ≤ after) :
    ticks unit (before - start) ≤ ticks unit (after - start) := by
  cases unit <;> simp only [ticks] <;> omega

theorem completion_preserves_history (unit : Unit) (start now : Nat) (samples : List Nat) :
    (complete unit start now samples).tail = samples := rfl

end EnvoyVerification.HistogramTimespan
