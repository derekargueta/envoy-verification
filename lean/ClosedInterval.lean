namespace EnvoyVerification.ClosedInterval

def clamp (lo hi x : Int) : Int := max lo (min hi x)
def invert (lo hi x : Int) : Int := hi - (x - lo)

theorem clamp_bounds (lo hi x : Int) (valid : lo ≤ hi) :
    lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi := by
  unfold clamp
  omega

theorem clamp_idempotent (lo hi x : Int) (valid : lo ≤ hi) :
    clamp lo hi (clamp lo hi x) = clamp lo hi x := by
  unfold clamp
  omega

theorem invert_bounds (lo hi x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    lo ≤ invert lo hi x ∧ invert lo hi x ≤ hi := by
  unfold invert
  omega

theorem invert_twice (lo hi x : Int) : invert lo hi (invert lo hi x) = x := by
  unfold invert
  omega

theorem invert_reverses_order (lo hi x y : Int) :
    invert lo hi x ≤ invert lo hi y ↔ y ≤ x := by
  unfold invert
  omega

end EnvoyVerification.ClosedInterval
