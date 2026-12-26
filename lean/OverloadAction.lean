import Std

namespace OverloadAction

-- A scaled trigger on a common integer grid, expressed as a numerator with
-- denominator high - low.
def trigger (low high pressure : Nat) : Nat :=
  min (pressure - low) (high - low)

theorem trigger_bounds (low high pressure : Nat) :
    trigger low high pressure ≤ high - low :=
  Nat.min_le_right ..

theorem trigger_endpoints (low high : Nat) :
    trigger low high low = 0 ∧ trigger low high high = high - low := by
  simp [trigger]

theorem trigger_monotone (low high : Nat) {a b : Nat} (h : a ≤ b) :
    trigger low high a ≤ trigger low high b := by
  unfold trigger
  omega

def aggregate (triggers : List Nat) : Nat :=
  triggers.foldr max 0

theorem aggregate_upper (triggers : List Nat) (bound : Nat)
    (bounded : ∀ v ∈ triggers, v ≤ bound) : aggregate triggers ≤ bound := by
  induction triggers with
  | nil => simp [aggregate]
  | cons first rest ih =>
    change max first (aggregate rest) ≤ bound
    exact Nat.max_le.mpr ⟨bounded first (by simp), ih (by
      intro v hv
      exact bounded v (by simp [hv]))⟩

theorem aggregate_covers (triggers : List Nat) (v : Nat) (present : v ∈ triggers) :
    v ≤ aggregate triggers := by
  induction triggers with
  | nil => simp at present
  | cons first rest ih =>
    change v ≤ max first (aggregate rest)
    rcases List.mem_cons.mp present with h | h
    · subst v
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

def timerScale (full : Nat) (triggers : List Nat) : Nat :=
  full - aggregate triggers

theorem timer_scale_at_most_each (full : Nat) (triggers : List Nat) (v : Nat)
    (present : v ∈ triggers) : timerScale full triggers ≤ full - v := by
  have h := aggregate_covers triggers v present
  unfold timerScale
  omega

theorem action_saturation (full : Nat) (triggers : List Nat)
    (bounded : ∀ v ∈ triggers, v ≤ full) (present : full ∈ triggers) :
    aggregate triggers = full ∧ timerScale full triggers = 0 := by
  have equal := Nat.le_antisymm (aggregate_upper triggers full bounded)
    (aggregate_covers triggers full present)
  simp [timerScale, equal]

end OverloadAction
