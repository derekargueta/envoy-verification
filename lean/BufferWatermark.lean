import Std

namespace BufferWatermark

def raise (high size : Nat) (latched : Bool) : Bool :=
  latched || decide (high ≠ 0 ∧ high < size)

def clear (high size : Nat) (latched : Bool) : Bool :=
  latched && decide (high ≠ 0 ∧ high / 2 < size)

def reconcile (high size : Nat) (latched : Bool) : Bool :=
  clear high size (raise high size latched)

theorem disabled_clears (size : Nat) (latched : Bool) :
    reconcile 0 size latched = false := by
  simp [reconcile, clear]

theorem above_high_latches {high size : Nat} (latched : Bool)
    (enabled : high ≠ 0) (above : high < size) :
    reconcile high size latched = true := by
  have aboveLow : high / 2 < size := by omega
  simp [reconcile, clear, raise, enabled, above, aboveLow]

theorem at_or_below_low_clears {high size : Nat} (latched : Bool)
    (below : size ≤ high / 2) : reconcile high size latched = false := by
  have notAbove : ¬ high / 2 < size := by omega
  simp [reconcile, clear, notAbove]

theorem between_preserves {high size : Nat} (latched : Bool)
    (lower : high / 2 < size) (upper : size ≤ high) :
    reconcile high size latched = latched := by
  have enabled : high ≠ 0 := by omega
  have notAbove : ¬ high < size := by omega
  simp [reconcile, clear, raise, enabled, lower, notAbove]

def consistent (high size : Nat) (latched : Bool) : Prop :=
  (latched = true → high ≠ 0 ∧ high / 2 < size) ∧
  (latched = false → high = 0 ∨ size ≤ high)

theorem growth_agrees {high oldSize size : Nat} {latched : Bool}
    (before : consistent high oldSize latched) (grows : oldSize ≤ size) :
    raise high size latched = reconcile high size latched := by
  cases latched with
  | false =>
    by_cases crossing : high ≠ 0 ∧ high < size
    · have aboveLow : high / 2 < size := by omega
      simp [raise, reconcile, clear, crossing, crossing.1, aboveLow]
    · simp [raise, reconcile, clear, crossing]
  | true =>
    have ⟨enabled, aboveLow⟩ := before.1 rfl
    have stillAboveLow : high / 2 < size := by omega
    simp [raise, reconcile, clear, enabled, stillAboveLow]

theorem drain_agrees {high oldSize size : Nat} {latched : Bool}
    (before : consistent high oldSize latched) (shrinks : size ≤ oldSize) :
    clear high size latched = reconcile high size latched := by
  cases latched with
  | false =>
    have notCrossing : ¬ (high ≠ 0 ∧ high < size) := by
      rcases before.2 rfl with disabled | below <;> omega
    simp [raise, reconcile, clear, notCrossing]
  | true => simp [raise, reconcile]

def overflowEvent (high overflow size : Nat) (previouslyFired : Bool) : Bool :=
  !previouslyFired && decide (high ≠ 0 ∧ high < size ∧ overflow ≠ 0 ∧ overflow < size)

theorem overflow_stays_silent_after_first (high overflow size : Nat) :
    overflowEvent high overflow size true = false := by
  simp [overflowEvent]

end BufferWatermark
