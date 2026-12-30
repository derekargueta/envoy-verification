import Std

namespace LocalityUtilizationHistory

-- Coefficients are the numerator of alpha and the rest of its denominator.
def blendNumerator (sample previous fresh prior : Nat) : Nat :=
  fresh * sample + prior * previous

theorem convex_bounds (sample previous fresh prior : Nat) :
    (fresh + prior) * min sample previous ≤ blendNumerator sample previous fresh prior ∧
    blendNumerator sample previous fresh prior ≤ (fresh + prior) * max sample previous := by
  unfold blendNumerator
  rw [Nat.add_mul, Nat.add_mul]
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
      (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)),
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
      (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))⟩

theorem unchanged_sample (sample fresh prior : Nat) :
    blendNumerator sample sample fresh prior = (fresh + prior) * sample :=
  (Nat.add_mul fresh prior sample).symm

def update (smooth : Nat → Nat → Nat) (present : Bool) (previous sample : Option Nat) :
    Option Nat :=
  if present then
    match sample, previous with
    | none, old => old
    | some fresh, none => some fresh
    | some fresh, some old => some (smooth fresh old)
  else none

theorem first_sample_seeds (smooth : Nat → Nat → Nat) (sample : Nat) :
    update smooth true none (some sample) = some sample := rfl

theorem staleness_retains_history (smooth : Nat → Nat → Nat) (old : Option Nat) :
    update smooth true old none = old := rfl

theorem removed_locality_reseeds_on_return (smooth : Nat → Nat → Nat)
    (old report : Option Nat) (fresh : Nat) :
    update smooth true (update smooth false old report) (some fresh) = some fresh := rfl

def refresh [DecidableEq α] (smooth : Nat → Nat → Nat) (sites : List α)
    (previous samples : α → Option Nat) (site : α) : Option Nat :=
  update smooth (decide (site ∈ sites)) (previous site) (samples site)

theorem order_does_not_change_history [DecidableEq α] (smooth : Nat → Nat → Nat)
    (before after : List α) (previous samples : α → Option Nat)
    (sameMembers : ∀ site, site ∈ before ↔ site ∈ after) :
    refresh smooth before previous samples = refresh smooth after previous samples := by
  funext site
  simp only [refresh, sameMembers site]

end LocalityUtilizationHistory
