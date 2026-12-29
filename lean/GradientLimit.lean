import Std

namespace GradientLimit

def clamp (lower upper value : Nat) : Nat := max lower (min upper value)

theorem clamp_bounds (lower upper value : Nat) (ordered : lower ≤ upper) :
    lower ≤ clamp lower upper value ∧ clamp lower upper value ≤ upper := by
  unfold clamp
  omega

theorem clamp_monotone (lower upper : Nat) {a b : Nat} (ordered : a ≤ b) :
    clamp lower upper a ≤ clamp lower upper b := by
  unfold clamp
  omega

-- A gradient in units of one quarter of the concurrency limit.
def gradient (buffered sample : Nat) : Nat := clamp 2 8 (4 * buffered / sample)

theorem gradient_nonincreasing (buffered : Nat) {fast slow : Nat}
    (positive : 0 < fast) (ordered : fast ≤ slow) :
    gradient buffered slow ≤ gradient buffered fast := by
  exact clamp_monotone 2 8 (Nat.div_le_div_left ordered positive)

-- For work = 4 * limitAfterGradient, this is the squared headroom test for an integer candidate.
def fits (work count : Nat) : Prop :=
  (4 * count - work) * (4 * count - work) ≤ 4 * work

instance (work count : Nat) : Decidable (fits work count) :=
  Nat.decLe _ _

theorem fits_monotone {a b count : Nat} (ordered : a ≤ b) (small : fits a count) :
    fits b count := by
  unfold fits at *
  have delta := Nat.sub_le_sub_left ordered (4 * count)
  exact Nat.le_trans (Nat.mul_le_mul delta delta)
    (Nat.le_trans small (Nat.mul_le_mul_left 4 ordered))

def search (work : Nat) : List Nat → Nat → Nat
  | [], best => best
  | count :: rest, best =>
    search work rest (if fits work count then max best count else best)

theorem search_monotone {a b : Nat} (ordered : a ≤ b) (candidates : List Nat)
    {left right : Nat} (initial : left ≤ right) :
    search a candidates left ≤ search b candidates right := by
  induction candidates generalizing left right with
  | nil => exact initial
  | cons count rest ih =>
    simp only [search]
    apply ih
    by_cases small : fits a count
    · simp only [if_pos small, if_pos (fits_monotone ordered small)]
      omega
    · by_cases large : fits b count
      · simp only [if_neg small, if_pos large]
        omega
      · simpa [small, large] using initial

def nextLimit (lower upper buffered sample current : Nat) (candidates : List Nat) : Nat :=
  clamp lower upper (search (current * gradient buffered sample) candidates 0)

theorem next_limit_bounded (lower upper buffered sample current : Nat)
    (candidates : List Nat) (ordered : lower ≤ upper) :
    lower ≤ nextLimit lower upper buffered sample current candidates ∧
      nextLimit lower upper buffered sample current candidates ≤ upper :=
  clamp_bounds _ _ _ ordered

theorem next_limit_nonincreasing (lower upper buffered current : Nat) (candidates : List Nat)
    {fast slow : Nat} (positive : 0 < fast) (ordered : fast ≤ slow) :
    nextLimit lower upper buffered slow current candidates ≤
      nextLimit lower upper buffered fast current candidates := by
  have workOrder := Nat.mul_le_mul_left current (gradient_nonincreasing buffered positive ordered)
  exact clamp_monotone _ _ (search_monotone workOrder candidates (Nat.le_refl 0))

end GradientLimit
