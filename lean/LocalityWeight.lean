import Std

namespace LocalityWeight

def denominator (total excluded : Nat) : Nat := 100 * (total - excluded)

def numerator (weight total excluded eligible factor : Nat) : Nat :=
  weight * min (denominator total excluded) (eligible * factor)

theorem bounded (weight total excluded eligible factor : Nat) :
    numerator weight total excluded eligible factor ≤ weight * denominator total excluded :=
  Nat.mul_le_mul_left _ (Nat.min_le_left _ _)

theorem positive_iff (weight total excluded eligible factor : Nat) :
    0 < numerator weight total excluded eligible factor ↔
      0 < weight ∧ excluded < total ∧ 0 < eligible ∧ 0 < factor := by
  have product (x y : Nat) : 0 < x * y ↔ 0 < x ∧ 0 < y := by
    simp [Nat.pos_iff_ne_zero, Nat.mul_eq_zero]
  have minimum (x y : Nat) : 0 < min x y ↔ 0 < x ∧ 0 < y := by omega
  simp [numerator, denominator, product, minimum, Nat.sub_pos_iff_lt, and_assoc]

theorem eligible_monotone (weight total excluded factor : Nat) {fast slow : Nat}
    (ordered : fast ≤ slow) :
    numerator weight total excluded fast factor ≤ numerator weight total excluded slow factor := by
  have availability := Nat.mul_le_mul_right factor ordered
  apply Nat.mul_le_mul_left
  omega

theorem saturated (weight total excluded eligible factor : Nat)
    (enough : denominator total excluded ≤ eligible * factor) :
    numerator weight total excluded eligible factor = weight * denominator total excluded := by
  simp [numerator, Nat.min_eq_left enough]

theorem excluding_unavailable_scales_up (weight total eligible factor : Nat)
    {before after : Nat} (moreExcluded : before ≤ after) :
    numerator weight total before eligible factor * denominator total after ≤
      numerator weight total after eligible factor * denominator total before := by
  let beforeDen := denominator total before
  let afterDen := denominator total after
  let available := eligible * factor
  have shrinks : afterDen ≤ beforeDen := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left moreExcluded _)
  have fraction : min beforeDen available * afterDen ≤ min afterDen available * beforeDen := by
    by_cases below : available ≤ afterDen
    · rw [Nat.min_eq_right below, Nat.min_eq_right (Nat.le_trans below shrinks)]
      exact Nat.mul_le_mul_left available shrinks
    · rw [Nat.min_eq_left (by omega : afterDen ≤ available), Nat.mul_comm afterDen beforeDen]
      exact Nat.mul_le_mul_right afterDen (Nat.min_le_left _ _)
  simpa [numerator, beforeDen, afterDen, available, Nat.mul_assoc] using
    Nat.mul_le_mul_left weight fraction

end LocalityWeight
