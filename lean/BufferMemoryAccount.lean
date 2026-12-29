import Std

namespace BufferMemoryAccount

-- Zero means untracked. Positive ranks are the factory's zero-based index plus one.
def rank (classes shift balance : Nat) : Nat :=
  let shifted := balance >>> shift
  if shifted = 0 then 0 else min classes (shifted.log2 + 1)

theorem rank_at_least (classes shift balance k : Nat) :
    k + 1 ≤ rank classes shift balance ↔
      k + 1 ≤ classes ∧ 2 ^ (shift + k) ≤ balance := by
  simp only [rank, Nat.shiftRight_eq_div_pow]
  have quotient : 2 ^ k ≤ balance / 2 ^ shift ↔ 2 ^ (shift + k) ≤ balance := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos shift), Nat.pow_add, Nat.mul_comm (2 ^ shift)]
  by_cases zero : balance / 2 ^ shift = 0
  · rw [← quotient, zero]
    have positive := Nat.two_pow_pos k
    simp [zero, show ¬2 ^ k ≤ 0 by omega]
  · simp only [zero, if_false, Nat.le_min]
    rw [Nat.add_le_add_iff_right, Nat.le_log2 zero, quotient]

theorem rank_monotone {a b : Nat} (classes shift : Nat) (ordered : a ≤ b) :
    rank classes shift a ≤ rank classes shift b := by
  cases size : rank classes shift a with
  | zero => omega
  | succ k =>
    have first : k + 1 ≤ rank classes shift a := by omega
    obtain ⟨valid, threshold⟩ := (rank_at_least classes shift a k).mp first
    have next := (rank_at_least classes shift b k).mpr
      ⟨valid, Nat.le_trans threshold ordered⟩
    omega

def member (current bucket : Nat) : Prop := current ≠ 0 ∧ current = bucket

def relocate (old next bucket : Nat) (present : Prop) : Prop :=
  (present ∧ ¬ member old bucket) ∨ member next bucket

theorem relocate_membership (old next bucket : Nat) (present : Prop)
    (correct : present ↔ member old bucket) :
    relocate old next bucket present ↔ member next bucket := by
  simp [relocate, correct]

end BufferMemoryAccount
