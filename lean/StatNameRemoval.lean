import Std

namespace StatNameRemoval

structure Span where
  left : Nat
  right : Nat

def Span.valid (span : Span) : Prop := span.left ≤ span.right

def Span.contains (span : Span) (position : Nat) : Prop :=
  span.left ≤ position ∧ position < span.right

def Span.touches (a b : Span) : Prop :=
  a.left ≤ b.right ∧ b.left ≤ a.right

instance (a b : Span) : Decidable (a.touches b) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _))

def Span.hull (a b : Span) : Span :=
  ⟨min a.left b.left, max a.right b.right⟩

theorem hull_valid {a b : Span} (aValid : a.valid) :
    (a.hull b).valid := by
  have leftRight : a.left ≤ a.right := aValid
  change min a.left b.left ≤ max a.right b.right
  omega

theorem hull_contains_iff {a b : Span} (touching : a.touches b) (position : Nat) :
    (a.hull b).contains position ↔ a.contains position ∨ b.contains position := by
  have ⟨leftTouch, rightTouch⟩ := touching
  change (min a.left b.left ≤ position ∧ position < max a.right b.right) ↔
    (a.left ≤ position ∧ position < a.right) ∨ (b.left ≤ position ∧ position < b.right)
  omega

def covers (position : Nat) : List Span → Prop
  | [] => False
  | head :: tail => head.contains position ∨ covers position tail

def insert (incoming : Span) : List Span → List Span
  | [] => [incoming]
  | head :: tail =>
    if incoming.touches head then insert (incoming.hull head) tail else head :: insert incoming tail

theorem insert_contains_iff (spans : List Span) (incoming : Span) (position : Nat) :
    covers position (insert incoming spans) ↔ incoming.contains position ∨ covers position spans := by
  induction spans generalizing incoming with
  | nil => simp [insert, covers]
  | cons head tail ih =>
    by_cases touching : incoming.touches head
    · simp [insert, touching, ih, hull_contains_iff touching, covers, or_assoc]
    · simp [insert, touching, covers, ih]
      exact or_left_comm

theorem empty_covers_nothing (atByte position : Nat) :
    ¬ (Span.mk atByte atByte).contains position := by
  change ¬ (atByte ≤ position ∧ position < atByte)
  omega

end StatNameRemoval
