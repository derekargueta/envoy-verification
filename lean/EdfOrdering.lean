namespace EnvoyVerification.EdfOrdering

-- Natural ranks preserve comparisons among the finite deadlines in a heap.
structure Entry where
  deadline : Nat
  insertion : Nat

def lowerPriority (a b : Entry) : Prop :=
  a.deadline > b.deadline ∨ (a.deadline = b.deadline ∧ a.insertion > b.insertion)

theorem irreflexive (a : Entry) : ¬ lowerPriority a a := by simp [lowerPriority]

theorem transitive {a b c : Entry} (ab : lowerPriority a b) (bc : lowerPriority b c) :
    lowerPriority a c := by
  unfold lowerPriority at *
  omega

theorem distinguishes_distinct_entries (a b : Entry) (different : a ≠ b) :
    lowerPriority a b ∨ lowerPriority b a := by
  cases a with
  | mk da ia =>
    cases b with
    | mk db ib =>
      simp [lowerPriority] at *
      omega

theorem fifo_on_ties (a b : Entry) (tie : a.deadline = b.deadline) :
    lowerPriority b a ↔ a.insertion < b.insertion := by simp [lowerPriority, tie]

end EnvoyVerification.EdfOrdering
