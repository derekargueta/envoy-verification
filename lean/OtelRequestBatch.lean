namespace EnvoyVerification.OtelRequestBatch

structure State (Point : Type) where
  sent : List (List Point)
  pending : List Point

def flush {Point : Type} (s : State Point) : State Point :=
  if s.pending.isEmpty then s else ⟨s.sent ++ [s.pending], []⟩

def ordered {Point : Type} (s : State Point) := s.sent.flatten ++ s.pending

def accept {Point : Type} (cap : Nat) (s : State Point) (point : Option Point) :
    State Point :=
  let ready := if cap > 0 ∧ s.pending.length ≥ cap then flush s else s
  match point with
  | none => ready
  | some p => {ready with pending := ready.pending ++ [p]}

theorem flush_preserves_order {Point : Type} (s : State Point) :
    ordered (flush s) = ordered s := by
  unfold flush
  split <;> simp [ordered, List.flatten_append]

theorem accept_preserves_order {Point : Type} (cap : Nat) (s : State Point)
    (point : Option Point) :
    ordered (accept cap s point) = ordered s ++ point.toList := by
  unfold accept
  split
  · cases point with
    | none => simpa using flush_preserves_order s
    | some p =>
      simpa [ordered, List.append_assoc] using
        congrArg (fun xs => xs ++ [p]) (flush_preserves_order s)
  · cases point <;> simp [ordered, List.append_assoc]

theorem all_points_in_order {Point : Type} (cap : Nat) (s : State Point)
    (points : List (Option Point)) :
    ordered (flush (points.foldl (accept cap) s)) = ordered s ++ points.filterMap id := by
  induction points generalizing s with
  | nil => simp [flush_preserves_order]
  | cons p ps ih =>
    cases p <;>
      simp [List.foldl, ih, accept_preserves_order, List.append_assoc, Option.toList]

def valid {Point : Type} (cap : Nat) (s : State Point) :=
  (cap = 0 ∨ s.pending.length ≤ cap) ∧
    ∀ batch ∈ s.sent, batch ≠ [] ∧ (cap = 0 ∨ batch.length ≤ cap)

theorem flush_valid {Point : Type} (cap : Nat) (s : State Point) (h : valid cap s) :
    valid cap (flush s) := by
  unfold flush
  split
  · exact h
  · rename_i nonempty
    refine ⟨Or.inr (Nat.zero_le cap), ?_⟩
    intro batch membership
    simp only [List.mem_append, List.mem_singleton] at membership
    rcases membership with inSent | rfl
    · exact h.2 batch inSent
    · exact ⟨by simpa using nonempty, h.1⟩

theorem accept_valid {Point : Type} (cap : Nat) (s : State Point) (point : Option Point)
    (h : valid cap s) : valid cap (accept cap s point) := by
  unfold accept
  split
  · rename_i full
    have cleared : (flush s).pending = [] := by
      unfold flush
      split
      · rename_i empty
        simpa using empty
      · rfl
    have v := flush_valid cap s h
    cases point with
    | none => exact v
    | some p =>
      refine ⟨Or.inr ?_, v.2⟩
      simp [cleared]
      omega
  · rename_i notFull
    cases point with
    | none => exact h
    | some p =>
      refine ⟨?_, h.2⟩
      simp only [List.length_append, List.length_singleton]
      omega

theorem every_request_valid {Point : Type} (cap : Nat) (s : State Point)
    (points : List (Option Point)) (initial : valid cap s) :
    valid cap (flush (points.foldl (accept cap) s)) := by
  induction points generalizing s with
  | nil => exact flush_valid cap s initial
  | cons p ps ih => exact ih _ (accept_valid cap s p initial)

end EnvoyVerification.OtelRequestBatch
