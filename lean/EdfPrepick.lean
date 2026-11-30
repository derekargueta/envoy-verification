namespace EnvoyVerification.EdfPrepick

-- A failed weak-pointer lock discards that reservation. Nothing touches the
-- deadline heap until this scan runs out of live reservations.
def scan {Host : Type} (live : Host → Bool) :
    List Host → Option Host × List Host
  | [] => (none, [])
  | h :: rest => if live h then (some h, rest) else scan live rest

theorem skip_expired_prefix {Host : Type} (live : Host → Bool)
    (expired : List Host) (allExpired : ∀ h ∈ expired, live h = false)
    (rest : List Host) :
    scan live (expired ++ rest) = scan live rest := by
  induction expired with
  | nil => rfl
  | cons h tail ih =>
    have dead := allExpired h (by simp)
    simp only [List.cons_append, scan, dead, Bool.false_eq_true, if_false]
    exact ih (fun x hx => allExpired x (by simp [hx]))

theorem first_live_wins {Host : Type} (live : Host → Bool)
    (expired : List Host) (allExpired : ∀ h ∈ expired, live h = false)
    (h : Host) (alive : live h = true) (rest : List Host) :
    scan live (expired ++ h :: rest) = (some h, rest) := by
  rw [skip_expired_prefix live expired allExpired]
  simp [scan, alive]

theorem exhausted_uses_fallback {Host : Type} (live : Host → Bool)
    (queue : List Host) (allExpired : ∀ h ∈ queue, live h = false) :
    scan live queue = (none, []) := by
  simpa using skip_expired_prefix live queue allExpired []

structure History (Host : Type) where
  selected : List Host
  delivered : List Host
  pending : List Host

inductive Step {Host : Type} : History Host → History Host → Prop where
  | peek (s : History Host) (h : Host) :
    Step s {s with selected := s.selected ++ [h], pending := s.pending ++ [h]}
  | direct (selected delivered : List Host) (h : Host) :
    Step ⟨selected, delivered, []⟩ ⟨selected ++ [h], delivered ++ [h], []⟩
  | consume (selected delivered rest : List Host) (h : Host) :
    Step ⟨selected, delivered, h :: rest⟩ ⟨selected, delivered ++ [h], rest⟩

theorem conserves_order {Host : Type} {before after : History Host}
    (step : Step before after) (ordered : before.selected = before.delivered ++ before.pending) :
    after.selected = after.delivered ++ after.pending := by
  cases step <;> simp_all [List.append_assoc]

inductive Reachable {Host : Type} : History Host → Prop where
  | initial : Reachable ⟨[], [], []⟩
  | next {before after : History Host} : Reachable before → Step before after → Reachable after

theorem history_in_order {Host : Type} {s : History Host} (reachable : Reachable s) :
    s.selected = s.delivered ++ s.pending := by
  induction reachable with
  | initial => rfl
  | next _ step ih => exact conserves_order step ih

end EnvoyVerification.EdfPrepick
