namespace EnvoyVerification.RestartCounter

abbrev Word := BitVec 64

def total : List Word → Word
  | [] => 0
  | x :: xs => x + total xs

theorem total_append (xs ys : List Word) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x rest ih => simp [total, ih, BitVec.add_assoc]

structure State where
  produced : Word
  own : Word
  child : Word
  pending : Word
  messages : List Word

def Balanced (s : State) :=
  s.child + total s.messages + s.pending = s.own + s.produced

inductive Step : State → State → Prop where
  | parentAdd (s : State) (n : Word) :
    Step s {s with produced := s.produced + n, pending := s.pending + n}
  | childAdd (s : State) (n : Word) :
    Step s {s with own := s.own + n, child := s.child + n}
  | exportDelta (s : State) (positive : s.pending ≠ 0) :
    Step s {s with messages := s.messages ++ [s.pending], pending := 0}
  | exportEmpty (s : State) (empty : s.pending = 0) : Step s s
  | merge (produced own child pending delta : Word) (rest : List Word) :
    Step ⟨produced, own, child, pending, delta :: rest⟩
      ⟨produced, own, child + delta, pending, rest⟩

theorem preserves {s t : State} (step : Step s t) (h : Balanced s) : Balanced t := by
  unfold Balanced at *
  cases step with
  | parentAdd s n =>
    dsimp
    calc
      _ = (s.child + total s.messages + s.pending) + n := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  | childAdd s n =>
    dsimp
    calc
      _ = (s.child + total s.messages + s.pending) + n := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  | exportDelta s _ =>
    simpa [total_append, total, BitVec.add_assoc] using h
  | exportEmpty _ _ => exact h
  | merge => simpa [total, BitVec.add_assoc] using h

inductive Reachable (initialChild : Word) : State → Prop where
  | initial : Reachable initialChild ⟨0, initialChild, initialChild, 0, []⟩
  | next {s t : State} : Reachable initialChild s → Step s t → Reachable initialChild t

theorem conservation {initialChild : Word} {s : State} (reachable : Reachable initialChild s) :
    Balanced s := by
  induction reachable with
  | initial => simp [Balanced, total]
  | next _ step ih => exact preserves step ih

theorem drained {initialChild : Word} {s : State} (reachable : Reachable initialChild s)
    (delivered : s.messages = []) (latched : s.pending = 0) :
    s.child = s.own + s.produced := by
  simpa [Balanced, delivered, latched, total] using conservation reachable

end EnvoyVerification.RestartCounter
