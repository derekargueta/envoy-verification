import Std.Tactic.BVDecide
namespace EnvoyVerification.CounterLatch

-- Values are machine words, so conservation includes unsigned wraparound.
abbrev Word := BitVec 64

structure State where
  issued : Word
  value : Word
  inFlight : Word
  pending : Word
  latched : Word

def Conserves (s : State) := s.issued = s.latched + s.pending + s.inFlight

inductive Step : State → State → Prop where
  | beginAdd (s : State) (n : Word) :
    Step s {s with issued := s.issued + n, value := s.value + n, inFlight := s.inFlight + n}
  | credit (s : State) (n : Word) :
    Step s {s with inFlight := s.inFlight - n, pending := s.pending + n}
  | latch (s : State) :
    Step s {s with pending := 0, latched := s.latched + s.pending}
  | reset (s : State) : Step s {s with value := 0}

theorem preserves {s t : State} (step : Step s t) (h : Conserves s) : Conserves t := by
  unfold Conserves at *
  cases step <;> dsimp at * <;> rw [h] <;> bv_decide

inductive Reachable : State → Prop where
  | initial : Reachable ⟨0, 0, 0, 0, 0⟩
  | next {s t : State} : Reachable s → Step s t → Reachable t

theorem conserved {s : State} (h : Reachable s) : Conserves s := by
  induction h with
  | initial => rfl
  | next _ step ih => exact preserves step ih

theorem drained {s : State} (h : Reachable s) (quiet : s.inFlight = 0)
    (empty : s.pending = 0) : s.issued = s.latched := by
  have eq := conserved h
  simpa [Conserves, quiet, empty] using eq

end EnvoyVerification.CounterLatch
