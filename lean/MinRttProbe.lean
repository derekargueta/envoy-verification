import Std

namespace MinRttProbe

structure State where
  limit : Nat
  saved : Option Nat
  epoch : Nat
  samples : Nat
  deriving DecidableEq

def enter (state : State) (now cap : Nat) : State :=
  match state.saved with
  | some _ => state
  | none => ⟨min state.limit cap, some state.limit, now, 0⟩

def complete (state : State) (target sent : Nat) : State :=
  match state.saved with
  | none => state
  | some previous =>
    if sent < state.epoch then state
    else if target ≤ state.samples + 1 then ⟨previous, none, state.epoch, 0⟩
    else { state with samples := state.samples + 1 }

theorem entry_preserves_limit (state : State) (now cap : Nat) (inactive : state.saved = none) :
    (enter state now cap).saved = some state.limit ∧
      (enter state now cap).limit ≤ state.limit ∧
      (enter state now cap).limit ≤ cap := by
  simp [enter, inactive, Nat.min_le_left, Nat.min_le_right]

theorem duplicate_entry (state : State) (saved now cap : Nat) (active : state.saved = some saved) :
    enter state now cap = state := by
  simp [enter, active]

theorem stale_completion (state : State) (target sent : Nat) (stale : sent < state.epoch) :
    complete state target sent = state := by
  cases active : state.saved <;> simp [complete, active, stale]

theorem collect_below_target (samples : List Nat) (state : State) (target saved : Nat)
    (active : state.saved = some saved)
    (eligible : ∀ sent ∈ samples, state.epoch ≤ sent)
    (below : state.samples + samples.length < target) :
    samples.foldl (fun probe sent => complete probe target sent) state =
      { state with samples := state.samples + samples.length } := by
  induction samples generalizing state with
  | nil => simp
  | cons sent rest ih =>
    have fresh : ¬ sent < state.epoch := by
      have := eligible sent (by simp)
      omega
    have notDone : ¬ target ≤ state.samples + 1 := by
      simp only [List.length_cons] at below
      omega
    have one : complete state target sent = { state with samples := state.samples + 1 } := by
      simp [complete, active, fresh, notDone]
    rw [List.foldl_cons, one]
    have thisStep : state.samples + 1 + rest.length < target := by
      simp only [List.length_cons] at below
      omega
    rw [ih {state with samples := state.samples + 1} active
      (fun sent member => eligible sent (List.mem_cons_of_mem _ member)) thisStep]
    simp [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] <;> omega

theorem completes_at_target (state : State) (target sent previous : Nat)
    (active : state.saved = some previous) (fresh : state.epoch ≤ sent)
    (reaches : target ≤ state.samples + 1) :
    complete state target sent = ⟨previous, none, state.epoch, 0⟩ := by
  simp [complete, active, Nat.not_lt.mpr fresh, reaches]

end MinRttProbe
