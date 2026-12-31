import Std

namespace SlowStartRebuild

structure State where
  marked : Bool
  generation : Nat
  pending : List Nat

def beforePick (enabled expired : Bool) (state : State) : State :=
  if state.marked && enabled && expired then ⟨false, state.generation + 1, []⟩ else state

theorem disabled_defers_rebuild (expired : Bool) (state : State) :
    beforePick false expired state = state := by simp [beforePick]

theorem active_window_defers_rebuild (enabled : Bool) (state : State) :
    beforePick enabled false state = state := by simp [beforePick]

theorem expiry_rebuild_discards_old_draws (generation : Nat) (pending : List Nat) :
    beforePick true true ⟨true, generation, pending⟩ = ⟨false, generation + 1, []⟩ := rfl

theorem first_rebuild_is_one_shot (enabled expired : Bool) (state : State) :
    beforePick enabled expired (beforePick enabled expired state) =
      beforePick enabled expired state := by
  unfold beforePick
  split
  · simp
  · rfl

end SlowStartRebuild
