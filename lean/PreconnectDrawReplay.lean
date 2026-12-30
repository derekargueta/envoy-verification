import Std

namespace PreconnectDrawReplay

def peek (limit : Nat) (pending : List Nat) (nextDraw : Nat) : List Nat :=
  if pending.length < limit then pending ++ [nextDraw] else pending

def choose (pending : List Nat) (nextDraw : Nat) : Nat × List Nat :=
  match pending with
  | [] => (nextDraw, [])
  | oldest :: remaining => (oldest, remaining)

def refresh (dirty : Bool) (pending : List Nat) : List Nat :=
  if dirty then [] else pending

theorem preconnect_cap (limit nextDraw : Nat) (pending : List Nat)
    (within : pending.length ≤ limit) :
    (peek limit pending nextDraw).length ≤ limit := by
  unfold peek
  split
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · exact within

theorem capped_peek_leaves_queue (limit nextDraw : Nat) (pending : List Nat)
    (capped : limit ≤ pending.length) : peek limit pending nextDraw = pending := by
  simp [peek, show ¬pending.length < limit by omega]

theorem new_peek_does_not_displace_oldest (limit nextDraw oldest : Nat)
    (rest : List Nat) (room : (oldest :: rest).length < limit) :
    choose (peek limit (oldest :: rest) nextDraw) nextDraw =
      (oldest, rest ++ [nextDraw]) := by
  rw [peek, if_pos room]
  rfl

theorem rebuilt_priorities_use_new_draw (pending : List Nat) (nextDraw : Nat) :
    choose (refresh true pending) nextDraw = (nextDraw, []) := rfl

theorem no_dirty_priorities_preserves_replay (pending : List Nat) :
    refresh false pending = pending := rfl

end PreconnectDrawReplay
