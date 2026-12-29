import Std

namespace StatsdBatch

structure Metric where
  name : Nat
  bytes : Nat
  deriving DecidableEq

structure State where
  pending : List Metric
  sent : List (List Metric)

def wireLength (packet : List Metric) : Nat :=
  (packet.map Metric.bytes).sum + (packet.length - 1)

def flush (s : State) : State :=
  if s.pending.isEmpty then s else ⟨[], s.sent ++ [s.pending]⟩

def write (capacity : Nat) (s : State) (m : Metric) : State :=
  if capacity ≤ m.bytes then { s with sent := s.sent ++ [[m]] }
  else if capacity < wireLength s.pending + m.bytes + 1 then
    { flush s with pending := [m] }
  else { s with pending := s.pending ++ [m] }

def accounted (s : State) : List Metric := s.sent.flatten ++ s.pending

private theorem sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons m rest ih => simp [ih, Nat.add_assoc]

theorem wire_append_one (pending : List Metric) (m : Metric) :
    wireLength (pending ++ [m]) =
      wireLength pending + m.bytes + (if pending.isEmpty then 0 else 1) := by
  cases pending with
  | nil => simp [wireLength]
  | cons first rest =>
    simp [wireLength, sum_append]
    omega

theorem pending_fits_after_write {capacity : Nat} {s : State}
    (previous : wireLength s.pending ≤ capacity) (m : Metric) :
    wireLength (write capacity s m).pending ≤ capacity := by
  unfold write
  split
  · exact previous
  · rename_i fits
    split
    · simpa [wireLength] using Nat.le_of_lt (Nat.lt_of_not_ge fits)
    · rename_i room
      rw [wire_append_one]
      split <;> omega

theorem flush_preserves_metrics (s : State) : accounted (flush s) = accounted s := by
  unfold flush
  split <;> simp [accounted, List.flatten_append]

theorem write_preserves_metrics (capacity : Nat) (s : State) (m : Metric) :
    (accounted (write capacity s m)).Perm (accounted s ++ [m]) := by
  unfold write
  split
  · simpa [accounted, List.flatten_append, List.append_assoc] using
      (List.perm_append_comm (l₁ := [m]) (l₂ := s.pending)).append_left s.sent.flatten
  · split
    · by_cases empty : s.pending = []
      · simp [accounted, flush, empty]
      · simp [accounted, flush, empty, List.flatten_append, List.append_assoc]
    · simp [accounted, List.append_assoc]

theorem flush_batch_conserves (capacity : Nat) (s : State) (metrics : List Metric) :
    (accounted (flush (metrics.foldl (write capacity) s))).Perm (accounted s ++ metrics) := by
  induction metrics generalizing s with
  | nil => simp [flush_preserves_metrics]
  | cons metric rest ih =>
    rw [List.foldl_cons]
    exact (ih (write capacity s metric)).trans
      (by simpa [List.append_assoc] using (write_preserves_metrics capacity s metric).append_right rest)

end StatsdBatch
