import Std

namespace OrcaUtilization

def maxReported (selected : List Nat) : Nat := selected.foldr max 0

theorem max_covers_report (selected : List Nat) (value : Nat) (member : value ∈ selected) :
    value ≤ maxReported selected := by
  induction selected with
  | nil => simp at member
  | cons first rest ih =>
    change value ≤ max first (maxReported rest)
    rcases List.mem_cons.mp member with equal | other
    · subst value
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih other) (Nat.le_max_right ..)

def preferred (namedFirst : Bool) (named application cpu : Nat) : Nat :=
  if namedFirst then
    if named > 0 then named else if application > 0 then application else cpu
  else
    if application > 0 then application else if named > 0 then named else cpu

theorem preferred_named_wins (named application cpu : Nat) (positive : 0 < named) :
    preferred true named application cpu = named := by
  simp [preferred, positive]

theorem preferred_application_wins (named application cpu : Nat) (positive : 0 < application) :
    preferred false named application cpu = application := by
  simp [preferred, positive]

theorem cpu_used_when_other_signals_absent (namedFirst : Bool) (cpu : Nat) :
    preferred namedFirst 0 0 cpu = cpu := by
  cases namedFirst <;> simp [preferred]

-- Multiply the utilization denominator by QPS to represent the exact rational calculation.
def denominator (qps utilization errors penalty : Nat) : Nat :=
  qps * utilization + penalty * errors

def weight (cap qps utilization errors penalty : Nat) : Option Nat :=
  let den := denominator qps utilization errors penalty
  if qps = 0 ∨ den = 0 then none else some (min cap (qps * qps / den))

theorem successful_weight_is_bounded {cap qps utilization errors penalty result : Nat}
    (success : weight cap qps utilization errors penalty = some result) : result ≤ cap := by
  dsimp only [weight] at success
  split at success
  · simp at success
  · cases success
    exact Nat.min_le_left ..

theorem higher_penalty_cannot_raise_weight (cap qps utilization errors : Nat)
    {a b : Nat} (ordered : a ≤ b) (positive : 0 < denominator qps utilization errors a) :
    min cap (qps * qps / denominator qps utilization errors b) ≤
      min cap (qps * qps / denominator qps utilization errors a) := by
  have denOrdered : denominator qps utilization errors a ≤ denominator qps utilization errors b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right errors ordered) _
  have quotientOrdered := Nat.div_le_div_left (a := qps * qps) denOrdered positive
  omega

end OrcaUtilization
