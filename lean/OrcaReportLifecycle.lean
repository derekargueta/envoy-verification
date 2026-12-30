import Std

namespace OrcaReportLifecycle

structure ReportState where
  first : Option Int
  last : Int
  weight : Nat

def record (state : ReportState) (now : Int) (weight : Nat) : ReportState :=
  ⟨state.first.orElse (fun _ => some now), now, weight⟩

def refresh (state : ReportState) (maxFirst minLast : Int) :
    ReportState × Option Nat :=
  match state.first with
  | none => (state, none)
  | some first =>
    if maxFirst < first then (state, none)
    else if state.last < minLast then ({ state with first := none }, none)
    else (state, some state.weight)

theorem report_preserves_active_epoch (first last now : Int) (old new : Nat) :
    record ⟨some first, last, old⟩ now new = ⟨some first, now, new⟩ := rfl

theorem blackout_precedes_expiration (first last maxFirst minLast : Int) (weight : Nat)
    (blocked : maxFirst < first) :
    refresh ⟨some first, last, weight⟩ maxFirst minLast =
      (⟨some first, last, weight⟩, none) := by
  simp [refresh, blocked]

theorem expiration_restarts_epoch
    (first last maxFirst minLast now : Int) (old new : Nat)
    (ready : first ≤ maxFirst) (expired : last < minLast) :
    record (refresh ⟨some first, last, old⟩ maxFirst minLast).1 now new =
      ⟨some now, now, new⟩ := by
  have passed : ¬ maxFirst < first := by omega
  simp [refresh, passed, expired, record, Option.orElse]

theorem first_report_eligible_exactly_in_window
    (state : ReportState) (first now : Int) (blackout expiration weight : Nat)
    (empty : state.first = none) :
    (refresh (record state first weight) (now - blackout) (now - expiration)).2 =
      some weight ↔ first + blackout ≤ now ∧ now ≤ first + expiration := by
  by_cases blocked : now - (blackout : Int) < first
  · simp [record, empty, Option.orElse, refresh, blocked]
    omega
  · by_cases expired : first < now - (expiration : Int)
    · simp [record, empty, Option.orElse, refresh, blocked, expired]
      omega
    · simp [record, empty, Option.orElse, refresh, blocked, expired]
      omega

end OrcaReportLifecycle
