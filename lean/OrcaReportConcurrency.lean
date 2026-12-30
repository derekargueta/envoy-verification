import Std

namespace OrcaReportConcurrency

structure Snapshot where
  first : Option Nat
  last : Nat
  weight : Nat
  deriving DecidableEq

def report (s : Snapshot) (time weight : Nat) : Snapshot :=
  ⟨s.first.orElse (fun _ => some time), time, weight⟩

def expire (s : Snapshot) : Snapshot :=
  { s with first := none }

-- If the refresh expired the old report, the only compatible serial order
-- puts expiration before publication of the fresh report.
theorem report_after_expiry_starts_epoch (s : Snapshot) (time weight : Nat) :
    report (expire s) time weight = ⟨some time, time, weight⟩ := rfl

theorem stale_reset_erases_fresh_epoch (s : Snapshot) (time weight : Nat) :
    expire (report s time weight) ≠ report (expire s) time weight := by
  intro same
  have impossible := congrArg Snapshot.first same
  cases impossible

end OrcaReportConcurrency
