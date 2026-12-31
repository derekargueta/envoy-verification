import Std

namespace ResourceAdmissionBound

-- One outstanding positive canCreate check per worker, with a fixed limit.
def exposure (used reserved : Nat) : Nat := used + reserved

theorem check_preserves_overcommit_bound (used cap reserved workers : Nat)
    (hasCapacity : used < cap) (workerFree : reserved < workers) :
    exposure used (reserved + 1) ≤ cap + workers - 1 := by
  unfold exposure
  omega

theorem increment_consumes_one_reservation (used reserved : Nat) (ready : 0 < reserved) :
    exposure (used + 1) (reserved - 1) = exposure used reserved := by
  unfold exposure
  omega

theorem release_cannot_increase_exposure (used reserved : Nat) :
    exposure (used - 1) reserved ≤ exposure used reserved := by
  unfold exposure
  omega

theorem no_overcommit_with_one_worker (used cap reserved : Nat)
    (bound : exposure used reserved ≤ cap + 1 - 1) :
    used ≤ cap := by
  unfold exposure at bound
  omega

end ResourceAdmissionBound
