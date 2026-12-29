import Std

namespace ConcurrencyAdmission

inductive Decision where
  | blocked
  | retry (observed : Nat)
  | forwarded
  deriving DecidableEq

def attempt (cap observed current : Nat) (spuriousFailure : Bool) : Decision × Nat :=
  if cap ≤ observed then (.blocked, current)
  else if observed = current ∧ spuriousFailure = false then (.forwarded, current + 1)
  else (.retry current, current)

theorem admitted_under_snapshot {cap observed current count : Nat} {spurious : Bool}
    (success : attempt cap observed current spurious = (.forwarded, count)) :
    observed = current ∧ count = current + 1 ∧ count ≤ cap := by
  by_cases full : cap ≤ observed
  · simp [attempt, full] at success
  · by_cases agrees : observed = current ∧ spurious = false
    · have exactCount : current + 1 = count := by
        rw [attempt, if_neg full, if_pos agrees] at success
        exact congrArg Prod.snd success
      exact ⟨agrees.1, exactCount.symm, by omega⟩
    · rw [attempt, if_neg full, if_neg agrees] at success
      simp at success

theorem retry_refreshes_observation {cap observed current next count : Nat} {spurious : Bool}
    (retry : attempt cap observed current spurious = (.retry next, count)) :
    next = current ∧ count = current := by
  by_cases full : cap ≤ observed
  · simp [attempt, full] at retry
  · by_cases agrees : observed = current ∧ spurious = false
    · rw [attempt, if_neg full, if_pos agrees] at retry
      simp at retry
    · have ⟨seen, unchanged⟩ : current = next ∧ current = count := by
        simpa [attempt, full, agrees] using retry
      exact ⟨seen.symm, unchanged.symm⟩

theorem preserves_shared_bound {bound cap observed current : Nat} {spurious : Bool}
    (currentBound : current ≤ bound) (capBound : cap ≤ bound) :
    (attempt cap observed current spurious).2 ≤ bound := by
  by_cases full : cap ≤ observed
  · simp [attempt, full, currentBound]
  · by_cases agrees : observed = current ∧ spurious = false
    · have equality := agrees.1
      have room : current + 1 ≤ bound := by omega
      rw [attempt, if_neg full, if_pos agrees]
      exact room
    · simp [attempt, full, agrees, currentBound]

def release (current : Nat) : Nat := current - 1

theorem release_preserves_bound {current bound : Nat} (fits : current ≤ bound) :
    release current ≤ bound := by
  unfold release
  omega

theorem release_one (current : Nat) (outstanding : 0 < current) :
    release current + 1 = current := by
  unfold release
  omega

end ConcurrencyAdmission
