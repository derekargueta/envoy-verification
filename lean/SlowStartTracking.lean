import Std

namespace SlowStartTracking

def observe (latest timestamp now window : Nat) : Nat :=
  if latest < timestamp ∧ now ≤ timestamp + window then timestamp else latest

theorem tracker_never_moves_back (latest timestamp now window : Nat) :
    latest ≤ observe latest timestamp now window := by
  unfold observe
  split <;> omega

theorem live_stamp_covered (latest timestamp now window : Nat)
    (live : now < timestamp + window) :
    timestamp ≤ observe latest timestamp now window := by
  unfold observe
  split <;> omega

theorem tracker_expired_implies_host_expired (latest timestamp now window : Nat)
    (covered : timestamp ≤ latest) (expired : latest + window < now) :
    timestamp + window < now := by
  omega

theorem old_timestamp_cannot_reenter (timestamp before after window : Nat)
    (expired : timestamp + window < before) (forward : before ≤ after) :
    timestamp + window < after := by
  omega

theorem scan_covers_observed_live_hosts (initial now window : Nat) (stamps : List Nat) :
    ∀ stamp ∈ stamps, now < stamp + window →
      stamp ≤ stamps.foldl (fun latest stamp => observe latest stamp now window) initial := by
  have foldMonotone (start : Nat) (rest : List Nat) :
      start ≤ rest.foldl (fun latest stamp => observe latest stamp now window) start := by
    induction rest generalizing start with
    | nil => exact Nat.le_refl _
    | cons timestamp rest ih =>
      exact Nat.le_trans (tracker_never_moves_back start timestamp now window) (ih _)
  induction stamps generalizing initial with
  | nil => simp
  | cons timestamp rest ih =>
    intro stamp occurrence live
    rcases List.mem_cons.mp occurrence with same | tail
    · subst stamp
      exact Nat.le_trans (live_stamp_covered initial timestamp now window live) (foldMonotone _ rest)
    · exact ih _ stamp tail live

end SlowStartTracking
