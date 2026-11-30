namespace EnvoyVerification.GaugeCleanup

abbrev Word := BitVec 64

structure Gauge where
  child : Word
  parent : Word
  tracked : Bool
  deriving DecidableEq

def snapshot (s : Gauge) (p : Word) : Gauge := {s with parent := p, tracked := true}
def retain (s : Gauge) : Gauge := {s with tracked := false}
def cleanup (s : Gauge) : Gauge :=
  if s.tracked then {s with parent := 0, tracked := false} else s

theorem last_snapshot_wins (s : Gauge) (a b : Word) :
    snapshot (snapshot s a) b = snapshot s b := rfl

theorem retain_then_snapshot (s : Gauge) (p : Word) :
    cleanup (snapshot (retain s) p) = ⟨s.child, 0, false⟩ := rfl

theorem snapshot_then_retain (s : Gauge) (p : Word) :
    cleanup (retain (snapshot s p)) = ⟨s.child, p, false⟩ := rfl

def clearKey {Key : Type} [DecidableEq Key] (m : Key → Gauge) (key : Key) :=
  fun k => if k = key then cleanup (m k) else m k

theorem cleanup_idempotent (s : Gauge) : cleanup (cleanup s) = cleanup s := by
  cases s with
  | mk c p t => cases t <;> rfl

-- Iterating the destructor's name set can visit names in any order.
theorem teardown_projection {Key : Type} [DecidableEq Key] (keys : List Key)
    (m : Key → Gauge) (k : Key) :
    keys.foldl clearKey m k = if k ∈ keys then cleanup (m k) else m k := by
  induction keys generalizing m with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, ih, List.mem_cons, clearKey]
    by_cases same : k = head <;> by_cases member : k ∈ tail <;>
      simp [same, member, cleanup_idempotent]

-- Each child contributes one locally and can receive multiple snapshots of its
-- parent's final generation value before retaining that contribution.
def snapshots (s : Gauge) (p : Word) : Nat → Gauge
  | 0 => s
  | n + 1 => snapshot (snapshots s p n) p

def afterRestart (p : Word) (extraCopies : Nat) : Word :=
  let done := cleanup (retain (snapshots ⟨1, 0, false⟩ p (extraCopies + 1)))
  done.child + done.parent

theorem after_restart_value (p : Word) (extraCopies : Nat) :
    afterRestart p extraCopies = p + 1 := by
  have childStable (s : Gauge) (n : Nat) : (snapshots s p n).child = s.child := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [snapshots, snapshot] using ih
  simp [afterRestart, snapshots, cleanup, retain, snapshot, childStable, BitVec.add_comm]

theorem generation_chain (extraCopies : List Nat) (initial : Word) :
    extraCopies.foldl afterRestart initial = initial + BitVec.ofNat 64 extraCopies.length := by
  induction extraCopies generalizing initial with
  | nil => simp
  | cons n ns ih =>
    simp only [List.foldl_cons, ih, after_restart_value, List.length_cons, Nat.succ_eq_add_one,
      BitVec.ofNat_add]
    ac_rfl

end EnvoyVerification.GaugeCleanup
