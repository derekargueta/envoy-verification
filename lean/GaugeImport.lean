namespace EnvoyVerification.GaugeImport

abbrev Word := BitVec 64

structure Gauge where
  child : Word
  parent : Word
  neverImport : Bool

def read (s : Gauge) := if s.neverImport then s.child else s.child + s.parent

def snapshot (s : Gauge) (p : Word) := {s with parent := p}

def promote (s : Gauge) := {s with parent := 0, neverImport := true}

theorem late_snapshot (s : Gauge) (p : Word) :
    read (snapshot (promote s) p) = s.child := rfl

theorem orders_agree (s : Gauge) (p : Word) :
    read (snapshot (promote s) p) = read (promote (snapshot s p)) := rfl

theorem importing_reads_sum (s : Gauge) (p : Word) (h : s.neverImport = false) :
    read (snapshot s p) = s.child + p := by simp [read, snapshot, h]

-- Sample the parent before the flag. Zero takes the fast path in C++.
theorem sampled_read (child parent : Word) (flag : Bool) :
    (if parent = 0 ∨ flag = true then child else child + parent) =
      read ⟨child, parent, flag⟩ := by
  cases flag <;> by_cases zero : parent = 0 <;> simp [read, zero]

-- Characterize the observable change against upstream, including uint64 wrap.
theorem differs_from_upstream_iff (s : Gauge) :
    read s ≠ s.child + s.parent ↔ s.neverImport = true ∧ s.parent ≠ 0 := by
  cases s with
  | mk child parent flag =>
    cases flag
    · simp [read]
    · simp [read, eq_comm (a := child) (b := child + parent), BitVec.add_right_eq_self]

end EnvoyVerification.GaugeImport
