namespace EnvoyVerification.LuaStatsMutation

abbrev Word := BitVec 64

inductive Operation where
  | counterAdd | gaugeAdd | gaugeSub | gaugeSet | histogramRecord

structure Metrics where
  counter : Word
  gauge : Word
  samples : List Word

def update (s : Metrics) (op : Operation) (n : Word) : Metrics :=
  match op with
  | .counterAdd => {s with counter := s.counter + n}
  | .gaugeAdd => {s with gauge := s.gauge + n}
  | .gaugeSub => {s with gauge := s.gauge - n}
  | .gaugeSet => {s with gauge := n}
  | .histogramRecord => {s with samples := n :: s.samples}

def apply (s : Metrics) (op : Operation) (amount : Int) : Bool × Metrics :=
  if amount < 0 then (false, s) else (true, update s op (BitVec.ofInt 64 amount))

theorem negative_leaves_metrics (s : Metrics) (op : Operation) (amount : Int)
    (negative : amount < 0) : apply s op amount = (false, s) := by
  simp [apply, negative]

theorem nonnegative_updates_once (s : Metrics) (op : Operation) (amount : Int)
    (nonnegative : 0 ≤ amount) :
    apply s op amount = (true, update s op (BitVec.ofInt 64 amount)) := by
  simp [apply, Int.not_lt.mpr nonnegative]

theorem preserves_other_metrics (s : Metrics) (op : Operation) (amount : Int) :
    let after := (apply s op amount).2
    (op ≠ .counterAdd → after.counter = s.counter) ∧
    (op ≠ .gaugeAdd → op ≠ .gaugeSub → op ≠ .gaugeSet → after.gauge = s.gauge) ∧
    (op ≠ .histogramRecord → after.samples = s.samples) := by
  by_cases negative : amount < 0
  · simp [apply, negative]
  · cases op <;> simp [apply, negative, update]

def replay (s : Metrics) (requests : List (Operation × Int)) : Metrics :=
  requests.foldl (fun m (op, n) => (apply m op n).2) s

-- Interpret each request as its own invocation, even after an earlier rejection.
theorem omit_rejected (s : Metrics) (requests : List (Operation × Int)) :
    replay s requests = replay s (requests.filter fun req => decide (0 ≤ req.2)) := by
  induction requests generalizing s with
  | nil => rfl
  | cons req rest ih =>
    obtain ⟨op, n⟩ := req
    by_cases negative : n < 0
    · have nonnegative : ¬ 0 ≤ n := by omega
      simpa [replay, apply, negative, nonnegative] using ih s
    · have nonnegative : 0 ≤ n := by omega
      simpa [replay, apply, negative, nonnegative] using ih (update s op (BitVec.ofInt 64 n))

end EnvoyVerification.LuaStatsMutation
