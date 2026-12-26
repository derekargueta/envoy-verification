namespace EnvoyVerification.HistogramBuckets

def orderedFrom : Nat → List Nat → Prop
  | _, [] => True
  | previous, n :: rest => previous ≤ n ∧ orderedFrom n rest

def bounded (total : Nat) (counts : List Nat) : Prop :=
  ∀ n ∈ counts, n ≤ total

def disjoint : Nat → List Nat → List Nat
  | _, [] => []
  | previous, n :: rest => (n - previous) :: disjoint n rest

def lastFrom : Nat → List Nat → Nat
  | previous, [] => previous
  | _, n :: rest => lastFrom n rest

theorem telescopes (previous : Nat) (counts : List Nat) (ordered : orderedFrom previous counts) :
    previous + (disjoint previous counts).sum = lastFrom previous counts := by
  induction counts generalizing previous with
  | nil => simp [disjoint, lastFrom]
  | cons n rest ih =>
    obtain ⟨step, tail⟩ := ordered
    have sum := ih n tail
    simp only [disjoint, List.sum_cons, lastFrom]
    omega

theorem endpoint_bounded (previous total : Nat) (counts : List Nat)
    (initial : previous ≤ total) (limits : bounded total counts) :
    lastFrom previous counts ≤ total := by
  induction counts generalizing previous with
  | nil => exact initial
  | cons n rest ih =>
    exact ih n (limits n (by simp)) (fun k mem => limits k (by simp [mem]))

theorem accounts_for_every_sample (counts : List Nat) (total : Nat)
    (ordered : orderedFrom 0 counts) (limits : bounded total counts) :
    (disjoint 0 counts).sum + (total - lastFrom 0 counts) = total := by
  have sum := telescopes 0 counts ordered
  have limit := endpoint_bounded 0 total counts (Nat.zero_le _) limits
  omega

end EnvoyVerification.HistogramBuckets
