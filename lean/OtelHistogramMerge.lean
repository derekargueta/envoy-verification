namespace EnvoyVerification.OtelHistogramMerge

def combine : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: combine xs ys
  | _, _ => []

theorem combined_size (xs ys : List Nat) (equal : xs.length = ys.length) :
    (combine xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at equal
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at equal
      simp [combine, ih ys equal]

theorem sums_combine (xs ys : List Nat) (equal : xs.length = ys.length) :
    (combine xs ys).sum = xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at equal
  | cons x xs ih =>
    cases ys with
    | nil => simp at equal
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at equal
      simp only [combine, List.sum_cons, ih ys equal]
      omega

structure Point where
  bounds : List Nat
  buckets : List Nat
  count : Nat
  extremes : Option (Nat × Nat)

def wellFormed (p : Point) :=
  p.buckets.length = p.bounds.length + 1 ∧ p.buckets.sum = p.count

def mergeExtremes : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | none, right => right
  | left, none => left
  | some (lo₁, hi₁), some (lo₂, hi₂) => some (min lo₁ lo₂, max hi₁ hi₂)

def merge (old incoming : Point) : Point :=
  if old.bounds = incoming.bounds ∧ old.buckets.length = incoming.buckets.length then
    {old with buckets := combine old.buckets incoming.buckets,
              count := old.count + incoming.count,
              extremes := mergeExtremes old.extremes incoming.extremes}
  else old

theorem merge_preserves_conservation (old incoming : Point)
    (oldValid : wellFormed old) (incomingValid : wellFormed incoming) :
    wellFormed (merge old incoming) := by
  unfold merge
  split
  · rename_i compatible
    exact ⟨(combined_size _ _ compatible.2).trans oldValid.1,
           (sums_combine _ _ compatible.2).trans (by rw [oldValid.2, incomingValid.2])⟩
  · exact oldValid

theorem mismatch_preserves_point (old incoming : Point)
    (different : old.bounds ≠ incoming.bounds) : merge old incoming = old := by
  simp [merge, different]

theorem first_nonempty_fills_extremes (lo hi : Nat) :
    mergeExtremes none (some (lo, hi)) = some (lo, hi) := rfl

theorem empty_preserves_extremes (e : Option (Nat × Nat)) :
    mergeExtremes e none = e := by cases e <;> rfl

theorem merged_extremes_enclose (lo₁ hi₁ lo₂ hi₂ sample : Nat)
    (member : (lo₁ ≤ sample ∧ sample ≤ hi₁) ∨ (lo₂ ≤ sample ∧ sample ≤ hi₂)) :
    ∃ lo hi, mergeExtremes (some (lo₁, hi₁)) (some (lo₂, hi₂)) = some (lo, hi) ∧
             lo ≤ sample ∧ sample ≤ hi := by
  refine ⟨min lo₁ lo₂, max hi₁ hi₂, rfl, ?_⟩
  omega

end EnvoyVerification.OtelHistogramMerge
