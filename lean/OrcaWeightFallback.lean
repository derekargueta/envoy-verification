import Std

namespace OrcaWeightFallback

def valid (now blackout expiration first last : Nat) : Prop :=
  first + blackout ≤ now ∧ now ≤ last + expiration

theorem inclusive_boundaries (blackout expiration first last : Nat)
    (boundary : first + blackout = last + expiration) :
    valid (first + blackout) blackout expiration first last := by
  exact ⟨Nat.le_refl _, Nat.le_of_eq boundary⟩

theorem one_tick_too_early (now blackout expiration first last : Nat)
    (early : now < first + blackout) : ¬ valid now blackout expiration first last := by
  intro accepted
  exact (Nat.not_le.mpr early) accepted.1

theorem one_tick_too_late (now blackout expiration first last : Nat)
    (late : last + expiration < now) : ¬ valid now blackout expiration first last := by
  intro accepted
  exact (Nat.not_le.mpr late) accepted.2

def lowerMiddle (lowerPartition : List Nat) : Nat := lowerPartition.foldr max 0

theorem lower_middle_le_pivot (lowerPartition : List Nat) (pivot : Nat)
    (ordered : ∀ n ∈ lowerPartition, n ≤ pivot) :
    lowerMiddle lowerPartition ≤ pivot := by
  induction lowerPartition with
  | nil => simp [lowerMiddle]
  | cons first rest ih =>
    change max first (lowerMiddle rest) ≤ pivot
    have firstFits := ordered first (by simp)
    have restFits := ih (fun n hn => ordered n (List.mem_cons_of_mem first hn))
    omega

def averageMiddle (lower upper : Nat) : Nat := (lower + upper) / 2

theorem average_between_middle_weights (lower upper : Nat)
    (ordered : lower ≤ upper) :
    lower ≤ averageMiddle lower upper ∧ averageMiddle lower upper ≤ upper := by
  unfold averageMiddle
  omega

theorem average_rounds_down_by_less_than_one (lower upper : Nat) :
    2 * averageMiddle lower upper ≤ lower + upper ∧
      lower + upper < 2 * averageMiddle lower upper + 2 := by
  unfold averageMiddle
  omega

theorem wide_average_fits_uint32 (lower upper : Nat)
    (ordered : lower ≤ upper) (upperFits : upper ≤ 4294967295) :
    averageMiddle lower upper ≤ 4294967295 :=
  Nat.le_trans (average_between_middle_weights lower upper ordered).2 upperFits

end OrcaWeightFallback
