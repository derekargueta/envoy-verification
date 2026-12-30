import Std

namespace LocalitySamplingEndpoint

-- Subtract preceding bucket widths until the zero-based ticket is inside a bucket.
def bucketWeight : List Nat → Nat → Option Nat
  | [], _ => none
  | weight :: rest, ticket =>
    if ticket < weight then some weight else bucketWeight rest (ticket - weight)

theorem interior_ticket_selects_positive (weights : List Nat) (ticket : Nat)
    (inside : ticket < weights.sum) :
    ∃ picked, bucketWeight weights ticket = some picked ∧ 0 < picked := by
  induction weights generalizing ticket with
  | nil => simp at inside
  | cons weight rest ih =>
    simp only [List.sum_cons] at inside
    by_cases inBucket : ticket < weight
    · exact ⟨weight, by simp [bucketWeight, inBucket], by omega⟩
    · simpa [bucketWeight, inBucket] using ih (ticket - weight) (by omega)

theorem rounded_endpoint_selects_positive (weights : List Nat) (target : Nat)
    (nonempty : 0 < weights.sum) :
    ∃ picked, bucketWeight weights (min target (weights.sum - 1)) = some picked ∧
      0 < picked := by
  apply interior_ticket_selects_positive
  have capped := Nat.min_le_right target (weights.sum - 1)
  omega

theorem trailing_zero_cannot_win_at_endpoint (positive : Nat) (nonzero : 0 < positive) :
    bucketWeight [positive, 0] (positive - 1) = some positive := by
  simp [bucketWeight, show positive - 1 < positive by omega]

-- Prefix sums may repeat across zero weights. At the first entry equal to the
-- total, the previous prefix is strictly smaller and the increment is positive.
theorem first_total_prefix_has_positive_weight (previous weight total : Nat)
    (strict : previous < total) (reaches : previous + weight = total) : 0 < weight := by
  omega

end LocalitySamplingEndpoint
