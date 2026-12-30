import Std

namespace DuplicateTagExtraction

-- Each successful extractor carries its tag value and the span it would remove.
structure Extraction (α : Type) where
  value : α
  left : Nat
  right : Nat

def firstSuccess : List (Option α) → Option α
  | [] => none
  | none :: rest => firstSuccess rest
  | some result :: _ => some result

-- The projection of Envoy's ordered extraction loop onto one tag name.
def emit (shared seen : Bool) : List (Option α) → List α
  | [] => []
  | none :: rest => emit shared seen rest
  | some value :: rest =>
    if shared && seen then emit shared seen rest
    else value :: emit shared (seen || shared) rest

theorem seen_name_cannot_emit (attempts : List (Option α)) :
    emit true true attempts = [] := by
  induction attempts with
  | nil => rfl
  | cons attempt rest ih => cases attempt <;> simpa [emit] using ih

theorem duplicate_name_emits_only_first_success (attempts : List (Option (Extraction α))) :
    emit true false attempts = (firstSuccess attempts).toList := by
  induction attempts with
  | nil => rfl
  | cons attempt rest ih =>
    cases attempt with
    | none => exact ih
    | some result => simp [emit, firstSuccess, seen_name_cannot_emit]

theorem failed_attempt_leaves_later_result (shared seen : Bool)
    (rest : List (Option α)) :
    emit shared seen (none :: rest) = emit shared seen rest := rfl

theorem singleton_name_can_skip_bookkeeping (attempt : Option (Extraction α)) :
    emit false false [attempt] = emit true false [attempt] := by
  cases attempt <;> rfl

end DuplicateTagExtraction
