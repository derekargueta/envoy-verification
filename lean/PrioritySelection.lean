import Std

namespace PrioritySelection

-- Envoy accumulates prefixes. Subtracting a skipped slot is equivalent for positive tickets.
def pick : List Nat → Nat → Option Nat
  | [], _ => none
  | weight :: rest, ticket =>
    if ticket ≤ weight then some 0
    else (pick rest (ticket - weight)).map Nat.succ

theorem pick_none_iff (loads : List Nat) (ticket : Nat) (positive : 0 < ticket) :
    pick loads ticket = none ↔ loads.sum < ticket := by
  induction loads generalizing ticket with
  | nil => simp [pick, positive]
  | cons weight rest ih =>
    by_cases inside : ticket ≤ weight
    · simp [pick, inside, show ¬weight + rest.sum < ticket by omega]
    · have tailPositive : 0 < ticket - weight := by omega
      have maps : ∀ found : Option Nat, found.map Nat.succ = none ↔ found = none := by
        intro found
        cases found <;> simp
      rw [pick, if_neg inside, maps, ih _ tailPositive, List.sum_cons]
      omega

theorem pick_slot_iff (before after : List Nat) (weight ticket : Nat) (positive : 0 < ticket) :
    pick (before ++ weight :: after) ticket = some before.length ↔
      before.sum < ticket ∧ ticket ≤ before.sum + weight := by
  induction before generalizing ticket with
  | nil =>
    by_cases inside : ticket ≤ weight
    · simp [pick, inside, positive]
    · simp only [List.nil_append, List.length_nil, List.sum_nil, Nat.zero_add, positive,
        true_and, pick, if_neg inside]
      cases pick after (ticket - weight) <;> simp [inside]
  | cons first rest ih =>
    by_cases inside : ticket ≤ first
    · simp [pick, inside, show ¬first + rest.sum < ticket by omega]
    · have tailPositive : 0 < ticket - first := by omega
      simp only [List.cons_append, List.length_cons, List.sum_cons, pick, if_neg inside]
      have maps : ∀ found : Option Nat, found.map Nat.succ = some (rest.length + 1) ↔
          found = some rest.length := by
        intro found
        cases found <;> simp
      rw [maps, ih _ tailPositive]
      omega

def ticket (hash : Nat) : Nat := hash % 100 + 1

theorem ticket_bounds (hash : Nat) : 0 < ticket hash ∧ ticket hash ≤ 100 := by
  have h := Nat.mod_lt hash (by decide : 0 < 100)
  unfold ticket
  omega

theorem selects_when_load_is_complete (healthy degraded : List Nat) (hash : Nat)
    (complete : (healthy ++ degraded).sum = 100) :
    pick (healthy ++ degraded) (ticket hash) ≠ none := by
  intro missing
  have ⟨positive, bounded⟩ := ticket_bounds hash
  have outOfBounds := (pick_none_iff _ _ positive).mp missing
  omega

theorem degraded_slot_iff (healthy before after : List Nat) (weight hash : Nat) :
    pick (healthy ++ (before ++ weight :: after)) (ticket hash) =
        some (healthy.length + before.length) ↔
      healthy.sum + before.sum < ticket hash ∧
        ticket hash ≤ healthy.sum + before.sum + weight := by
  have sumAppend : (healthy ++ before).sum = healthy.sum + before.sum := by
    induction healthy with
    | nil => simp
    | cons w rest ih => simp [ih, Nat.add_assoc]
  simpa [List.append_assoc, sumAppend] using
    pick_slot_iff (healthy ++ before) after weight (ticket hash) (ticket_bounds hash).1

end PrioritySelection
