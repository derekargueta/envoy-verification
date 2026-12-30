import Std

namespace LocalityChildMembership

def added [DecidableEq α] (old fresh : List α) : List α :=
  fresh.filter fun host => decide (host ∉ old)

def removed [DecidableEq α] (old fresh : List α) : List α :=
  old.filter fun host => decide (host ∉ fresh)

theorem added_is_exact [DecidableEq α] (old fresh : List α) (host : α) :
    host ∈ added old fresh ↔ host ∈ fresh ∧ host ∉ old := by
  simp [added]

theorem removed_is_exact [DecidableEq α] (old fresh : List α) (host : α) :
    host ∈ removed old fresh ↔ host ∈ old ∧ host ∉ fresh := by
  simp [removed]

theorem adds_and_removes_are_disjoint [DecidableEq α] (old fresh : List α) (host : α) :
    ¬ (host ∈ added old fresh ∧ host ∈ removed old fresh) := by
  rw [added_is_exact, removed_is_exact]
  intro both
  exact both.1.2 both.2.1

theorem deltas_reconstruct_membership [DecidableEq α] (old fresh : List α) (host : α) :
    (host ∈ old ∧ host ∉ removed old fresh) ∨ host ∈ added old fresh ↔
      host ∈ fresh := by
  rw [removed_is_exact, added_is_exact]
  by_cases oldMember : host ∈ old <;> simp [oldMember]

inductive Update (Host : Type) where
  | noChild
  | retire
  | install (hosts : List Host)
  | refresh (hosts added removed : List Host)

def sync [DecidableEq α] (old : Option (List α)) (fresh : List α) : Update α :=
  match old, fresh with
  | none, [] => .noChild
  | some _, [] => .retire
  | none, _ :: _ => .install fresh
  | some existing, _ :: _ => .refresh fresh (added existing fresh) (removed existing fresh)

theorem unchanged_membership_still_refreshes [DecidableEq α] (host : α) (tail : List α) :
    sync (some (host :: tail)) (host :: tail) = .refresh (host :: tail) [] [] := by
  have noDelta (xs : List α) : xs.filter (fun x => decide (x ∉ xs)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x
    simp
  change Update.refresh (host :: tail)
    ((host :: tail).filter (fun x => decide (x ∉ host :: tail)))
    ((host :: tail).filter (fun x => decide (x ∉ host :: tail))) = _
  simp only [noDelta]

theorem empty_source_retires_child [DecidableEq α] (old : List α) :
    sync (some old) [] = .retire := rfl

end LocalityChildMembership
