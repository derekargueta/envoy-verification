import Std

namespace LocalitySnapshotProjection

def project (lookup : α → Option Nat) (topology : List α) : List Nat :=
  topology.map fun id => (lookup id).getD 0

theorem new_locality_has_zero_weight (lookup : α → Option Nat) (id : α)
    (missing : lookup id = none) (before after : List α) :
    project lookup (before ++ id :: after) =
      project lookup before ++ 0 :: project lookup after := by
  simp [project, missing]

theorem reorder_preserves_total (lookup : α → Option Nat) (before after : List α)
    (reordered : before.Perm after) :
    (project lookup before).sum = (project lookup after).sum := by
  induction reordered with
  | nil => rfl
  | cons id _ ih =>
    simp only [project, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
  | swap x y rest => simp [project, Nat.add_left_comm]
  | trans _ _ first second => exact first.trans second

def prefixes (total : Nat) : List Nat → List Nat
  | [] => []
  | weight :: rest => (total + weight) :: prefixes (total + weight) rest

theorem missing_locality_inserts_zero_width (lookup : α → Option Nat)
    (id : α) (missing : lookup id = none) (tail : List α) (before : Nat) :
    prefixes before (project lookup (id :: tail)) =
      before :: prefixes before (project lookup tail) := by
  simp [project, prefixes, missing]

theorem prefix_after_inserting_zero (before after : List Nat) (total : Nat) :
    prefixes total (before ++ 0 :: after) =
      prefixes total before ++ (total + before.sum) :: prefixes (total + before.sum) after := by
  induction before generalizing total with
  | nil => simp [prefixes]
  | cons head tail ih =>
    simp [prefixes, ih, Nat.add_assoc]

end LocalitySnapshotProjection
