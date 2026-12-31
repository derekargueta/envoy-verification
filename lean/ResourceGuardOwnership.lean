import Std

namespace ResourceGuardOwnership

def charge (resource : Nat) (owner : Option Nat) : Nat :=
  if owner = some resource then 1 else 0

def charges (resource : Nat) (first second : Option Nat) : Nat :=
  charge resource first + charge resource second

theorem move_releases_only_destination (resource : Nat) (source destination : Option Nat) :
    charges resource none source = charges resource source destination - charge resource destination := by
  simp [charges, charge]

theorem move_into_empty_preserves_charge (resource : Nat) (source : Option Nat) :
    charges resource none source = charges resource source none := by
  simp [charges, charge]

theorem replace_owner_of_different_resource (source destination : Nat) (distinct : source ≠ destination) :
    charges destination none (some source) = 0 ∧ charges source none (some source) = 1 := by
  simp [charges, charge, distinct]

theorem raw_copy_breaks_accounting (resource : Nat) :
    charges resource (some resource) (some resource) ≠ charges resource (some resource) none := by
  simp [charges, charge]

end ResourceGuardOwnership
