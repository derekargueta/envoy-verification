import Std

namespace TcpStatsdFlush

def usedGauges (regular : List (Bool × α)) : List (α ⊕ β) :=
  regular.filterMap fun (used, gauge) => if used then some (.inl gauge) else none

def emit (regular : List (Bool × α)) (hosts : List β) : List (α ⊕ β) :=
  usedGauges regular ++ hosts.map Sum.inr

def hostValues (lines : List (α ⊕ β)) : List β :=
  lines.filterMap fun
    | .inl _ => none
    | .inr value => some value

private theorem regular_has_no_hosts (regular : List (Bool × α)) :
    hostValues (usedGauges (β := β) regular) = [] := by
  induction regular with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨used, gauge⟩
    cases used <;> exact ih

theorem host_gauges_exact (regular : List (Bool × α)) (hosts : List β) :
    hostValues (emit regular hosts) = hosts := by
  have tagged : hostValues ((hosts.map Sum.inr) : List (α ⊕ β)) = hosts := by
    induction hosts with
    | nil => rfl
    | cons first rest ih =>
      change first :: hostValues ((rest.map Sum.inr) : List (α ⊕ β)) = first :: rest
      rw [ih]
  change hostValues (usedGauges regular ++ hosts.map Sum.inr) = hosts
  rw [show ∀ a b : List (α ⊕ β), hostValues (a ++ b) = hostValues a ++ hostValues b by
    intro a b
    simp [hostValues, List.filterMap_append]]
  simp [regular_has_no_hosts, tagged]

def legacyEmit (regular : List (Bool × α)) (hosts : List β) : List (α ⊕ β) :=
  regular.flatMap fun item => usedGauges [item] ++ hosts.map Sum.inr

theorem legacy_host_count (regular : List (Bool × α)) (hosts : List β) :
    (hostValues (legacyEmit regular hosts)).length = regular.length * hosts.length := by
  induction regular with
  | nil => simp [legacyEmit, hostValues]
  | cons first rest ih =>
    have next := host_gauges_exact [first] hosts
    change (hostValues (emit [first] hosts ++ legacyEmit rest hosts)).length = _
    simp only [hostValues, List.filterMap_append, List.length_append, List.length_cons]
    change (hostValues (emit [first] hosts)).length +
      (hostValues (legacyEmit rest hosts)).length = _
    rw [next, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

def reserve (defaultSize capacity used estimate : Nat) : Nat × Nat :=
  if capacity - used < estimate then (max defaultSize estimate, 0) else (capacity, used)

theorem line_fits_reserved_slice (defaultSize capacity used estimate actual : Nat)
    (usedFits : used ≤ capacity) (bounded : actual ≤ estimate) :
    let (nextCapacity, nextUsed) := reserve defaultSize capacity used estimate
    nextUsed + actual ≤ nextCapacity := by
  change (reserve defaultSize capacity used estimate).2 + actual ≤
    (reserve defaultSize capacity used estimate).1
  unfold reserve
  split
  · change 0 + actual ≤ max defaultSize estimate
    omega
  · change used + actual ≤ capacity
    omega

end TcpStatsdFlush
