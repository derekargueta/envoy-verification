namespace EnvoyVerification.OtelResourceRegistry

section Canonical
variable {Attribute : Type} (le : Attribute → Attribute → Bool)

def canonical (attrs : List Attribute) := attrs.mergeSort le

theorem canonical_eq_iff_perm (a b : List Attribute)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (total : ∀ x y, le x y || le y x)
    (antisymm : ∀ x y, le x y → le y x → x = y) :
    canonical le a = canonical le b ↔ List.Perm a b := by
  constructor
  · intro equal
    change a.mergeSort le = b.mergeSort le at equal
    apply (List.mergeSort_perm a le).symm.trans
    rw [equal]
    exact List.mergeSort_perm b le
  · intro perm
    exact List.Perm.eq_of_sorted (fun x y _ _ => antisymm x y)
      (List.sorted_mergeSort trans total a) (List.sorted_mergeSort trans total b)
      ((List.mergeSort_perm a le).trans (perm.trans (List.mergeSort_perm b le).symm))

end Canonical

section Registry
variable {Resource : Type} [DecidableEq Resource]

def findOrAdd (catalog : List Resource) (resource : Resource) : Nat × List Resource :=
  if resource ∈ catalog then (catalog.idxOf resource, catalog)
  else (catalog.length, catalog ++ [resource])

theorem grow_keeps_ids (catalog : List Resource) (resource existing : Resource)
    (seen : existing ∈ catalog) :
    (findOrAdd catalog resource).2.idxOf existing = catalog.idxOf existing := by
  unfold findOrAdd
  split
  · rfl
  · simp [List.idxOf_append, seen]

theorem repeats_reuse_id (catalog : List Resource) (resource : Resource) :
    findOrAdd (findOrAdd catalog resource).2 resource =
      findOrAdd catalog resource := by
  unfold findOrAdd
  by_cases seen : resource ∈ catalog
  · simp [seen]
  · simp [seen, List.idxOf_append]

end Registry

end EnvoyVerification.OtelResourceRegistry
