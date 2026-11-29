namespace EnvoyVerification.LuaDynamicMetadata

structure Metadata (Namespace Key Value : Type) where
  present : Namespace → Bool
  field : Namespace × Key → Option Value

def setField {Namespace Key Value : Type} [DecidableEq Namespace] [DecidableEq Key]
    (metadata : Metadata Namespace Key Value) (ns : Namespace) (key : Key)
    (converted : Option Value) (iterating : Bool) : Metadata Namespace Key Value :=
  if iterating then metadata else
    match converted with
    | none => metadata
    | some value =>
      { present := fun name => if name = ns then true else metadata.present name
        field := fun slot => if slot = (ns, key) then some value else metadata.field slot }

section
variable {Namespace Key Value : Type} [DecidableEq Namespace] [DecidableEq Key]
variable (metadata : Metadata Namespace Key Value) (ns : Namespace) (key : Key)

theorem rejected_while_iterating (converted : Option Value) :
    setField metadata ns key converted true = metadata := by
  rfl

theorem rejected_on_conversion_failure (iterating : Bool) :
    setField metadata ns key none iterating = metadata := by
  cases iterating <;> rfl

theorem successful_write (value : Value) :
    let after := setField metadata ns key (some value) false
    after.present ns = true ∧
      after.field (ns, key) = some value ∧
      (∀ name, name ≠ ns → after.present name = metadata.present name) ∧
      (∀ slot, slot ≠ (ns, key) → after.field slot = metadata.field slot) := by
  simp only [setField, Bool.false_eq_true, if_false, if_true, eq_self, true_and]
  exact ⟨fun name different => if_neg different, fun slot different => if_neg different⟩

end
end EnvoyVerification.LuaDynamicMetadata
