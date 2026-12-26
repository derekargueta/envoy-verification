namespace EnvoyVerification.DeferredStats

def resident (slots : List Bool) : Nat := (slots.filter id).length

def create (parent : Nat) (slots : List Bool) : List Bool :=
  decide (parent + resident slots > 0) :: slots

theorem cold_creation (parent : Nat) (slots : List Bool)
    (cold : parent + resident slots = 0) :
    create parent slots = false :: slots := by simp [create, cold]

theorem warm_creation (parent : Nat) (slots : List Bool)
    (warm : parent + resident slots > 0) :
    create parent slots = true :: slots := by simp [create, warm]

theorem warm_replacement_survives_old_generation (older : List Bool) :
    (create 0 (true :: older)).head? = some true := by
  simp [create, resident, List.filter_cons]

theorem imported_value_warms_empty_child (parent : Nat) (imported : parent > 0) :
    resident (create parent []) = 1 := by simp [create, resident, imported]

theorem first_access_increments (older : List Bool) :
    resident (true :: older) = resident (false :: older) + 1 := by
  simp [resident, List.filter_cons]

theorem release_removes_only_its_contribution (initialized : Bool) (older : List Bool) :
    resident (initialized :: older) = resident older + (if initialized then 1 else 0) := by
  cases initialized <;> simp [resident, List.filter_cons]

end EnvoyVerification.DeferredStats
