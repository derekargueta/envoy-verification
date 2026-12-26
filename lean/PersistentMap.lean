namespace EnvoyVerification.PersistentMap

abbrev Mapping (Key Value : Type) := Key → Option Value

def insert {Key Value : Type} [DecidableEq Key] (m : Mapping Key Value)
    (key : Key) (value : Value) : Bool × Mapping Key Value :=
  match m key with
  | some _ => (false, m)
  | none => (true, fun k => if k = key then some value else m k)

def erase {Key Value : Type} [DecidableEq Key] (m : Mapping Key Value) (key : Key) :
    Bool × Mapping Key Value :=
  match m key with
  | none => (false, m)
  | some _ => (true, fun k => if k = key then none else m k)

variable {Key Value : Type} [DecidableEq Key]

theorem duplicate_preserves (m : Mapping Key Value) (key : Key) (old new : Value)
    (present : m key = some old) : insert m key new = (false, m) :=
  by simp [insert, present]

theorem erase_missing_preserves (m : Mapping Key Value) (key : Key)
    (absent : m key = none) : erase m key = (false, m) :=
  by simp [erase, absent]

theorem insert_then_erase (m : Mapping Key Value) (key : Key) (value : Value)
    (absent : m key = none) : erase (insert m key value).2 key = (true, m) := by
  simp only [insert, absent, erase, if_pos rfl, ite_true]
  congr
  funext k
  by_cases eq : k = key
  · subst k
    simp [absent]
  · simp [eq]

theorem erase_then_restore (m : Mapping Key Value) (key : Key) (value : Value)
    (present : m key = some value) : insert (erase m key).2 key value = (true, m) := by
  simp only [erase, present, insert, if_pos rfl, ite_true]
  congr
  funext k
  by_cases eq : k = key
  · subst k
    simp [present]
  · simp [eq]

def updateSlot {Slot : Type} [DecidableEq Slot] (versions : Slot → Mapping Key Value)
    (slot : Slot) (update : Mapping Key Value → Mapping Key Value) :=
  fun s => if s = slot then update (versions s) else versions s

omit [DecidableEq Key] in
theorem snapshot_survives {Slot : Type} [DecidableEq Slot]
    (versions : Slot → Mapping Key Value) (writer reader : Slot)
    (separate : reader ≠ writer) (updates : List (Mapping Key Value → Mapping Key Value)) :
    updates.foldl (fun v step => updateSlot v writer step) versions reader =
      versions reader := by
  induction updates generalizing versions with
  | nil => rfl
  | cons u rest ih => simp [List.foldl, ih, updateSlot, separate]

end EnvoyVerification.PersistentMap
