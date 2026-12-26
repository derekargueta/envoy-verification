namespace EnvoyVerification.InlineMap

abbrev Mapping (Key Value : Type) := Key → Option Value

structure Split (Key Value : Type) where
  inlineEntries : Mapping Key Value
  dynamicEntries : Mapping Key Value

variable {Key Value : Type} [DecidableEq Key]

def visible (registered : Key → Bool) (s : Split Key Value) (key : Key) :=
  if registered key then s.inlineEntries key else s.dynamicEntries key

def replace (m : Mapping Key Value) (key : Key) (v : Option Value) : Mapping Key Value :=
  fun k => if k = key then v else m k

def write (registered : Key → Bool) (s : Split Key Value) (key : Key) (v : Option Value) :
    Split Key Value :=
  if registered key then {s with inlineEntries := replace s.inlineEntries key v}
  else {s with dynamicEntries := replace s.dynamicEntries key v}

def routed (registered : Key → Bool) (s : Split Key Value) : Prop :=
  ∀ key, registered key = true → s.dynamicEntries key = none

theorem writes_preserve_routing (registered : Key → Bool) (s : Split Key Value)
    (key : Key) (v : Option Value) (wellFormed : routed registered s) :
    routed registered (write registered s key v) := by
  intro k hk
  cases h : registered key
  · have different : k ≠ key := by intro e; subst k; simp_all
    simpa [write, h, replace, different] using wellFormed k hk
  · simpa [write, h] using wellFormed k hk

omit [DecidableEq Key] in
theorem dynamic_first_lookup (registered : Key → Bool) (s : Split Key Value)
    (key : Key) (wellFormed : routed registered s) :
    (s.dynamicEntries key).orElse (fun _ => if registered key then s.inlineEntries key else none) =
      visible registered s key := by
  cases h : registered key
  · cases dyn : s.dynamicEntries key <;> simp [visible, h, dyn, Option.orElse]
  · simp [visible, h, wellFormed key h, Option.orElse]

theorem write_refines (registered : Key → Bool) (s : Split Key Value)
    (key : Key) (v : Option Value) :
    visible registered (write registered s key v) = replace (visible registered s) key v := by
  funext k
  by_cases same : k = key
  · subst k
    cases h : registered key <;> simp [visible, write, replace, h]
  · cases h : registered key <;> cases g : registered k <;>
      simp [visible, write, replace, h, g, same]

def insert (registered : Key → Bool) (s : Split Key Value) (key : Key) (v : Value) :=
  match visible registered s key with
  | some old => (s, old, false)
  | none => (write registered s key (some v), v, true)

theorem duplicate_returns_original (registered : Key → Bool) (s : Split Key Value)
    (key : Key) (old new : Value) (present : visible registered s key = some old) :
    insert registered s key new = (s, old, false) := by simp [insert, present]

omit [DecidableEq Key] in
theorem handles_agree_with_keys (registered : Key → Bool) (s : Split Key Value)
    (key : Key) (hasHandle : registered key = true) :
    visible registered s key = s.inlineEntries key := by simp [visible, hasHandle]

theorem insertion_then_erase (registered : Key → Bool) (s : Split Key Value)
    (key : Key) (v : Value) (missing : visible registered s key = none) :
    visible registered (write registered (insert registered s key v).1 key none) =
      visible registered s := by
  simp only [insert, missing]
  rw [write_refines, write_refines]
  funext k
  by_cases same : k = key
  · subst k
    simp [replace, missing]
  · simp [replace, same]

end EnvoyVerification.InlineMap
