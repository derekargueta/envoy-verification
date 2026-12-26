namespace EnvoyVerification.MetricCatalog

structure Catalog (Key : Type) where
  live : Key → Bool
  sinked : Key → Bool

variable {Key : Type} [DecidableEq Key]

def put (f : Key → Bool) (key : Key) (value : Bool) :=
  fun k => if k = key then value else f k

def exact (eligible : Key → Bool) (s : Catalog Key) :=
  ∀ key, s.sinked key = (s.live key && eligible key)

def install (eligible live : Key → Bool) : Catalog Key :=
  ⟨live, fun k => live k && eligible k⟩

omit [DecidableEq Key] in
theorem install_exact (eligible live : Key → Bool) : exact eligible (install eligible live) :=
  fun _ => rfl

def add (eligible : Key → Bool) (s : Catalog Key) (key : Key) : Catalog Key :=
  if s.live key then s else ⟨put s.live key true, put s.sinked key (eligible key)⟩

def remove (s : Catalog Key) (key : Key) : Catalog Key :=
  ⟨put s.live key false, put s.sinked key false⟩

theorem add_exact (eligible : Key → Bool) (s : Catalog Key) (key : Key)
    (before : exact eligible s) : exact eligible (add eligible s key) := by
  intro k
  by_cases live : s.live key = true
  · simpa [add, live] using before k
  · by_cases same : k = key <;> simp [add, live, put, same, before k]

theorem remove_exact (eligible : Key → Bool) (s : Catalog Key) (key : Key)
    (before : exact eligible s) : exact eligible (remove s key) := by
  intro k
  by_cases same : k = key <;> simp [remove, put, same, before k]

theorem duplicate_is_unchanged (eligible : Key → Bool) (s : Catalog Key) (key : Key)
    (live : s.live key = true) : add eligible s key = s := by simp [add, live]

theorem no_stale_sink (s : Catalog Key) (key : Key) :
    (remove s key).sinked key = false := by simp [remove, put]

inductive Change (Key : Type) where
  | register (key : Key)
  | unregister (key : Key)

def applyChange (eligible : Key → Bool) (s : Catalog Key) : Change Key → Catalog Key
  | .register k => add eligible s k
  | .unregister k => remove s k

theorem exact_after_changes (eligible : Key → Bool) (s : Catalog Key)
    (before : exact eligible s) (changes : List (Change Key)) :
    exact eligible (changes.foldl (applyChange eligible) s) := by
  induction changes generalizing s with
  | nil => exact before
  | cons change rest ih =>
    cases change with
    | register k => exact ih _ (add_exact eligible s k before)
    | unregister k => exact ih _ (remove_exact eligible s k before)

end EnvoyVerification.MetricCatalog
