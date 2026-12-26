namespace EnvoyVerification.CompiledStringMap

abbrev Key := List Nat
abbrev Entries (Value : Type) := List (Key × Value)

def lookup {Value : Type} (entries : Entries Value) (key : Key) : Option Value :=
  (entries.find? fun entry => entry.1 == key).map Prod.snd

def useBucket {Value : Type} (entries : Entries Value) (key : Key) (index : Nat) :
    Entries Value :=
  entries.filter fun entry =>
    entry.1.length == key.length && entry.1[index]? == key[index]?

theorem bucket_preserves_lookup {Value : Type} (entries : Entries Value)
    (key : Key) (index : Nat) :
    lookup (useBucket entries key index) key = lookup entries key := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨candidate, value⟩ := entry
    by_cases same : candidate = key
    · subst candidate
      simp [lookup, useBucket]
    · by_cases keep : candidate.length == key.length && candidate[index]? == key[index]?
      · simpa [lookup, useBucket, same, keep] using ih
      · simpa [lookup, useBucket, same, keep] using ih

def buckets {Value : Type} (entries : Entries Value) (key : Key) (indices : List Nat) :
    Entries Value :=
  indices.foldl (fun remaining index => useBucket remaining key index) entries

theorem passes_preserve_lookup {Value : Type} (entries : Entries Value) (key : Key)
    (indices : List Nat) : lookup (buckets entries key indices) key = lookup entries key := by
  induction indices generalizing entries with
  | nil => rfl
  | cons index rest ih =>
    simp only [buckets, List.foldl_cons] at ⊢
    exact (ih (useBucket entries key index)).trans (bucket_preserves_lookup entries key index)

theorem leaf_checks_full_key {Value : Type} (stored query : Key) (value : Value)
    (different : stored ≠ query) : lookup [(stored, value)] query = none := by
  simp [lookup, different]

end EnvoyVerification.CompiledStringMap
