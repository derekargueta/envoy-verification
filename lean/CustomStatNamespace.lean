namespace EnvoyVerification.CustomStatNamespace

-- The head is the part before the first dot. A singleton has no separator.
def strip {Part : Type} (registered : Part → Bool) : List Part → Option (List Part)
  | head :: next :: rest => if registered head then some (next :: rest) else none
  | _ => none

theorem only_registered_head {Part : Type} (registered : Part → Bool)
    (head next : Part) (rest : List Part) :
    strip registered (head :: next :: rest) = some (next :: rest) ↔
      registered head = true := by
  cases h : registered head <;> simp [strip, h]

theorem no_separator {Part : Type} (registered : Part → Bool) (head : Part) :
    strip registered [head] = none := rfl

theorem later_components_irrelevant {Part : Type} (registered : Part → Bool)
    (head : Part) (tail : List Part) (nonempty : tail ≠ []) (unregistered : registered head = false) :
    strip registered (head :: tail) = none := by
  cases tail with
  | nil => contradiction
  | cons next rest => simp [strip, unregistered]

theorem extend_suffix {Part : Type} (registered : Part → Bool)
    (head next : Part) (tail more : List Part) :
    strip registered (head :: next :: (tail ++ more)) =
      (strip registered (head :: next :: tail)).map (· ++ more) := by
  cases h : registered head <;> simp [strip, h]

-- A trailing separator yields a present but empty suffix component.
example : strip (fun part : String => part == "app") ["app", ""] = some [""] :=
  by decide

end EnvoyVerification.CustomStatNamespace
