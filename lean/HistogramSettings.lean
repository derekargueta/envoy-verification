namespace EnvoyVerification.HistogramSettings

-- Each call sees one stat name; the Boolean is the result of its matcher.
def firstProvided {Value : Type} : List (Bool × Option Value) → Option Value
  | [] => none
  | (true, some value) :: _ => some value
  | _ :: rest => firstProvided rest

theorem append_after_match {Value : Type} (rules later : List (Bool × Option Value))
    (value : Value) (found : firstProvided rules = some value) :
    firstProvided (rules ++ later) = some value := by
  induction rules with
  | nil => simp [firstProvided] at found
  | cons rule rest ih =>
    rcases rule with ⟨m, v⟩
    cases m <;> cases v <;> simp_all [firstProvided]

theorem append_if_unset {Value : Type} (rules later : List (Bool × Option Value))
    (unset : firstProvided rules = none) :
    firstProvided (rules ++ later) = firstProvided later := by
  induction rules with
  | nil => rfl
  | cons rule rest ih =>
    rcases rule with ⟨m, v⟩
    cases m <;> cases v <;> simp_all [firstProvided]

theorem matching_but_unspecified_field_is_skipped {Value : Type}
    (rules : List (Bool × Option Value)) :
    firstProvided ((true, none) :: rules) = firstProvided rules := rfl

end EnvoyVerification.HistogramSettings
