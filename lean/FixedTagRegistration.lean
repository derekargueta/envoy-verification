import Std

namespace FixedTagRegistration

abbrev Tag := String × String

def lookup (name : String) : List Tag → Option String
  | [] => none
  | (key, value) :: rest => if key = name then some value else lookup name rest

def register (existing : List Tag) (tag : Tag) : List Tag :=
  if (lookup tag.1 existing).isSome then existing else existing ++ [tag]

def firstWins (cli bootstrap : List Tag) : List Tag :=
  (cli ++ bootstrap).foldl register []

theorem lookup_append (name : String) (front tail : List Tag) :
    lookup name (front ++ tail) =
      (lookup name front).orElse (fun _ => lookup name tail) := by
  induction front with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨key, value⟩ := tag
    by_cases equal : key = name <;> simp [lookup, equal, ih, Option.orElse]

theorem lookup_after_register (name : String) (existing : List Tag) (tag : Tag) :
    lookup name (register existing tag) = lookup name (existing ++ [tag]) := by
  unfold register
  split
  · rename_i present
    obtain ⟨key, value⟩ := tag
    rw [lookup_append]
    by_cases equal : key = name
    · subst key
      cases known : lookup name existing <;> simp_all [Option.orElse]
    · cases known : lookup name existing <;> simp [lookup, equal, Option.orElse]
  · rfl

theorem lookup_after_fold (name : String) (existing input : List Tag) :
    lookup name (input.foldl register existing) = lookup name (existing ++ input) := by
  induction input generalizing existing with
  | nil => simp
  | cons tag rest ih =>
    rw [List.foldl_cons, ih, lookup_append, lookup_after_register,
      ← lookup_append, List.append_assoc]
    rfl

theorem fixed_tag_first_occurrence (name : String) (cli bootstrap : List Tag) :
    lookup name (firstWins cli bootstrap) = lookup name (cli ++ bootstrap) := by
  simpa [firstWins] using lookup_after_fold name [] (cli ++ bootstrap)

theorem cli_tag_precedes_bootstrap (name value : String) (cli bootstrap : List Tag)
    (first : lookup name cli = some value) :
    lookup name (firstWins cli bootstrap) = some value := by
  rw [fixed_tag_first_occurrence, lookup_append, first]
  rfl

end FixedTagRegistration
