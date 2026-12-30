import Std

namespace StatsdTags

structure Tag where
  name : String
  value : String
  deriving DecidableEq

def overrides (metric : List Tag) (tag : Tag) : Bool :=
  metric.any (fun t => t.name == tag.name)

def merge (fixed metric : List Tag) : List Tag :=
  fixed.filter (fun tag => !overrides metric tag) ++ metric

theorem overrides_iff (metric : List Tag) (tag : Tag) :
    overrides metric tag = true ↔ ∃ t ∈ metric, t.name = tag.name := by
  simp [overrides, List.any_eq_true]

theorem overridden_fixed_tag_excluded (fixed metric : List Tag) (tag : Tag)
    (shadowed : ∃ t ∈ metric, t.name = tag.name) :
    tag ∉ fixed.filter (fun t => !overrides metric t) := by
  have found := (overrides_iff metric tag).mpr shadowed
  simp [List.mem_filter, found]

theorem unshadowed_fixed_tag_kept (fixed metric : List Tag) (tag : Tag)
    (present : tag ∈ fixed) (distinct : ¬ ∃ t ∈ metric, t.name = tag.name) :
    tag ∈ fixed.filter (fun t => !overrides metric t) := by
  have missing : overrides metric tag = false :=
    Bool.eq_false_iff.mpr (fun found => distinct ((overrides_iff metric tag).mp found))
  simp [List.mem_filter, present, missing]

theorem metric_suffix_unchanged (fixed metric : List Tag) :
    (merge fixed metric).drop (fixed.filter (fun t => !overrides metric t)).length = metric := by
  simp [merge]

inductive Format where
  | dogStatsd
  | graphite

def tagBlock (format : Format) : List Tag → String
  | [] => ""
  | tags@(_ :: _) =>
    match format with
    | .dogStatsd => "|#" ++ String.intercalate "," (tags.map fun t => t.name ++ ":" ++ t.value)
    | .graphite => ";" ++ String.intercalate ";" (tags.map fun t => t.name ++ "=" ++ t.value)

def line (format : Format) (enabled : Bool) (name valueAndType : String)
    (fixed metric : List Tag) : String :=
  let tags := if enabled then tagBlock format (merge fixed metric) else ""
  match format with
  | .dogStatsd => name ++ ":" ++ valueAndType ++ tags
  | .graphite => name ++ tags ++ ":" ++ valueAndType

theorem disabled_has_no_tags (format : Format) (name valueAndType : String)
    (fixed metric : List Tag) : line format false name valueAndType fixed metric =
      name ++ ":" ++ valueAndType := by
  cases format <;> simp [line]

theorem empty_has_no_delimiter (format : Format) (enabled : Bool) (name valueAndType : String) :
    line format enabled name valueAndType [] [] = name ++ ":" ++ valueAndType := by
  cases format <;> cases enabled <;> simp [line, merge, tagBlock]

end StatsdTags
