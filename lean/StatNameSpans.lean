namespace EnvoyVerification.StatNameSpans

inductive Component (α : Type) where
  | symbol (part : α)
  | dynamic (head : α) (tail : List α)
  deriving DecidableEq

def parts {α} : List (Component α) → List α
  | [] => []
  | .symbol x :: rest => x :: parts rest
  | .dynamic x xs :: rest => x :: (xs ++ parts rest)

def spans {α} (i : Nat) : List (Component α) → List (Nat × Nat)
  | [] => []
  | .symbol _ :: rest => spans (i + 1) rest
  | .dynamic _ xs :: rest => (i, i + xs.length) :: spans (i + xs.length + 1) rest

theorem starts_at_or_after {α} (cs : List (Component α)) (i : Nat) :
    ∀ span ∈ spans i cs, i ≤ span.1 := by
  induction cs generalizing i with
  | nil => simp [spans]
  | cons c rest ih =>
    cases c with
    | symbol x =>
      intro s hs
      have := ih (i+1) s hs
      omega
    | dynamic x xs =>
      intro s hs
      simp only [spans, List.mem_cons] at hs
      rcases hs with rfl | h
      · exact Nat.le_refl _
      · have := ih (i + xs.length + 1) s h
        omega

-- Process a symbolic part, or consume one entire inclusive dynamic interval.
-- Fuel bounds the number of output components and is sufficient at wire length.
def decode {α} : Nat → Nat → List α → List (Nat × Nat) → List (Component α)
  | 0, _, _, _ => []
  | _ + 1, _, [], _ => []
  | fuel + 1, i, x :: xs, bounds =>
    match bounds with
    | (first, last) :: more =>
      if first = i then
        .dynamic x (xs.take (last - i)) ::
          decode fuel (last + 1) (xs.drop (last - i)) more
      else .symbol x :: decode fuel (i + 1) xs bounds
    | [] => .symbol x :: decode fuel (i + 1) xs []

theorem round_trip {α} (cs : List (Component α)) (i fuel : Nat) (enough : cs.length ≤ fuel) :
    decode fuel i (parts cs) (spans i cs) = cs := by
  induction cs generalizing i fuel with
  | nil => cases fuel <;> simp [parts, decode]
  | cons c rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have remaining : rest.length ≤ fuel := by simpa using enough
      cases c with
      | symbol x =>
        cases hs : spans (i + 1) rest with
        | nil => simpa [parts, spans, decode, hs] using
                   congrArg (List.cons (.symbol x)) (ih (i+1) fuel remaining)
        | cons bound tail =>
          obtain ⟨first, last⟩ := bound
          have member : (first,last) ∈ spans (i+1) rest := by simp [hs]
          have later := starts_at_or_after rest (i+1) _ member
          have different : first ≠ i := by simp at later; omega
          simpa [parts, spans, decode, hs, different] using
            congrArg (List.cons (.symbol x)) (ih (i+1) fuel remaining)
      | dynamic x xs =>
        have width : i + xs.length - i = xs.length := by omega
        simp [parts, spans, decode, width, ih _ fuel remaining]

theorem decode_wire {α} (cs : List (Component α)) :
    decode (parts cs).length 0 (parts cs) (spans 0 cs) = cs := by
  apply round_trip
  induction cs with
  | nil => simp [parts]
  | cons c rest ih =>
    cases c <;> simp [parts] at * <;> omega

theorem wire_injective {α} {a b : List (Component α)}
    (sameParts : parts a = parts b) (sameSpans : spans 0 a = spans 0 b) : a = b := by
  calc
    a = _ := (decode_wire a).symm
    _ = _ := by rw [sameParts, sameSpans]
    _ = b := decode_wire b

end EnvoyVerification.StatNameSpans
