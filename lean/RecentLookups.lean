namespace EnvoyVerification.RecentLookups

abbrev Entry (Key : Type) := Key × Nat

def touch {Key : Type} [DecidableEq Key] (capacity : Nat) (entries : List (Entry Key))
    (key : Key) : List (Entry Key) :=
  match capacity with
  | 0 => []
  | room + 1 =>
    let count := ((entries.find? (fun e => e.1 == key)).map Prod.snd).getD 0
    (key, count + 1) :: (entries.filter fun e => e.1 != key).take room

theorem bounded {Key : Type} [DecidableEq Key] (capacity : Nat)
    (entries : List (Entry Key)) (key : Key) :
    (touch capacity entries key).length ≤ capacity := by
  cases capacity <;> simp [touch, Nat.min_le_left]

theorem touched_first {Key : Type} [DecidableEq Key] (room : Nat)
    (entries : List (Entry Key)) (key : Key) :
    ((touch (room + 1) entries key).head?).map Prod.fst = some key := rfl

theorem hit_keeps_tail {Key : Type} [DecidableEq Key] (room : Nat)
    (entries : List (Entry Key)) (key : Key) (count : Nat)
    (fits : entries.length ≤ room) (different : ∀ e ∈ entries, e.1 ≠ key) :
    touch (room + 1) ((key, count) :: entries) key = (key, count + 1) :: entries := by
  have clean : (entries.filter fun e => e.1 != key) = entries := by
    apply List.filter_eq_self.mpr
    intro e member
    simpa using different e member
  simp [touch, clean, List.take_of_length_le fits]

-- A two-event sliding window would contain only b, whereas the LRU still keeps a.
example : touch 2 (touch 2 (touch 2 [] 'a') 'b') 'b' = [('b', 2), ('a', 1)] :=
  by decide

end EnvoyVerification.RecentLookups
