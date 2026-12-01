namespace EnvoyVerification.LuaVmCount

abbrev Word := BitVec 64

structure Setup where
  extraOwners : Nat
  weight : Word

def contribution : List Setup → Word
  | [] => 0
  | s :: rest => s.weight + contribution rest

theorem contribution_append (xs ys : List Setup) :
    contribution (xs ++ ys) = contribution xs + contribution ys := by
  induction xs with
  | nil => simp [contribution]
  | cons s rest ih => simp [contribution, ih, BitVec.add_assoc]

-- A listed setup always has one or more owners. The constructing reference
-- counts as the first owner, including during a failed configuration attempt.
inductive Step : List Setup → Word → List Setup → Word → Prop where
  | create (xs : List Setup) (g w : Word) :
    Step xs g (⟨0, w⟩ :: xs) (g + w)
  | share (left right : List Setup) (n : Nat) (g w : Word) :
    Step (left ++ ⟨n,w⟩ :: right) g (left ++ ⟨n+1,w⟩ :: right) g
  | dropShared (left right : List Setup) (n : Nat) (g w : Word) :
    Step (left ++ ⟨n+1,w⟩ :: right) g (left ++ ⟨n,w⟩ :: right) g
  | dropLast (left right : List Setup) (g w : Word) :
    Step (left ++ ⟨0,w⟩ :: right) g (left ++ right) (g - w)

theorem preserves {xs ys : List Setup} {g g' : Word} (s : Step xs g ys g')
    (h : g = contribution xs) : g' = contribution ys := by
  cases s with
  | create => rw [h]; simp [contribution, BitVec.add_comm]
  | share | dropShared => simpa [contribution_append, contribution] using h
  | dropLast =>
    rw [BitVec.sub_eq_iff_eq_add, h]
    simp only [contribution_append, contribution]
    ac_rfl

inductive Reachable : List Setup → Word → Prop where
  | empty : Reachable [] 0
  | next {xs ys g g'} : Reachable xs g → Step xs g ys g' → Reachable ys g'

theorem live_count {xs : List Setup} {g : Word} (r : Reachable xs g) : g = contribution xs := by
  induction r with
  | empty => rfl
  | next _ step ih => exact preserves step ih

theorem failed_construction_balances (g w : Word) : g + w - w = g :=
  BitVec.add_sub_cancel g w

-- A weak entry can outlive the setup it named. Across the sweep and
-- publication below, liveness is held fixed and registrations are serialized.
section Registry
variable {Key Id : Type}

def lookup (entries : Key → Option Id) (live : Id → Bool) (key : Key) : Option Id :=
  (entries key).filter live

def sweep (entries : Key → Option Id) (live : Id → Bool) : Key → Option Id :=
  fun key => (entries key).filter live

theorem sweep_preserves_lookup (entries : Key → Option Id) (live : Id → Bool) (k : Key) :
    lookup (sweep entries live) live k = lookup entries live k := by
  cases h : entries k with
  | none => simp [lookup, sweep, h]
  | some id => cases hLive : live id <;> simp [lookup, sweep, h, hLive, Option.filter]

variable [DecidableEq Key]

def publish (entries : Key → Option Id) (live : Id → Bool) (key : Key) (id : Id) :=
  fun k => if k = key then some id else sweep entries live k

theorem publish_reuses_live_others (entries : Key → Option Id) (live : Id → Bool)
    (key other : Key) (id : Id) (different : other ≠ key) :
    lookup (publish entries live key id) live other = lookup entries live other := by
  simpa only [lookup, publish, if_neg different] using sweep_preserves_lookup entries live other

theorem published_is_available (entries : Key → Option Id) (live : Id → Bool)
    (key : Key) (id : Id) (alive : live id = true) :
    lookup (publish entries live key id) live key = some id := by
  simp [lookup, publish, Option.filter, alive]

end Registry

end EnvoyVerification.LuaVmCount
