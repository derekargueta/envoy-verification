import Std

namespace PriorityLoad

def allocate : List Nat → Nat → List Nat × Nat
  | [], budget => ([], budget)
  | cap :: rest, budget =>
    let assigned := min cap budget
    let (later, remaining) := allocate rest (budget - assigned)
    (assigned :: later, remaining)

theorem allocate_conserves (caps : List Nat) (budget : Nat) :
    (allocate caps budget).1.sum + (allocate caps budget).2 = budget := by
  induction caps generalizing budget with
  | nil => simp [allocate]
  | cons cap rest ih =>
    have fits := Nat.min_le_right cap budget
    have later := ih (budget - min cap budget)
    simp only [allocate, List.sum_cons]
    omega

theorem allocate_remaining (caps : List Nat) (budget : Nat) :
    (allocate caps budget).2 = budget - caps.sum := by
  induction caps generalizing budget with
  | nil => simp [allocate]
  | cons cap rest ih =>
    simp only [allocate, List.sum_cons, ih]
    omega

def capacities (budget divisor : Nat) (availability : List Nat) : List Nat :=
  availability.map fun available => budget * available / divisor

private theorem floor_slot (budget divisor available : Nat) (positive : 0 < divisor) :
    budget * available < divisor * (budget * available / divisor + 1) := by
  rw [Nat.mul_comm divisor]
  exact (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)

private theorem floor_envelope (budget divisor : Nat) (positive : 0 < divisor)
    (availability : List Nat) :
    budget * availability.sum ≤ divisor *
      ((capacities budget divisor availability).sum + availability.length) := by
  induction availability with
  | nil => simp [capacities]
  | cons head rest ih =>
    have slot := floor_slot budget divisor head positive
    simp only [capacities, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      at ih ⊢
    rw [Nat.mul_add] at slot
    omega

private theorem floor_envelope_strict (budget divisor head : Nat) (positive : 0 < divisor)
    (rest : List Nat) :
    budget * (head :: rest).sum < divisor *
      ((capacities budget divisor (head :: rest)).sum + (head :: rest).length) := by
  have tail := floor_envelope budget divisor positive rest
  have slot := floor_slot budget divisor head positive
  simp only [capacities, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    at tail ⊢
  rw [Nat.mul_add] at slot
  omega

theorem remainder_lt_slot_count (budget divisor head : Nat) (positive : 0 < divisor)
    (rest : List Nat) (enough : divisor ≤ (head :: rest).sum) :
    (allocate (capacities budget divisor (head :: rest)) budget).2 < (head :: rest).length := by
  rw [allocate_remaining]
  by_cases small :
      budget - (capacities budget divisor (head :: rest)).sum < (head :: rest).length
  · exact small
  · have lengthPositive : 0 < (head :: rest).length := by simp
    have capacityBound :
        (capacities budget divisor (head :: rest)).sum + (head :: rest).length ≤ budget := by
      omega
    have lower := Nat.mul_le_mul_left budget enough
    have upper := Nat.mul_le_mul_left divisor capacityBound
    have strict := floor_envelope_strict budget divisor head positive rest
    rw [Nat.mul_comm budget divisor] at lower
    omega

-- Each pair carries the slot's availability and its provisional assignment.
def award : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (available, assigned) :: rest, remaining =>
    if available = 0 then (available, assigned) :: award rest remaining
    else (available, assigned + remaining) :: rest

theorem award_assigns_all (slots : List (Nat × Nat)) (remaining : Nat)
    (eligible : ∃ slot ∈ slots, 0 < slot.1) :
    ((award slots remaining).map Prod.snd).sum = (slots.map Prod.snd).sum + remaining := by
  induction slots with
  | nil => simp at eligible
  | cons slot rest ih =>
    obtain ⟨available, assigned⟩ := slot
    by_cases empty : available = 0
    · have later : ∃ slot ∈ rest, 0 < slot.1 := by
        obtain ⟨slot, member, positive⟩ := eligible
        rcases List.mem_cons.mp member with first | other
        · subst slot
          simp [empty] at positive
        · exact ⟨slot, other, positive⟩
      simp [award, empty, ih later, Nat.add_assoc]
    · simp [award, empty, Nat.add_right_comm]

end PriorityLoad
