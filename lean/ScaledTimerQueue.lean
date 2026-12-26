namespace EnvoyVerification.ScaledTimerQueue

abbrev Timer (Id : Type) := Id × Nat

def due {Id : Type} (offset now : Nat) (timer : Timer Id) : Bool :=
  decide (timer.2 + offset ≤ now)

theorem common_offset_preserves_order (earlier later offset : Nat) :
    earlier + offset ≤ later + offset ↔ earlier ≤ later := by omega

theorem front_is_earliest {Id : Type} (head : Timer Id) (rest : List (Timer Id))
    (sorted : (head :: rest).Pairwise (fun a b => a.2 ≤ b.2))
    (timer : Timer Id) (mem : timer ∈ rest) (offset : Nat) :
    head.2 + offset ≤ timer.2 + offset :=
  Nat.add_le_add_right ((List.pairwise_cons.mp sorted).1 timer mem) offset

theorem later_not_due_if_head_not_due {Id : Type} (head : Timer Id)
    (rest : List (Timer Id)) (sorted : (head :: rest).Pairwise (fun a b => a.2 ≤ b.2))
    (offset now : Nat) (early : due offset now head = false) (timer : Timer Id)
    (mem : timer ∈ rest) : due offset now timer = false := by
  have order := front_is_earliest head rest sorted timer mem offset
  simp [due] at early ⊢
  omega

theorem expired_prefix_exact {Id : Type} (timers : List (Timer Id)) (offset now : Nat)
    (sorted : timers.Pairwise (fun a b => a.2 ≤ b.2)) :
    timers.takeWhile (due offset now) = timers.filter (due offset now) := by
  induction timers with
  | nil => rfl
  | cons head rest ih =>
    by_cases ready : due offset now head = true
    · simp [List.takeWhile, ready, ih (List.pairwise_cons.mp sorted).2]
    · have early : due offset now head = false := Bool.eq_false_iff.mpr ready
      have empty : (rest.filter (due offset now)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro timer mem
        exact Bool.eq_false_iff.mp (later_not_due_if_head_not_due head rest sorted offset now early timer mem)
      simp [List.takeWhile, early, empty]

theorem append_latest {Id : Type} (queue : List (Timer Id)) (timer : Timer Id)
    (sorted : queue.Pairwise (fun a b => a.2 ≤ b.2))
    (clock : ∀ item ∈ queue, item.2 ≤ timer.2) :
    (queue ++ [timer]).Pairwise (fun a b => a.2 ≤ b.2) := by
  apply List.pairwise_append.mpr
  refine ⟨sorted, by simp, ?_⟩
  intro a member b last
  have same : b = timer := by simpa using last
  subst b
  exact clock a member

theorem cancellation_preserves_order {Id : Type} (queue : List (Timer Id))
    (keep : Timer Id → Bool) (sorted : queue.Pairwise (fun a b => a.2 ≤ b.2)) :
    (queue.filter keep).Pairwise (fun a b => a.2 ≤ b.2) :=
  sorted.sublist List.filter_sublist

end EnvoyVerification.ScaledTimerQueue
