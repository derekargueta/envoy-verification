namespace EnvoyVerification.OtelTimestamps

inductive Temporality where
  | gauge
  | delta
  | cumulative

structure Window where
  created : Int
  previous : Int

def initial (created : Int) : Window := ⟨created, created⟩

def finish (w : Window) (now : Int) : Window := {w with previous := now}

def timestamps (w : Window) (now : Int) (kind : Temporality) : Int × Option Int :=
  (now, match kind with
        | .gauge => none
        | .delta => some w.previous
        | .cumulative => some w.created)

theorem initial_delta (created now : Int) :
    timestamps (initial created) now .delta = (now, some created) := rfl

theorem subsequent_delta (w : Window) (last now : Int) :
    timestamps (finish w last) now .delta = (now, some last) := rfl

theorem creation_is_retained (w : Window) (snapshots : List Int) :
    (snapshots.foldl finish w).created = w.created := by
  induction snapshots generalizing w with
  | nil => rfl
  | cons t rest ih => exact ih (finish w t)

theorem cumulative_is_stable (w : Window) (earlier : List Int) (now : Int) :
    timestamps (earlier.foldl finish w) now .cumulative = (now, some w.created) := by
  simp [timestamps, creation_is_retained]

theorem gauge_has_no_start (w : Window) (now : Int) :
    timestamps w now .gauge = (now, none) := rfl

theorem ordered_starts (w : Window) (now start : Int) (kind : Temporality)
    (creationBefore : w.created ≤ now) (previousBefore : w.previous ≤ now)
    (present : (timestamps w now kind).2 = some start) : start ≤ now := by
  cases kind <;> simp_all [timestamps]

def deltaDurations (w : Window) : List Int → List Int
  | [] => []
  | now :: rest => (now - w.previous) :: deltaDurations (finish w now) rest

theorem delta_durations_telescope (w : Window) (snapshots : List Int) :
    (deltaDurations w snapshots).sum = (snapshots.foldl finish w).previous - w.previous := by
  induction snapshots generalizing w with
  | nil => simp [deltaDurations]
  | cons now rest ih =>
    simp only [deltaDurations, List.sum_cons, List.foldl_cons, ih (finish w now)]
    simp only [finish] at ⊢
    omega

end EnvoyVerification.OtelTimestamps
