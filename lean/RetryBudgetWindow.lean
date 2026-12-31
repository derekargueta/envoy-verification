import Std

namespace RetryBudgetWindow

structure Window where
  total : Nat
  recording : Nat
  current : Nat
  closed : List Nat
  retiring : Nat

def conserved (window : Window) : Prop :=
  window.total = window.recording + window.current + window.closed.sum + window.retiring

def beginRequest (window : Window) : Window :=
  {window with total := window.total + 1, recording := window.recording + 1}

def finishRequest (window : Window) : Window :=
  {window with recording := window.recording - 1, current := window.current + 1}

def rotate (window : Window) (drop : Bool) : Window :=
  let slots := window.closed ++ [window.current]
  if drop then
    {window with current := 0, closed := slots.tail, retiring := slots.headD 0}
  else
    {window with current := 0, closed := slots}

def expire (window : Window) : Window :=
  {window with total := window.total - window.retiring, retiring := 0}

theorem begin_preserves (window : Window) (valid : conserved window) :
    conserved (beginRequest window) := by
  simp only [conserved, beginRequest] at *
  omega

theorem finish_preserves (window : Window) (valid : conserved window)
    (recording : 0 < window.recording) : conserved (finishRequest window) := by
  simp only [conserved, finishRequest] at *
  omega

theorem rotate_preserves (window : Window) (drop : Bool) (valid : conserved window)
    (idle : window.retiring = 0) : conserved (rotate window drop) := by
  have sumSnoc (slots : List Nat) (current : Nat) :
      (slots ++ [current]).sum = slots.sum + current := by
    induction slots with
    | nil => simp
    | cons head tail ih => simp [ih, Nat.add_assoc]
  cases drop
  · simp [conserved, rotate, sumSnoc] at *
    omega
  · cases window with
    | mk total recording current closed retiring =>
      cases closed <;> simp [conserved, rotate, sumSnoc] at * <;> omega

theorem expire_preserves (window : Window) (valid : conserved window) :
    conserved (expire window) := by
  simp only [conserved, expire] at *
  omega

def retryLimit (percent requests floor : Nat) : Nat :=
  max floor (percent * requests / 100)

theorem floor_applies (percent requests floor : Nat) : floor ≤ retryLimit percent requests floor :=
  Nat.le_max_left _ _

theorem more_requests_raise_or_keep_limit (percent before after floor : Nat) (le : before ≤ after) :
    retryLimit percent before floor ≤ retryLimit percent after floor := by
  have scaled := Nat.mul_le_mul_left percent le
  unfold retryLimit
  omega

end RetryBudgetWindow
