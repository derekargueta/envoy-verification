import Std

namespace StatsdHistogramUnits

inductive Unit where
  | nanoseconds | microseconds | milliseconds | unspecified | bytes | percent | null
  deriving DecidableEq

inductive Suffix where
  | timer | histogram
  deriving DecidableEq

structure Sample where
  suffix : Suffix
  numerator : Nat
  denominator : Nat

def timerDivisor (unit : Unit) (enabled : Bool) : Nat :=
  if enabled then
    match unit with
    | .nanoseconds => 1000000
    | .microseconds => 1000
    | _ => 1
  else 1

def encode (unit : Unit) (enabled : Bool) (value : Nat) : Sample :=
  match unit with
  | .percent => ⟨.histogram, value, 1000000⟩
  | _ => ⟨.timer, value, timerDivisor unit enabled⟩

def SameValue (a b : Sample) : Prop :=
  a.numerator * b.denominator = b.numerator * a.denominator

theorem percent_independent (enabled : Bool) (value : Nat) :
    encode .percent enabled value = ⟨.histogram, value, 1000000⟩ := rfl

theorem no_scaling_for_legacy_timer (unit : Unit) (value : Nat) (timer : unit ≠ .percent) :
    encode unit false value = ⟨.timer, value, 1⟩ := by
  cases unit <;> simp_all [encode, timerDivisor]

theorem positive_sample_has_positive_ratio (unit : Unit) {sample : Nat}
    (positive : 0 < sample) :
    0 < (encode unit true sample).numerator ∧
      0 < (encode unit true sample).denominator := by
  cases unit <;> simp [encode, timerDivisor, positive]

theorem same_timer_across_time_units (milliseconds : Nat) :
    SameValue (encode .milliseconds true milliseconds)
      (encode .nanoseconds true (milliseconds * 1000000)) ∧
    SameValue (encode .milliseconds true milliseconds)
      (encode .microseconds true (milliseconds * 1000)) := by
  simp [SameValue, encode, timerDivisor]

theorem same_timer_at_submillisecond_precision (microseconds : Nat) :
    SameValue (encode .microseconds true microseconds)
      (encode .nanoseconds true (microseconds * 1000)) := by
  simp [SameValue, encode, timerDivisor, Nat.mul_assoc]


-- On the supported signed 64-bit duration representation, the upper half wraps below zero.
def legacyTcpInteger (sample : Nat) : Int :=
  if sample < 9223372036854775808 then Int.ofNat sample
  else Int.ofNat sample - 18446744073709551616

theorem legacy_tcp_upper_half_is_negative {sample : Nat}
    (aboveSignedMax : 9223372036854775808 ≤ sample)
    (fitsUnsigned : sample < 18446744073709551616) :
    legacyTcpInteger sample < 0 := by
  unfold legacyTcpInteger
  rw [if_neg (by omega)]
  have bounded : Int.ofNat sample < Int.ofNat 18446744073709551616 :=
    Int.ofNat_lt.mpr fitsUnsigned
  change Int.ofNat sample < 18446744073709551616 at bounded
  omega

theorem legacy_tcp_max_unsigned_is_negative_one :
    legacyTcpInteger 18446744073709551615 = -1 := by decide

end StatsdHistogramUnits
