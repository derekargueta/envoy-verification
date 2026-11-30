namespace EnvoyVerification.LuaTimestamp

-- Counts before decimal formatting or conversion to Lua's numeric type.
def milliseconds (ns : Int) := ns.tdiv 1000000
def microseconds (ns : Int) := ns.tdiv 1000

private theorem nonnegative_resolution (ns : Int) (h : 0 ≤ ns) :
    (microseconds ns).tdiv 1000 = milliseconds ns := by
  unfold microseconds milliseconds
  rw [Int.tdiv_eq_ediv_of_nonneg h, Int.tdiv_eq_ediv_of_nonneg h]
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.ediv_nonneg h (by decide))]
  omega

theorem resolution_agrees (ns : Int) :
    (microseconds ns).tdiv 1000 = milliseconds ns := by
  by_cases h : 0 ≤ ns
  · exact nonnegative_resolution ns h
  · have positive := nonnegative_resolution (-ns) (by omega)
    simpa [microseconds, milliseconds] using positive

theorem discarded_micros (ns : Int) :
    -1000 < microseconds ns - milliseconds ns * 1000 ∧
    microseconds ns - milliseconds ns * 1000 < 1000 := by
  have decomp := Int.tmod_add_tdiv' (microseconds ns) 1000
  rw [resolution_agrees] at decomp
  have upper := Int.tmod_lt_of_pos (microseconds ns) (b := 1000) (by decide)
  have lower := Int.tmod_lt_of_pos (-(microseconds ns)) (b := 1000) (by decide)
  rw [Int.neg_tmod] at lower
  omega

-- Counts printed in Envoy's real-filter timestamp tests, for one compatible instant.
example : milliseconds 1583879145572237000 = 1583879145572 ∧
    microseconds 1583879145572237000 = 1583879145572237 := by decide

-- Binary64 represents every integer between -2^53 and 2^53 exactly.
-- Compute the tighter range imposed by a signed 64-bit nanosecond clock.
theorem numeric_millis_range (ns : Int)
    (lo : -9223372036854775808 ≤ ns) (hi : ns ≤ 9223372036854775807) :
    -9223372036854 ≤ milliseconds ns ∧ milliseconds ns ≤ 9223372036854 := by
  by_cases nonneg : 0 ≤ ns
  · simp only [milliseconds, Int.tdiv_eq_ediv_of_nonneg nonneg]
    omega
  · have hn : 0 ≤ -ns := by omega
    have eq := Int.tdiv_eq_ediv_of_nonneg (b := 1000000) hn
    rw [Int.neg_tdiv] at eq
    unfold milliseconds
    omega

-- A signed 64-bit clock can generate an odd microsecond count above 2^53.
example : microseconds 9007199254740993000 = 9007199254740993 := by decide

end EnvoyVerification.LuaTimestamp
