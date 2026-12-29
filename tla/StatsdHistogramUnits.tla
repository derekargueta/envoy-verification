---- MODULE StatsdHistogramUnits ----
EXTENDS Integers

CONSTANTS TruncateScaledTimer, NarrowTcpRaw
VARIABLES transport, unit, scaling, sample, output

Timers == {"ns", "us", "ms", "unspecified", "bytes", "null"}
Units == Timers \cup {"percent"}
Transports == {"tcp", "udp"}
Samples == {0, 1, 7, 8, 15, 999, 1000, 1001, 999999, 1000000, 1000001}
Vars == <<transport, unit, scaling, sample, output>>

Divisor(u, enabled) ==
    IF ~enabled THEN 1
    ELSE CASE u = "ns" -> 1000000
            [] u = "us" -> 1000
            [] OTHER -> 1

Encode(protocol, u, enabled, n) ==
    IF u = "percent" THEN <<"h", n, 1000000>>
    ELSE LET divisor == Divisor(u, enabled)
         IN IF TruncateScaledTimer THEN <<"ms", n \div divisor, 1>>
            ELSE IF NarrowTcpRaw /\ protocol = "tcp" /\ divisor = 1 /\ n \in 8..15
                 THEN <<"ms", n - 16, 1>>
                 ELSE <<"ms", n, divisor>>

(* The narrowing mutation uses an illustrative four-bit signed representation. *)
Init ==
    /\ transport \in Transports
    /\ unit \in Units
    /\ scaling \in BOOLEAN
    /\ sample \in Samples
    /\ output = Encode(transport, unit, scaling, sample)

Next ==
    /\ transport' \in Transports
    /\ unit' \in Units
    /\ scaling' \in BOOLEAN
    /\ sample' \in Samples
    /\ output' = Encode(transport', unit', scaling', sample')

Spec == Init /\ [][Next]_Vars

NanosecondsPerUnit(u) ==
    CASE u = "ns" -> 1
      [] u = "us" -> 1000
      [] OTHER -> 1000000

(* Compare whole and fractional parts without exceeding TLC's integer range. *)
SameValue(actual, n, divisor) ==
    /\ actual[2] \div actual[3] = n \div divisor
    /\ (actual[2] % actual[3]) * (1000000 \div actual[3]) =
          (n % divisor) * (1000000 \div divisor)

MatchesUnits ==
    /\ output[3] \in {1, 1000, 1000000}
    /\ IF unit = "percent" THEN
           /\ output[1] = "h"
           /\ SameValue(output, sample, 1000000)
       ELSE
           /\ output[1] = "ms"
           /\ IF scaling THEN SameValue(output, sample, 1000000 \div NanosecondsPerUnit(unit))
              ELSE output[2] = sample /\ output[3] = 1
====
