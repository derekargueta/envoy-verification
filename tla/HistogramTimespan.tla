----------------------- MODULE HistogramTimespan -----------------------
EXTENDS Naturals, Sequences

CONSTANT RoundUpMicros
VARIABLES phase, unit, start, now, samples, calls, lastRead
vars == <<phase, unit, start, now, samples, calls, lastRead>>

Times == {0, 1, 999, 1000, 1001, 999999, 1000000, 1000001}
Units == {"ns", "us", "ms", "null"}
Scale(u) == CASE u = "ns" -> 1 [] u = "us" -> 1000 [] OTHER -> 1000000
Ticks(u, delta) ==
  IF u = "null" THEN 0
  ELSE IF RoundUpMicros /\ u = "us" THEN (delta + 999) \div 1000
  ELSE delta \div Scale(u)

Init == /\ phase = "open" /\ unit \in Units
        /\ start \in Times /\ now = start
        /\ samples = <<>> /\ calls = 0 /\ lastRead = <<>>

Advance(t) == /\ phase = "open" /\ t > now /\ now' = t
              /\ UNCHANGED <<phase, unit, start, samples, calls, lastRead>>

Observe == /\ phase = "open" /\ lastRead' = <<now, (now - start) \div 1000000>>
           /\ UNCHANGED <<phase, unit, start, now, samples, calls>>

Complete == /\ phase = "open" /\ calls < 2
            /\ calls' = calls + 1
            /\ samples' = Append(samples, <<now, Ticks(unit, now - start)>>)
            /\ UNCHANGED <<phase, unit, start, now, lastRead>>

Destroy == /\ phase = "open" /\ phase' = "closed"
           /\ UNCHANGED <<unit, start, now, samples, calls, lastRead>>

Next == Observe \/ Complete \/ Destroy \/ (\E t \in Times : Advance(t)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars

Brackets(sample, divisor) ==
  LET delta == sample[1] - start
      represented == sample[2] * divisor
  IN represented <= delta /\ delta < represented + divisor

SamplesMatchUnit ==
  \A i \in DOMAIN samples :
    IF unit = "null" THEN samples[i][2] = 0 ELSE Brackets(samples[i], Scale(unit))

ElapsedUsesMillis == IF lastRead = <<>> THEN TRUE ELSE Brackets(lastRead, 1000000)
OneSamplePerCompletion == Len(samples) = calls
========================================================================
