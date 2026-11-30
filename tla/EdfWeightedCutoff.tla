---------------------- MODULE EdfWeightedCutoff ----------------------
EXTENDS Naturals
CONSTANTS MaxPicks, ExtraRound
VARIABLES w, p, fast, slow, observed
vars == <<w, p, fast, slow, observed>>
Hosts == {1,2,3}
Total == w[1] + w[2] + w[3]
Count(a) == a[1] + a[2] + a[3]
Deadline(a,h) == (a[h] + 1) * (6 \div w[h])
First(a,h) == \A k \in Hosts : Deadline(a,h) <= Deadline(a,k)
Advance(a,h) == [a EXCEPT ![h] = @ + 1]
Quota(h) == IF p = 0 THEN 0 ELSE (p * w[h] - 1) \div Total

Init ==
  /\ w \in [Hosts -> 1..3]
  /\ p \in 0..MaxPicks
  /\ fast = [h \in Hosts |-> Quota(h) + (IF ExtraRound THEN 1 ELSE 0)]
  /\ slow = [h \in Hosts |-> 0]
  /\ observed = 0

CatchUp ==
  /\ Count(slow) < p
  /\ \E h \in Hosts : First(slow,h) /\ slow' = Advance(slow,h)
  /\ UNCHANGED <<fast, observed>>

FinishWarmStart ==
  /\ Count(slow) = p /\ Count(fast) < p
  /\ \E h \in Hosts : First(fast,h) /\ fast' = Advance(fast,h)
  /\ UNCHANGED <<slow, observed>>

Compare ==
  /\ Count(slow) = Count(fast) /\ Count(slow) >= p /\ observed < 6
  /\ \E h,k \in Hosts :
       First(fast,h) /\ First(slow,k) /\
       fast' = Advance(fast,h) /\ slow' = Advance(slow,k)
  /\ observed' = observed + 1

Next == ((CatchUp \/ FinishWarmStart \/ Compare) /\ UNCHANGED <<w,p>>) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
ResidualBound ==
  LET skipped == Quota(1) + Quota(2) + Quota(3)
  IN p > 0 => skipped < p /\ p <= skipped + 3
WithinBudget == Count(fast) <= p + observed
SameDeadline ==
  (Count(fast) = Count(slow) /\ Count(slow) >= p) =>
    \A h,k \in Hosts : (First(fast,h) /\ First(slow,k)) =>
                        Deadline(fast,h) = Deadline(slow,k)
======================================================================
