------------------------- MODULE LowerBoundBackoff -------------------------
EXTENDS Naturals
CONSTANT ExtendOddWindow
VARIABLES minimum, last, random
vars == <<minimum, last, random>>
Mins == 2..11
Words == 0..31
Width(m) == IF ExtendOddWindow THEN (m + 1) \div 2 ELSE m \div 2
Draw(m, r) == m + (r % Width(m))

Init == /\ minimum \in Mins /\ random = 0 /\ last = minimum
Sample(r) == /\ random' = r /\ last' = Draw(minimum, r)
             /\ UNCHANGED minimum
Reset == UNCHANGED vars
Next == Reset \/ (\E r \in Words : Sample(r))
Spec == Init /\ [][Next]_vars

IntegerWindow == minimum <= last /\ last < minimum + (minimum \div 2)
DocumentedRange == minimum <= last /\ 2 * last < 3 * minimum
EveryDelayReachable ==
  \A d \in minimum..(minimum + (minimum \div 2) - 1) :
    \E r \in Words : ENABLED (Sample(r) /\ last' = d)
=============================================================================
