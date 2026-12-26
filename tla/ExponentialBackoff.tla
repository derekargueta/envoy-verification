------------------------- MODULE ExponentialBackoff -------------------------
EXTENDS Naturals
CONSTANT StrictLimit
VARIABLES base, cap, window, expected, lastWindow, delay
vars == <<base, cap, window, expected, lastWindow, delay>>
Init == /\ cap \in 1..9 /\ base \in 1..cap
        /\ window = base /\ expected = base /\ lastWindow = base /\ delay = 0

NextDelay(r) ==
  /\ lastWindow' = window
  /\ delay' = r % window
  /\ window' = IF (IF StrictLimit THEN window < cap \div 2 ELSE window <= cap \div 2)
               THEN 2 * window ELSE cap
  /\ expected' = IF 2 * expected > cap THEN cap ELSE 2 * expected
  /\ UNCHANGED <<base, cap>>

Reset == /\ window' = base /\ expected' = base
         /\ UNCHANGED <<base, cap, lastWindow, delay>>

Next == Reset \/ (\E r \in 0..12 : NextDelay(r))
Spec == Init /\ [][Next]_vars
WindowMatches == window = expected
DelayInBounds == delay < lastWindow /\ lastWindow <= cap /\ window \in 1..cap
=============================================================================
