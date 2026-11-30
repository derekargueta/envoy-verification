--------------------------- MODULE GaugeAdjust ---------------------------
EXTENDS Naturals

CONSTANTS Modulus, SplitAdjust
VARIABLES value, before, add, sub, phase
vars == <<value, before, add, sub, phase>>

Init == /\ value \in 0..(Modulus-1)
        /\ before = value /\ add = 0 /\ sub = 0 /\ phase = "done"

Start == /\ phase = "done"
         /\ before' = value
         /\ add' \in 0..(Modulus-1) /\ sub' \in 0..(Modulus-1)
         /\ sub' <= value + add'
         /\ phase' = "ready" /\ UNCHANGED value

Net == (before + add + Modulus - sub) % Modulus

Apply == /\ phase = "ready"
         /\ IF SplitAdjust THEN /\ value' = (value + add) % Modulus
                                /\ phase' = "subtract"
            ELSE /\ value' = IF add > sub THEN (value + (add - sub)) % Modulus
                              ELSE value - (sub - add)
                 /\ phase' = "done"
         /\ UNCHANGED <<before, add, sub>>

Finish == /\ phase = "subtract"
          /\ value' = (value + Modulus - sub) % Modulus
          /\ phase' = "done" /\ UNCHANGED <<before, add, sub>>

Next == Start \/ Apply \/ Finish
Spec == Init /\ [][Next]_vars
OnlyEndpoints == value \in {before, Net}
CompletedIsNet == phase = "done" => value = Net
=========================================================================
