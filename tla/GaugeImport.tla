-------------------------- MODULE GaugeImport --------------------------
EXTENDS Naturals
CONSTANT MaskNeverImport
VARIABLES child, parent, mode, phase, staged
vars == <<child, parent, mode, phase, staged>>

Init == /\ child = 0 /\ parent = 0 /\ mode = "unknown"
        /\ phase = "idle" /\ staged = 0

Check(p) == /\ phase = "idle" /\ mode # "never"
            /\ phase' = "accepted" /\ staged' = p
            /\ UNCHANGED <<child, parent, mode>>

Write == /\ phase = "accepted" /\ phase' = "idle"
         /\ parent' = staged /\ UNCHANGED <<child, mode, staged>>

Promote == /\ mode = "unknown" /\ mode' = "never" /\ parent' = 0
           /\ UNCHANGED <<child, phase, staged>>

Accumulate == /\ mode = "unknown" /\ mode' = "accumulate"
              /\ UNCHANGED <<child, parent, phase, staged>>

SetChild(n) == /\ child' = n /\ UNCHANGED <<parent, mode, phase, staged>>

Next == Write \/ Promote \/ Accumulate \/ (\E n \in 0..2 : Check(n) \/ SetChild(n))
Spec == Init /\ [][Next]_vars
Value == IF MaskNeverImport /\ mode = "never" THEN child ELSE child + parent
ChildOnly == mode = "never" => Value = child
ParentIncluded == mode # "never" => Value = child + parent
=========================================================================
