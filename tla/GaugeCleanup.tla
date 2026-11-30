-------------------------- MODULE GaugeCleanup --------------------------
EXTENDS Naturals
CONSTANTS Keys, ClearRetained
VARIABLES child, parent, tracked, pending, expected, phase
vars == <<child, parent, tracked, pending, expected, phase>>
Zero == [k \in Keys |-> 0]
Init == /\ child = Zero /\ parent = Zero /\ expected = Zero
        /\ tracked = {} /\ pending = {} /\ phase = "open"

Import(k,v) == /\ phase = "open"
               /\ parent' = [parent EXCEPT ![k] = v]
               /\ tracked' = tracked \cup {k}
               /\ UNCHANGED <<child, pending, expected, phase>>

Retain(k) == /\ phase = "open" /\ tracked' = tracked \ {k}
             /\ UNCHANGED <<child, parent, pending, expected, phase>>

SetChild(k,v) == /\ child' = [child EXCEPT ![k] = v]
                 /\ UNCHANGED <<parent, tracked, pending, expected, phase>>

Close == /\ phase = "open" /\ phase' = "closing"
         /\ expected' = [k \in Keys |-> IF k \in tracked THEN 0 ELSE parent[k]]
         /\ pending' = IF ClearRetained THEN Keys ELSE tracked
         /\ UNCHANGED <<child, parent, tracked>>

Clear(k) == /\ phase = "closing" /\ k \in pending
            /\ parent' = [parent EXCEPT ![k] = 0]
            /\ pending' = pending \ {k}
            /\ UNCHANGED <<child, tracked, expected, phase>>

Next == Close \/ (\E k \in Keys : Retain(k) \/ Clear(k) \/
                           (\E v \in 0..1 : Import(k,v) \/ SetChild(k,v)))
Spec == Init /\ [][Next]_vars
CleanupResult == (phase = "closing" /\ pending = {}) => parent = expected
ChildStepIsolation == [][(child' # child) => parent' = parent]_vars
=========================================================================
