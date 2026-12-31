---- MODULE ResourceAdmissionBound ----
EXTENDS Naturals, FiniteSets

CONSTANT AdmitAtCapacity
VARIABLES cap, total, reservations, live
Vars == <<cap, total, reservations, live>>
Workers == 1..3

Init ==
    /\ cap \in 0..3
    /\ total = 0
    /\ reservations = {}
    /\ live = [w \in Workers |-> 0]

Check(worker) ==
    /\ worker \notin reservations
    /\ (total < cap \/ (AdmitAtCapacity /\ total = cap))
    /\ reservations' = reservations \cup {worker}
    /\ UNCHANGED <<cap, total, live>>

Increment(worker) ==
    /\ worker \in reservations
    /\ reservations' = reservations \ {worker}
    /\ live' = [live EXCEPT ![worker] = @ + 1]
    /\ total' = total + 1
    /\ UNCHANGED cap

Release(worker) ==
    /\ live[worker] > 0
    /\ live' = [live EXCEPT ![worker] = @ - 1]
    /\ total' = total - 1
    /\ UNCHANGED <<cap, reservations>>

Next == \E worker \in Workers : Check(worker) \/ Increment(worker) \/ Release(worker)
Spec == Init /\ [][Next]_Vars

Conserved == total = live[1] + live[2] + live[3]
ExposureBound == total + Cardinality(reservations) <= cap + Cardinality(Workers) - 1
ZeroCapBlocks == cap = 0 => (total = 0 /\ reservations = {})
====
