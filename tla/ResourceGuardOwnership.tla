---- MODULE ResourceGuardOwnership ----
EXTENDS Naturals, FiniteSets

CONSTANT AllowGuardCopy
VARIABLES owners, counts
Vars == <<owners, counts>>
Slots == 1..2
Resources == 1..2
Empty == 0

Init ==
    /\ owners = [slot \in Slots |-> Empty]
    /\ counts = [resource \in Resources |-> 0]

Acquire(slot, resource) ==
    /\ owners[slot] = Empty
    /\ owners' = [owners EXCEPT ![slot] = resource]
    /\ counts' = [counts EXCEPT ![resource] = @ + 1]

Release(slot) ==
    /\ owners[slot] # Empty
    /\ counts' = [counts EXCEPT ![owners[slot]] = @ - 1]
    /\ owners' = [owners EXCEPT ![slot] = Empty]

Move(from, to) ==
    /\ from # to
    /\ owners' = [owners EXCEPT ![to] = owners[from], ![from] = Empty]
    /\ IF owners[to] = Empty THEN UNCHANGED counts
       ELSE counts' = [counts EXCEPT ![owners[to]] = @ - 1]

Copy(from, to) ==
    /\ AllowGuardCopy
    /\ from # to
    /\ owners[from] # Empty
    /\ owners[to] = Empty
    /\ owners' = [owners EXCEPT ![to] = owners[from]]
    /\ UNCHANGED counts

Next ==
    \/ \E slot \in Slots, resource \in Resources : Acquire(slot, resource)
    \/ \E slot \in Slots : Release(slot)
    \/ \E from, to \in Slots : Move(from, to) \/ Copy(from, to)
Spec == Init /\ [][Next]_Vars

OwnerCounts == \A resource \in Resources :
    counts[resource] = Cardinality({slot \in Slots : owners[slot] = resource})
====
