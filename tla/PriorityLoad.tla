---- MODULE PriorityLoad ----
EXTENDS Naturals, FiniteSets

CONSTANT DropRemainder
VARIABLES available, assigned, remainder

(* Slots 1 and 2 are healthy priorities. Slots 3 and 4 are degraded priorities. *)
Slots == 1..4
Budget == 8
Vars == <<available, assigned, remainder>>

Min(a, b) == IF a <= b THEN a ELSE b

RECURSIVE Prefix(_, _)
Prefix(a, i) == IF i = 0 THEN 0 ELSE a[i] + Prefix(a, i - 1)

RECURSIVE Distribute(_, _, _)
Distribute(n, caps, i) ==
    IF i > 4 THEN <<n, [j \in Slots |-> 0]>>
    ELSE LET share == Min(n, caps[i])
             later == Distribute(n - share, caps, i + 1)
         IN <<later[1], [later[2] EXCEPT ![i] = share]>>

Init ==
    /\ available = [i \in Slots |-> 0]
    /\ assigned = available
    /\ remainder = 0

Update(slot, health) ==
    /\ available' = [available EXCEPT ![slot] = health]
    /\ LET total == Prefix(available', 4)
       IN IF total = 0 THEN
              /\ assigned' = [i \in Slots |-> 0]
              /\ remainder' = 0
          ELSE
              LET caps == [i \in Slots |-> (Budget * available'[i]) \div Min(total, Budget)]
                  result == Distribute(Budget, caps, 1)
                  first == CHOOSE i \in Slots :
                      available'[i] > 0 /\ \A j \in 1..(i - 1) : available'[j] = 0
              IN /\ remainder' = result[1]
                 /\ assigned' = IF DropRemainder THEN result[2]
                                ELSE [result[2] EXCEPT ![first] = @ + result[1]]

Next == \E slot \in Slots, health \in 0..3 : Update(slot, health)
Spec == Init /\ [][Next]_Vars

Conservation == Prefix(assigned, 4) = (IF Prefix(available, 4) = 0 THEN 0 ELSE Budget)
OnlyAvailable == \A i \in Slots : available[i] = 0 => assigned[i] = 0
RemainderBound == remainder < Cardinality(Slots)

PriorityOrder ==
    LET total == Prefix(available, 4)
    IN IF total = 0 THEN TRUE
       ELSE LET caps == [i \in Slots |-> (Budget * available[i]) \div Min(total, Budget)]
            IN \A i \in Slots :
                Prefix(assigned, i) =
                  Min(Budget, Prefix(caps, i)) +
                    (IF Prefix(available, i) = 0 THEN 0 ELSE remainder)
====
