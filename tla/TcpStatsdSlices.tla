---- MODULE TcpStatsdSlices ----
EXTENDS Naturals, Sequences

CONSTANT SkipLargeReservation
VARIABLES capacity, used, pending, committed, offered, finished

DefaultSize == 4
Metrics == 1..4
Actual == <<1, 2, 3, 6>>
Estimate == <<2, 3, 4, 7>>
Vars == <<capacity, used, pending, committed, offered, finished>>

Init ==
    /\ capacity = DefaultSize
    /\ used = 0
    /\ pending = <<>>
    /\ committed = <<>>
    /\ offered = <<>>
    /\ finished = FALSE

AppendMetric(m) ==
    /\ ~finished
    /\ m \notin {offered[i] : i \in DOMAIN offered}
    /\ offered' = Append(offered, m)
    /\ UNCHANGED finished
    /\ IF capacity - used < Estimate[m] THEN
           /\ committed' = committed \o pending
           /\ capacity' = IF SkipLargeReservation \/ Estimate[m] <= DefaultSize
                           THEN DefaultSize ELSE Estimate[m]
           /\ used' = Actual[m]
           /\ pending' = <<m>>
       ELSE
           /\ UNCHANGED <<capacity, committed>>
           /\ used' = used + Actual[m]
           /\ pending' = Append(pending, m)

Finish ==
    /\ ~finished
    /\ finished' = TRUE
    /\ committed' = committed \o pending
    /\ pending' = <<>>
    /\ used' = 0
    /\ UNCHANGED <<offered, capacity>>

Next == Finish \/ \E m \in Metrics : AppendMetric(m)
Spec == Init /\ [][Next]_Vars

RECURSIVE UsedBytes(_)
UsedBytes(lines) == IF Len(lines) = 0 THEN 0 ELSE Actual[Head(lines)] + UsedBytes(Tail(lines))
SliceBounds == used = UsedBytes(pending) /\ used <= capacity
InOrder == committed \o pending = offered
====
