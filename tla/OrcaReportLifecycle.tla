---- MODULE OrcaReportLifecycle ----
EXTENDS Integers

CONSTANT KeepExpiredEpoch
VARIABLES now, blackout, expiration, first, last, weight, observed, epoch, expected
Vars == <<now, blackout, expiration, first, last, weight, observed, epoch, expected>>
Missing == -1
Weights == {1, 2, 3}
TimeLimit == 7

Init ==
    /\ now = 0
    /\ blackout \in 0..3
    /\ expiration \in 0..3
    /\ first = Missing
    /\ last = Missing
    /\ weight = 1
    /\ observed = Missing
    /\ epoch = Missing
    /\ expected = Missing

Tick ==
    /\ now < TimeLimit
    /\ now' = now + 1
    /\ UNCHANGED <<blackout, expiration, first, last, weight, observed, epoch, expected>>

Report(w) ==
    /\ first' = IF first = Missing THEN now ELSE first
    /\ last' = now
    /\ weight' = w
    /\ epoch' = IF epoch = Missing THEN now ELSE epoch
    /\ UNCHANGED <<now, blackout, expiration, observed, expected>>

Refresh ==
    /\ IF first = Missing \/ now - blackout < first THEN
           /\ first' = first
           /\ observed' = Missing
       ELSE IF last < now - expiration THEN
           /\ first' = IF KeepExpiredEpoch THEN first ELSE Missing
           /\ observed' = Missing
       ELSE
           /\ first' = first
           /\ observed' = weight
    /\ LET eligible == epoch # Missing /\ now >= epoch + blackout
           expired == now > last + expiration
       IN /\ epoch' = IF eligible /\ expired THEN Missing ELSE epoch
          /\ expected' = IF eligible /\ ~expired THEN weight ELSE Missing
    /\ UNCHANGED <<now, blackout, expiration, last, weight>>

Next == Tick \/ (\E w \in Weights : Report(w)) \/ Refresh
Spec == Init /\ [][Next]_Vars

MatchesRefresh == observed = expected
MatchesEpoch == first = epoch
TimestampsOrdered == first = Missing \/ (0 <= first /\ first <= last /\ last <= now)
====
