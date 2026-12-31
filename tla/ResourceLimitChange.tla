---- MODULE ResourceLimitChange ----
EXTENDS Integers, FiniteSets

CONSTANT PermitZeroLimit
VARIABLES limit, total, checks, closingExposure
Vars == <<limit, total, checks, closingExposure>>
Workers == 1..2
Missing == -1
Empty == [sampledCount |-> Missing, sampledLimit |-> Missing, permit |-> FALSE]

Inherited(requests) ==
    Cardinality({w \in Workers : requests[w].permit \/ requests[w].sampledLimit > 0})

Init ==
    /\ limit = 2
    /\ total = 0
    /\ checks = [w \in Workers |-> Empty]
    /\ closingExposure = 0

SetLimit(newLimit) ==
    /\ newLimit # limit
    /\ limit' = newLimit
    /\ closingExposure' = IF newLimit = 0 THEN total + Inherited(checks) ELSE 0
    /\ UNCHANGED <<total, checks>>

ReadCount(w) ==
    /\ ~checks[w].permit
    /\ checks[w].sampledCount = Missing
    /\ checks' = [checks EXCEPT ![w].sampledCount = total]
    /\ UNCHANGED <<limit, total, closingExposure>>

ReadLimit(w) ==
    /\ ~checks[w].permit
    /\ checks[w].sampledLimit = Missing
    /\ checks' = [checks EXCEPT ![w].sampledLimit = limit]
    /\ UNCHANGED <<limit, total, closingExposure>>

Decide(w) ==
    /\ ~checks[w].permit
    /\ checks[w].sampledCount # Missing
    /\ checks[w].sampledLimit # Missing
    /\ LET allowed == checks[w].sampledCount < checks[w].sampledLimit \/
                         (PermitZeroLimit /\ checks[w].sampledLimit = 0)
       IN checks' = [checks EXCEPT ![w] = [Empty EXCEPT !.permit = allowed]]
    /\ UNCHANGED <<limit, total, closingExposure>>

Increment(w) ==
    /\ checks[w].permit
    /\ total' = total + 1
    /\ checks' = [checks EXCEPT ![w] = Empty]
    /\ UNCHANGED <<limit, closingExposure>>

Release ==
    /\ total > 0
    /\ total' = total - 1
    /\ UNCHANGED <<limit, checks, closingExposure>>

Next ==
    \/ \E n \in 0..2 : SetLimit(n)
    \/ \E w \in Workers : ReadCount(w) \/ ReadLimit(w) \/ Decide(w) \/ Increment(w)
    \/ Release
Spec == Init /\ [][Next]_Vars

ClosedExposureBound == limit = 0 => total + Inherited(checks) <= closingExposure
CountBound == total <= 3
====
