---- MODULE LeastRequestCount ----
EXTENDS Naturals

CONSTANT WrapActiveAndPending
VARIABLES active, pending, countPending, result, divisor
Vars == <<active, pending, countPending, result, divisor>>
Limit == 15
Counts == 0..Limit

Min(a, b) == IF a < b THEN a ELSE b

Effective(activeCount, pendingCount, enabled) ==
    IF ~enabled THEN activeCount
    ELSE IF WrapActiveAndPending THEN (activeCount + pendingCount) % (Limit + 1)
    ELSE IF activeCount > Limit - pendingCount THEN Limit
    ELSE activeCount + pendingCount

Denominator(count) == IF count = Limit THEN count ELSE count + 1

Init ==
    /\ active \in Counts
    /\ pending \in Counts
    /\ countPending \in BOOLEAN
    /\ result = Effective(active, pending, countPending)
    /\ divisor = Denominator(result)

Spec == Init /\ [][UNCHANGED Vars]_Vars

MatchesBoundedSum ==
    result = Min(Limit, active + (IF countPending THEN pending ELSE 0))
CountNeverDrops == result >= active
DenominatorPositive == divisor \in 1..Limit
ExtraPendingDoesNotRaiseWeight ==
    \A extra \in pending..Limit :
        divisor <= Denominator(Effective(active, extra, countPending))
====
