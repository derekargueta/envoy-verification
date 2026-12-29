---- MODULE PriorityPanic ----
EXTENDS Naturals

CONSTANT KeepOldFallback
VARIABLES hosts, availableSlot, panicEnabled, healthy, degraded, panic

Priorities == 1..2
Budget == 8
Zero == <<0, 0>>
Fallback == <<Budget, 0>>
AllHosts == [Priorities -> 0..3]
Vars == <<hosts, availableSlot, panicEnabled, healthy, degraded, panic>>
Sum(v) == v[1] + v[2]
Only(p) == [i \in Priorities |-> IF i = p THEN Budget ELSE 0]

Init ==
    /\ hosts = Zero
    /\ availableSlot = 0
    /\ panicEnabled = TRUE
    /\ healthy = Fallback
    /\ degraded = Zero
    /\ panic = Priorities

PanicShares(h) ==
    LET total == Sum(h)
        floor == [i \in Priorities |-> (Budget * h[i]) \div total]
        first == IF h[1] > 0 THEN 1 ELSE 2
    IN [floor EXCEPT ![first] = @ + Budget - Sum(floor)]

Recalculate(h, slot, enabled) ==
    /\ hosts' = h
    /\ availableSlot' = slot
    /\ panicEnabled' = enabled
    /\ IF slot # 0 THEN
           /\ healthy' = Only(slot)
           /\ degraded' = Only(slot - 2)
           /\ panic' = {}
       ELSE IF enabled /\ Sum(h) > 0 THEN
           /\ healthy' = PanicShares(h)
           /\ degraded' = Zero
           /\ panic' = Priorities
       ELSE
           /\ healthy' = IF KeepOldFallback THEN [healthy EXCEPT ![1] = Budget] ELSE Fallback
           /\ degraded' = IF KeepOldFallback THEN degraded ELSE Zero
           /\ panic' = IF enabled THEN Priorities ELSE IF KeepOldFallback THEN panic ELSE {}

Next ==
    \E h \in AllHosts, slot \in 0..4, enabled \in BOOLEAN :
        (slot = 0 \/ h[((slot - 1) % 2) + 1] > 0) /\ Recalculate(h, slot, enabled)

Spec == Init /\ [][Next]_Vars
OneBudget == Sum(healthy) + Sum(degraded) = Budget
FallbackComplete ==
    (availableSlot = 0 /\ (~panicEnabled \/ Sum(hosts) = 0)) =>
        (healthy = Fallback /\ degraded = Zero)
DisabledClearsPanic == ~panicEnabled => panic = {}
EmptyPriorityIgnored ==
    (availableSlot = 0 /\ panicEnabled /\ Sum(hosts) > 0) =>
        (\A i \in Priorities : hosts[i] = 0 => healthy[i] = 0)
====
