---- MODULE OrcaOobSessions ----
EXTENDS Naturals, FiniteSets

CONSTANT CountDuplicateAdd
VARIABLES live, phases, gauge

Managers == {1, 2}
Hosts == {1, 2}
Empty == [h \in Hosts |-> "absent"]
Vars == <<live, phases, gauge>>

Init ==
    /\ live = Managers
    /\ phases = [m \in Managers |-> Empty]
    /\ gauge = 0

Population(m) == Cardinality({h \in Hosts : phases[m][h] # "absent"})

Add(m, h) ==
    /\ m \in live
    /\ UNCHANGED live
    /\ IF phases[m][h] = "absent" THEN
           /\ phases' = [phases EXCEPT ![m][h] = "scheduled"]
           /\ gauge' = gauge + 1
       ELSE
           /\ UNCHANGED phases
           /\ gauge' = gauge + (IF CountDuplicateAdd THEN 1 ELSE 0)

Remove(m, h) ==
    /\ m \in live
    /\ UNCHANGED live
    /\ IF phases[m][h] = "absent" THEN UNCHANGED <<phases, gauge>>
       ELSE /\ phases' = [phases EXCEPT ![m][h] = "absent"]
            /\ gauge' = gauge - 1

Connect(m, h) ==
    /\ phases[m][h] \in {"scheduled", "retry"}
    /\ phases' = [phases EXCEPT ![m][h] = "streaming"]
    /\ UNCHANGED <<live, gauge>>

Retry(m, h) ==
    /\ phases[m][h] \in {"scheduled", "streaming"}
    /\ phases' = [phases EXCEPT ![m][h] = "retry"]
    /\ UNCHANGED <<live, gauge>>

Destroy(m) ==
    /\ m \in live
    /\ live' = live \ {m}
    /\ phases' = [phases EXCEPT ![m] = Empty]
    /\ gauge' = gauge - Population(m)

Next ==
    \/ \E m \in Managers, h \in Hosts : Add(m, h) \/ Remove(m, h) \/ Connect(m, h) \/ Retry(m, h)
    \/ \E m \in Managers : Destroy(m)

Spec == Init /\ [][Next]_Vars

GaugeMatches == gauge = Population(1) + Population(2)
DestroyedEmpty == \A m \in Managers \ live : Population(m) = 0
====
