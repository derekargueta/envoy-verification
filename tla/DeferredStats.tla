--------------------------- MODULE DeferredStats ---------------------------
EXTENDS Naturals, FiniteSets
CONSTANT SkipWarmInitialization
VARIABLES slot, localCount, parentCount, expectedWarm, lastCreated
vars == <<slot, localCount, parentCount, expectedWarm, lastCreated>>
Slots == {1,2,3}
Count == Cardinality({i \in Slots : slot[i] = "ready"})

Init == /\ slot = [i \in Slots |-> "absent"]
        /\ localCount = 0 /\ parentCount \in 0..1
        /\ expectedWarm = FALSE /\ lastCreated = 0

Create(i) ==
  /\ slot[i] = "absent"
  /\ expectedWarm' = (localCount + parentCount > 0)
  /\ LET warm == expectedWarm' /\ ~SkipWarmInitialization
     IN /\ slot' = [slot EXCEPT ![i] = IF warm THEN "ready" ELSE "lazy"]
        /\ localCount' = IF warm THEN localCount + 1 ELSE localCount
  /\ lastCreated' = i /\ UNCHANGED parentCount

Access(i) ==
  /\ slot[i] \in {"lazy", "ready"}
  /\ localCount' = IF slot[i] = "lazy" THEN localCount + 1 ELSE localCount
  /\ slot' = [slot EXCEPT ![i] = "ready"]
  /\ UNCHANGED <<parentCount, expectedWarm, lastCreated>>

Destroy(i) ==
  /\ slot[i] # "absent"
  /\ localCount' = IF slot[i] = "ready" THEN localCount - 1 ELSE localCount
  /\ slot' = [slot EXCEPT ![i] = "absent"]
  /\ lastCreated' = IF lastCreated = i THEN 0 ELSE lastCreated
  /\ UNCHANGED <<parentCount, expectedWarm>>

ClearParent == /\ parentCount' = 0
               /\ UNCHANGED <<slot, localCount, expectedWarm, lastCreated>>

Next == ClearParent \/ (\E i \in Slots : Create(i) \/ Access(i) \/ Destroy(i))
Spec == Init /\ [][Next]_vars
GaugeMatchesLive == localCount = Count
WarmCreationPreservesStats ==
  IF lastCreated = 0 THEN TRUE ELSE expectedWarm => slot[lastCreated] = "ready"
===========================================================================
