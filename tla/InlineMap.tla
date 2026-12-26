----------------------------- MODULE InlineMap -----------------------------
EXTENDS Integers, FiniteSets
CONSTANT ConfuseDefaultWithMissing
VARIABLES registered, fixed, dynamic, count, oracle
vars == <<registered, fixed, dynamic, count, oracle>>
Keys == {"a","b","c"}
Missing == -1
Empty == [k \in Keys |-> Missing]

Init == /\ registered \in SUBSET Keys /\ fixed = Empty /\ dynamic = Empty
        /\ count = 0 /\ oracle = Empty

Route(k, v) ==
  /\ fixed' = IF k \in registered THEN [fixed EXCEPT ![k] = v] ELSE fixed
  /\ dynamic' = IF k \notin registered THEN [dynamic EXCEPT ![k] = v] ELSE dynamic
  /\ UNCHANGED registered

Read(k) == IF dynamic[k] # Missing THEN dynamic[k] ELSE fixed[k]
Present(k) == Read(k) # Missing

Insert(k, v) ==
  /\ IF Present(k) THEN UNCHANGED <<registered, fixed, dynamic, count>>
     ELSE /\ Route(k, v)
          /\ count' = IF k \in registered /\ ~(ConfuseDefaultWithMissing /\ v = 0)
                        THEN count + 1 ELSE count
  /\ oracle' = IF oracle[k] = Missing THEN [oracle EXCEPT ![k] = v] ELSE oracle

Erase(k) == /\ Route(k, Missing)
            /\ count' = IF k \in registered /\ Present(k) THEN count - 1 ELSE count
            /\ oracle' = [oracle EXCEPT ![k] = Missing]

Clear == /\ fixed' = Empty /\ dynamic' = Empty /\ count' = 0 /\ oracle' = Empty
         /\ UNCHANGED registered

Next == Clear \/ (\E k \in Keys : Erase(k) \/ (\E v \in 0..1 : Insert(k,v)))
Spec == Init /\ [][Next]_vars
LookupAgrees == \A k \in Keys : Read(k) = oracle[k]
SizeAgrees == count + Cardinality({k \in Keys : dynamic[k] # Missing}) =
                       Cardinality({k \in Keys : oracle[k] # Missing})
StoragePartition ==
  /\ \A k \in registered : dynamic[k] = Missing
  /\ \A k \in Keys \ registered : fixed[k] = Missing
=============================================================================
