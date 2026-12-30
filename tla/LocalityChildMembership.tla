---- MODULE LocalityChildMembership ----
EXTENDS Naturals

CONSTANT SkipEmptyDeltaUpdate
VARIABLES health, childHosts, childId, refreshedAt, additions, removals, oldHosts, time
Vars == <<health, childHosts, childId, refreshedAt, additions, removals, oldHosts, time>>

Hosts == 1..2
Sources == {"healthy", "degraded", "all"}
Health == {"healthy", "degraded", "unhealthy", "absent"}
Assignments == [Hosts -> Health]
NoChild == 0

Eligible(status, source) ==
    {h \in Hosts :
        IF source = "all" THEN status[h] # "absent" ELSE status[h] = source}

Init ==
    /\ health = [h \in Hosts |-> "absent"]
    /\ childHosts = [s \in Sources |-> {}]
    /\ oldHosts = childHosts
    /\ childId = [s \in Sources |-> NoChild]
    /\ refreshedAt = [s \in Sources |-> 0]
    /\ additions = [s \in Sources |-> {}]
    /\ removals = [s \in Sources |-> {}]
    /\ time = 0

Sync(status) ==
    LET nextHosts == [s \in Sources |-> Eligible(status, s)]
    IN /\ health' = status
       /\ oldHosts' = childHosts
       /\ childHosts' = nextHosts
       /\ childId' = [s \in Sources |->
             IF nextHosts[s] = {} THEN NoChild
             ELSE IF childId[s] = NoChild THEN time + 1 ELSE childId[s]]
       /\ refreshedAt' = [s \in Sources |->
             IF nextHosts[s] = {} THEN 0
             ELSE IF SkipEmptyDeltaUpdate /\ nextHosts[s] = childHosts[s] THEN refreshedAt[s]
             ELSE time + 1]
       /\ additions' = [s \in Sources |-> nextHosts[s] \ childHosts[s]]
       /\ removals' = [s \in Sources |->
             IF nextHosts[s] = {} THEN {} ELSE childHosts[s] \ nextHosts[s]]
       /\ time' = time + 1

Next == time < 4 /\ \E status \in Assignments : Sync(status)
Spec == Init /\ [][Next]_Vars

CorrectHosts == \A s \in Sources : childHosts[s] = Eligible(health, s)
ChildExactlyWhenNonempty ==
    \A s \in Sources : (childId[s] # NoChild) <=> (childHosts[s] # {})
DeltasMatch ==
    \A s \in Sources :
        childHosts[s] # {} => childHosts[s] = (oldHosts[s] \ removals[s]) \cup additions[s]
StableNonemptyChild ==
    \A s \in Sources : oldHosts[s] # {} /\ childHosts[s] # {} => childId[s] < time
AttributesCurrent ==
    \A s \in Sources : childHosts[s] # {} => refreshedAt[s] = time
====
