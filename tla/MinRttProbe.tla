---- MODULE MinRttProbe ----
EXTENDS Integers

CONSTANT CountStaleProbeSamples
VARIABLES now, pending, epoch, limit, saved, samples, expectedLimit, freshCount

Ids == {"a", "b", "c"}
NormalLimits == 1..3
ProbeCap == 2
Target == 2
Vars == <<now, pending, epoch, limit, saved, samples, expectedLimit, freshCount>>

Min(a, b) == IF a < b THEN a ELSE b
Probing == saved # 0

Init ==
    /\ now = 0
    /\ pending = [id \in Ids |-> -1]
    /\ epoch = 0
    /\ limit = 3
    /\ saved = 0
    /\ samples = 0
    /\ expectedLimit = 3
    /\ freshCount = Target

Tick == /\ now < 3
        /\ now' = now + 1
        /\ UNCHANGED <<pending, epoch, limit, saved, samples, expectedLimit, freshCount>>

OrdinaryUpdate(n) ==
    /\ ~Probing
    /\ limit' = n
    /\ expectedLimit' = n
    /\ UNCHANGED <<now, pending, epoch, saved, samples, freshCount>>

Enter ==
    /\ ~Probing
    /\ saved' = limit
    /\ limit' = Min(limit, ProbeCap)
    /\ epoch' = now
    /\ samples' = 0
    /\ freshCount' = 0
    /\ UNCHANGED <<now, pending, expectedLimit>>

Start(id) ==
    /\ pending[id] = -1
    /\ pending' = [pending EXCEPT ![id] = now]
    /\ UNCHANGED <<now, epoch, limit, saved, samples, expectedLimit, freshCount>>

Finish(id, canceled) ==
    /\ pending[id] # -1
    /\ pending' = [pending EXCEPT ![id] = -1]
    /\ UNCHANGED <<now, epoch, expectedLimit>>
    /\ LET fresh == pending[id] >= epoch
           countIt == Probing /\ ~canceled /\ (fresh \/ CountStaleProbeSamples)
       IN /\ freshCount' = freshCount +
                   (IF freshCount < Target /\ fresh /\ ~canceled THEN 1 ELSE 0)
          /\ IF countIt /\ samples + 1 = Target THEN
                 /\ limit' = saved
                 /\ saved' = 0
                 /\ samples' = 0
             ELSE
                 /\ UNCHANGED <<limit, saved>>
                 /\ samples' = samples + (IF countIt THEN 1 ELSE 0)

Next ==
    \/ Tick
    \/ Enter
    \/ \E n \in NormalLimits : OrdinaryUpdate(n)
    \/ \E id \in Ids : Start(id) \/ \E canceled \in BOOLEAN : Finish(id, canceled)

Spec == Init /\ [][Next]_Vars

MatchesProbe ==
    /\ Probing = (freshCount < Target)
    /\ limit = (IF freshCount < Target THEN Min(expectedLimit, ProbeCap) ELSE expectedLimit)
    /\ samples = (IF freshCount < Target THEN freshCount ELSE 0)
====
