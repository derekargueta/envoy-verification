------------------------ MODULE EdfWarmStart ------------------------
EXTENDS Naturals
CONSTANTS MaxHosts, MaxPicks, OmitResidual
VARIABLES hosts, picks, remaining, deadline, order, serial, observed
vars == <<hosts, picks, remaining, deadline, order, serial, observed>>
Ids == 0..(hosts - 1)
Rounds(p,n) == IF p = 0 THEN 0 ELSE (p - 1) \div n

Init ==
  /\ hosts \in 1..MaxHosts
  /\ picks \in 0..MaxPicks
  /\ LET rounds == Rounds(picks, hosts)
     IN /\ remaining = IF OmitResidual THEN 0 ELSE picks - rounds * hosts
        /\ deadline = [h \in Ids |-> rounds + 1]
  /\ order = [h \in Ids |-> h]
  /\ serial = hosts
  /\ observed = 0

Earlier(a,b) == deadline[a] < deadline[b] \/
                (deadline[a] = deadline[b] /\ order[a] < order[b])

Winner(h) == \A k \in Ids : ~Earlier(k,h)

Advance ==
  /\ observed < 2 * hosts
  /\ \E h \in Ids :
       /\ Winner(h)
       /\ deadline' = [deadline EXCEPT ![h] = @ + 1]
       /\ order' = [order EXCEPT ![h] = serial]
  /\ serial' = serial + 1
  /\ IF remaining > 0 THEN /\ remaining' = remaining - 1
                            /\ UNCHANGED observed
                      ELSE /\ observed' = observed + 1
                           /\ UNCHANGED remaining
  /\ UNCHANGED <<hosts, picks>>

Next == Advance \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
MatchesCycle == remaining = 0 => Winner((picks + observed) % hosts)
====================================================================
