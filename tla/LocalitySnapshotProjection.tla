---- MODULE LocalitySnapshotProjection ----
EXTENDS Naturals, Sequences

CONSTANT KeepIndexCacheOnMembershipChange
VARIABLES live, payload, version, built, cache, seen, expected
Vars == <<live, payload, version, built, cache, seen, expected>>
Ids == 1..3
Sources == 0..2
Orders ==
    {<<>>} \cup {<<i>> : i \in Ids}
    \cup ({<<i, j>> : i \in Ids, j \in Ids} \ {<<i, i>> : i \in Ids})
Payloads ==
    {[source \in Sources |-> [id \in Ids |->
        IF id = 1 + ((offset + source) % 3) THEN source + 1 ELSE 0]] : offset \in 0..2}
Empty == [source \in Sources |-> [id \in Ids |-> 0]]
MaxVersion == 2

Projected(order, weights, i) ==
    CASE i = 1 -> weights[order[1]]
      [] i = 2 -> weights[order[1]] + weights[order[2]]

Prefixes(order, data, source) ==
    [i \in 1..Len(order) |-> Projected(order, data[source], i)]

Init ==
    /\ live \in Orders
    /\ payload = Empty
    /\ version = 0
    /\ built = 0
    /\ cache = [source \in Sources |-> <<>>]
    /\ seen = <<>>
    /\ expected = <<>>

Publish(data) ==
    /\ version < MaxVersion
    /\ payload' = data
    /\ version' = version + 1
    /\ UNCHANGED <<live, built, cache, seen, expected>>

Membership(order) ==
    /\ live' = order
    /\ IF KeepIndexCacheOnMembershipChange /\ Len(order) = Len(live)
       THEN UNCHANGED built ELSE built' = 0
    /\ UNCHANGED <<payload, version, cache, seen, expected>>

Pick(source) ==
    /\ Len(live) > 0
    /\ built' = version
    /\ cache' = IF version = built THEN cache
                 ELSE [s \in Sources |-> Prefixes(live, payload, s)]
    /\ IF version = 0 THEN seen' = Prefixes(live, Empty, source)
       ELSE seen' = cache'[source]
    /\ expected' = Prefixes(live, payload, source)
    /\ UNCHANGED <<live, version, payload>>

Next ==
    \/ \E data \in Payloads : Publish(data)
    \/ \E order \in Orders : Membership(order)
    \/ \E source \in Sources : Pick(source)
Spec == Init /\ [][Next]_Vars
MatchesLiveOrder == seen = expected
====
