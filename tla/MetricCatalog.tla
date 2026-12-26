---------------------------- MODULE MetricCatalog ----------------------------
EXTENDS Naturals
CONSTANT LeaveStaleSinkEntry
VARIABLES catalog, sinked, configured, policy
vars == <<catalog, sinked, configured, policy>>

Names == {"a","b","c"}
Kinds == {"counter","gauge","text"}
Missing == "missing"
Entries(m) == {<<k,m[k]>> : k \in {n \in Names : m[n] # Missing}}

Init == /\ catalog = [k \in Names |-> Missing] /\ sinked = {}
        /\ configured = FALSE /\ policy = {}

Make(k,kind) ==
  /\ catalog[k] \in {Missing,kind}
  /\ catalog' = [catalog EXCEPT ![k] = kind]
  /\ sinked' = IF catalog[k] = Missing /\ configured /\ <<k,kind>> \in policy
               THEN sinked \cup {<<k,kind>>} ELSE sinked
  /\ UNCHANGED <<configured,policy>>

Install(p) ==
  /\ ~configured /\ configured' = TRUE /\ policy' = p
  /\ sinked' = Entries(catalog) \cap p
  /\ UNCHANGED catalog

Remove(k) ==
  /\ catalog' = [catalog EXCEPT ![k] = Missing]
  /\ sinked' = IF LeaveStaleSinkEntry THEN sinked ELSE sinked \ {<<k,catalog[k]>>}
  /\ UNCHANGED <<configured,policy>>

Next == (\E p \in SUBSET (Names \X Kinds) : Install(p))
        \/ (\E k \in Names : Remove(k) \/ (\E kind \in Kinds : Make(k,kind)))
Spec == Init /\ [][Next]_vars
SinkMembership == sinked = (IF configured THEN Entries(catalog) \cap policy ELSE {})
=============================================================================
