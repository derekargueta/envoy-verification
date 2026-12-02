-------------------------- MODULE RecentLookups --------------------------
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Limit, EvictNewest
VARIABLES order, counts, age, refCounts, capacity, total
vars == <<order, counts, age, refCounts, capacity, total>>
Keys == {"a","b","c"}
Zero == [k \in Keys |-> 0]

Init == /\ order = <<>> /\ counts = Zero /\ age = Zero
        /\ refCounts = Zero /\ total = 0 /\ capacity = 2

Touch(k) ==
  /\ total < Limit
  /\ total' = total + 1
  /\ UNCHANGED capacity
  /\ IF capacity = 0 THEN UNCHANGED <<order, counts, age, refCounts>>
     ELSE
       LET present == counts[k] # 0
           victim == IF Len(order) = capacity /\ ~present
                        THEN {order[IF EvictNewest THEN 1 ELSE Len(order)]} ELSE {}
           live == {j \in Keys : age[j] # 0}
           expiring == IF Cardinality(live) = capacity /\ k \notin live
                       THEN {j \in live : \A i \in live : age[j] <= age[i]} ELSE {}
       IN /\ order' = <<k>> \o SelectSeq(order, LAMBDA j: j # k /\ j \notin victim)
          /\ counts' = [j \in Keys |-> IF j = k THEN counts[j] + 1
                                       ELSE IF j \in victim THEN 0 ELSE counts[j]]
          /\ age' = [j \in Keys |-> IF j = k THEN total'
                                    ELSE IF j \in expiring THEN 0 ELSE age[j]]
          /\ refCounts' = [j \in Keys |-> IF j = k THEN refCounts[j] + 1
                                          ELSE IF j \in expiring THEN 0 ELSE refCounts[j]]

Resize(n) ==
  /\ capacity' = n
  /\ order' = SubSeq(order, 1, IF Len(order) < n THEN Len(order) ELSE n)
  /\ counts' = [j \in Keys |-> IF j \in {order'[i] : i \in DOMAIN order'}
                               THEN counts[j] ELSE 0]
  /\ age' = [j \in Keys |-> IF Cardinality({i \in Keys : age[i] > age[j]}) < n
                            THEN age[j] ELSE 0]
  /\ refCounts' = [j \in Keys |-> IF age'[j] = 0 THEN 0 ELSE refCounts[j]]
  /\ UNCHANGED total

Clear == /\ order' = <<>> /\ counts' = Zero /\ age' = Zero
         /\ refCounts' = Zero /\ total' = 0 /\ UNCHANGED capacity

Next == Clear \/ (\E k \in Keys : Touch(k)) \/ (\E n \in 0..3 : Resize(n))
Spec == Init /\ [][Next]_vars
AgreesWithRecency ==
  /\ Len(order) <= capacity
  /\ counts = refCounts
  /\ {order[i] : i \in DOMAIN order} = {k \in Keys : age[k] > 0}
  /\ \A i,j \in DOMAIN order : i < j => age[order[i]] > age[order[j]]
=========================================================================
