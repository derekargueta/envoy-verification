---- MODULE OrcaWeightFallback ----
EXTENDS Naturals, FiniteSets, Sequences

CONSTANT UpperMiddleOnly
VARIABLES hosts, now, assigned

Vars == <<hosts, now, assigned>>
Sites == 1..4
Weights == 1..3
Fixtures ==
    { [first |-> 4, last |-> 4, weight |-> 3],
      [first |-> 0, last |-> 0, weight |-> 3],
      [first |-> 1, last |-> 1, weight |-> 3] }
    \cup {[first |-> 2, last |-> 3, weight |-> w] : w \in Weights}
    \cup {[first |-> 1, last |-> 3, weight |-> w] : w \in Weights}

Valid(r, clock) == r.first + 2 <= clock /\ clock <= r.last + 3
Observations(h, clock) ==
    LET reports == SelectSeq(h, LAMBDA r : Valid(r, clock))
    IN [i \in DOMAIN reports |-> reports[i].weight]

Frequency(a, n) == Cardinality({i \in DOMAIN a : a[i] = n})
AtMost(a, n) == Cardinality({i \in DOMAIN a : a[i] <= n})
Rank(a, k) ==
    CHOOSE w \in Weights : AtMost(a, w - 1) < k /\ k <= AtMost(a, w)

Partition(a, center) ==
    CHOOSE p \in [DOMAIN a -> Weights] :
        /\ \A w \in Weights : Frequency(a, w) = Frequency(p, w)
        /\ \A i \in DOMAIN p : i < center => p[i] <= p[center]
        /\ \A i \in DOMAIN p : i > center => p[center] <= p[i]

ApplyMedian(a) ==
    IF Len(a) = 0 THEN 1
    ELSE LET middle == (Len(a) \div 2) + 1
             p == Partition(a, middle)
         IN IF Len(a) % 2 = 1 \/ UpperMiddleOnly THEN p[middle]
            ELSE LET maxLower == CHOOSE w \in {p[i] : i \in 1..(middle - 1)} :
                     \A j \in 1..(middle - 1) : p[j] <= w
                 IN (maxLower + p[middle]) \div 2

Init ==
    /\ hosts \in [Sites -> Fixtures]
    /\ now \in 3..4
    /\ assigned = [i \in Sites |->
        IF Valid(hosts[i], now) THEN hosts[i].weight ELSE ApplyMedian(Observations(hosts, now))]

Next == UNCHANGED Vars
Spec == Init /\ [][Next]_Vars

Reference(a) ==
    IF Len(a) = 0 THEN 1
    ELSE IF Len(a) % 2 = 1 THEN Rank(a, (Len(a) \div 2) + 1)
         ELSE (Rank(a, Len(a) \div 2) + Rank(a, (Len(a) \div 2) + 1)) \div 2

MatchesMedian ==
    \A i \in Sites :
        LET r == hosts[i]
            current == r.first <= now - 2 /\ r.last >= now - 3
        IN assigned[i] = (IF current THEN r.weight ELSE Reference(Observations(hosts, now)))
====
