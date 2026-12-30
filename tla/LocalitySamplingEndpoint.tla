---- MODULE LocalitySamplingEndpoint ----
EXTENDS Integers

CONSTANT RoundToLastIndex
VARIABLES weights, live, target, preferred, selected
Vars == <<weights, live, target, preferred, selected>>
Sites == 1..4
None == 0
WeightVectors == [Sites -> 0..3]

Prefixes(w) == <<w[1], w[1] + w[2], w[1] + w[2] + w[3], w[1] + w[2] + w[3] + w[4]>>
Total(w) == Prefixes(w)[4]
First(S) == CHOOSE i \in S : \A j \in S : i <= j
Min(a, b) == IF a < b THEN a ELSE b
AtOffset(start, offset) == 1 + ((start - 1 + offset) % 4)

Preferred(w, t) ==
    LET p == Prefixes(w)
    IN IF p[4] = 0 THEN 1
       ELSE IF t < p[4] THEN First({i \in Sites : t < p[i]})
       ELSE IF RoundToLastIndex THEN 4
       ELSE First({i \in Sites : p[i] = p[4]})

Fallback(start, online) ==
    IF online = {} THEN None
    ELSE AtOffset(start, First({offset \in 0..3 : AtOffset(start, offset) \in online}))

Init ==
    /\ weights \in WeightVectors
    /\ live \in SUBSET Sites
    /\ target \in 0..Total(weights)
    /\ preferred = Preferred(weights, target)
    /\ selected = Fallback(preferred, live)

Spec == Init /\ [][UNCHANGED Vars]_Vars

PositivePreference == Total(weights) > 0 => weights[preferred] > 0
MatchesTicket ==
    IF Total(weights) = 0 THEN preferred = 1
    ELSE LET ticket == Min(target, Total(weights) - 1)
             p == Prefixes(weights)
         IN /\ ticket < p[preferred]
            /\ \A i \in 1..(preferred - 1) : p[i] <= ticket
LiveOrNone == IF live = {} THEN selected = None ELSE selected \in live
NoSkippedLive ==
    live # {} => \A j \in 0..3 :
      AtOffset(preferred, j) = selected =>
        \A i \in 0..(j - 1) : AtOffset(preferred, i) \notin live
====
