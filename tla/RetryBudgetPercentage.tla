---- MODULE RetryBudgetPercentage ----
EXTENDS Naturals

CONSTANT DivideBeforeProduct
VARIABLES percent, requests, floor, limit
Vars == <<percent, requests, floor, limit>>

PercentScale == 100
FixedPrecision == 256
Cap == 128
Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

ProductFirst(p, n) == (p * n) \div PercentScale
DivideFirst(p, n) == (((p * FixedPrecision) \div PercentScale) * n) \div FixedPrecision
Budget(p, n, minimum) ==
    LET calculated == IF DivideBeforeProduct THEN DivideFirst(p, n) ELSE ProductFirst(p, n)
    IN Min(Cap, Max(minimum, calculated))

Init ==
    /\ percent \in {0, 1, 10, 25, 29, 57, 58, 100}
    /\ requests \in (0..102) \cup {150, 199, 200}
    /\ floor \in {0, 3, 6}
    /\ limit = Budget(percent, requests, floor)

Spec == Init /\ [][UNCHANGED Vars]_Vars

BetweenBounds == floor <= limit /\ limit <= Cap
WholeBlocksRetainPercent ==
    requests % PercentScale = 0 =>
      limit = Min(Cap, Max(floor, percent * (requests \div PercentScale)))
TruncatesAfterScaling == limit = Min(Cap, Max(floor, ProductFirst(percent, requests)))
====
