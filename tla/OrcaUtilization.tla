---- MODULE OrcaUtilization ----
EXTENDS Naturals, FiniteSets, Sequences

CONSTANT IgnoreNamedPreference
VARIABLES choice, selected, weight

Values == 0..2
Cap == 5
Vars == <<choice, selected, weight>>
Min(a, b) == IF a <= b THEN a ELSE b
Max(a, b) == IF a >= b THEN a ELSE b

Named(c) ==
    Max(IF 1 \in c.requested THEN c.metrics[1] ELSE 0,
        IF 2 \in c.requested THEN c.metrics[2] ELSE 0)

Select(c) ==
    LET named == Named(c)
        app == c.application
    IN IF c.namedFirst /\ ~IgnoreNamedPreference THEN
           IF named > 0 THEN named ELSE IF app > 0 THEN app ELSE c.cpu
       ELSE IF app > 0 THEN app ELSE IF named > 0 THEN named ELSE c.cpu

Weight(c, util) ==
    LET den == c.qps * util + c.penalty * c.errors
    IN IF c.qps = 0 \/ den = 0 THEN "invalid" ELSE Min(Cap, (c.qps * c.qps) \div den)

Init ==
    /\ choice \in [metrics: [1..2 -> Values], requested: SUBSET (1..2), application: Values,
                   cpu: Values, namedFirst: BOOLEAN, qps: 0..3, errors: Values, penalty: Values]
    /\ selected = Select(choice)
    /\ weight = Weight(choice, selected)

Next == UNCHANGED Vars
Spec == Init /\ [][Next]_Vars

ExpectedSelection(c) ==
    LET samples == {c.metrics[i] : i \in c.requested} \cup {0}
        named == CHOOSE n \in samples : \A other \in samples : other <= n
        candidates == IF c.namedFirst THEN <<named, c.application, c.cpu>>
                      ELSE <<c.application, named, c.cpu>>
        positive == SelectSeq(candidates, LAMBDA n : n > 0)
    IN IF Len(positive) > 0 THEN Head(positive) ELSE 0

FollowsPreference == selected = ExpectedSelection(choice)

MatchesWeight ==
    LET den == choice.qps * ExpectedSelection(choice) + choice.errors * choice.penalty
        square == choice.qps * choice.qps
    IN IF choice.qps = 0 \/ den = 0 THEN weight = "invalid"
       ELSE /\ weight \in 0..Cap
            /\ weight * den <= square
            /\ (weight = Cap \/ (weight + 1) * den > square)
====
