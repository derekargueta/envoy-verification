---- MODULE SlowStartWeight ----
EXTENDS Integers

CONSTANT IgnoreMinimumWeight
VARIABLES hasTimestamp, healthy, elapsed, window, minimum, base, quadratic, weight
Vars == <<hasTimestamp, healthy, elapsed, window, minimum, base, quadratic, weight>>
PercentScale == 4
Ages == -1..6

Denominator(w) == PercentScale * w * w
Max(a, b) == IF a > b THEN a ELSE b
Shaped(age, w, squared) ==
    LET time == Max(1, age)
    IN IF squared THEN time * time ELSE time * w

Weight(known, isHealthy, age, w, minimumWeight, configured, squared) ==
    IF known /\ isHealthy /\ age < w THEN
        LET shaped == PercentScale * Shaped(age, w, squared)
            floor == minimumWeight * w * w
        IN configured * (IF IgnoreMinimumWeight THEN shaped ELSE Max(floor, shaped))
    ELSE configured * Denominator(w)

Init ==
    /\ hasTimestamp \in BOOLEAN
    /\ healthy \in BOOLEAN
    /\ elapsed \in Ages
    /\ window \in 1..4
    /\ minimum \in 0..PercentScale
    /\ base \in 1..3
    /\ quadratic \in BOOLEAN
    /\ weight = Weight(hasTimestamp, healthy, elapsed, window, minimum, base, quadratic)

Spec == Init /\ [][UNCHANGED Vars]_Vars
MinimumPreserved == weight >= base * minimum * window * window
NeverAboveFull == weight <= base * Denominator(window)
BypassExact ==
    (~hasTimestamp \/ ~healthy \/ elapsed >= window) => weight = base * Denominator(window)
MonotoneWithAge ==
    \A later \in elapsed..6 :
        weight <= Weight(hasTimestamp, healthy, later, window, minimum, base, quadratic)
====
