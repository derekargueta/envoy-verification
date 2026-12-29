---- MODULE BufferWatermark ----
EXTENDS Naturals

CONSTANT InclusiveHigh
VARIABLES size, high, overflow, latched, overflowFired, expected, overflowCount

Vars == <<size, high, overflow, latched, overflowFired, expected, overflowCount>>
Sizes == 0..8
Highs == 0..5

Init ==
    /\ size = 0
    /\ high = 0
    /\ overflow = 0
    /\ latched = FALSE
    /\ overflowFired = FALSE
    /\ expected = FALSE
    /\ overflowCount = 0

HighCheck(h, n) == h /= 0 /\ IF InclusiveHigh THEN n >= h ELSE n > h
LowCheck(h, n) == h = 0 \/ n <= h \div 2

Review(n, h, o, checkHigh, checkLow) ==
    LET raise == checkHigh /\ HighCheck(h, n)
        fireOverflow == raise /\ o /= 0 /\ n > o /\ ~overflowFired
    IN
    /\ size' = n
    /\ high' = h
    /\ overflow' = o
    /\ latched' = (latched \/ raise) /\ ~(checkLow /\ LowCheck(h, n))
    /\ overflowFired' = (overflowFired \/ fireOverflow)
    /\ overflowCount' = overflowCount + (IF fireOverflow THEN 1 ELSE 0)
    /\ expected' = CASE h = 0 \/ n <= h \div 2 -> FALSE
                       [] n > h -> TRUE
                       [] OTHER -> expected

Next ==
    \/ \E n \in Sizes : n >= size /\ Review(n, high, overflow, TRUE, FALSE)
    \/ \E n \in Sizes : n <= size /\ Review(n, high, overflow, FALSE, TRUE)
    \/ \E h \in Highs, multiplier \in 0..2 :
           Review(size, h, multiplier * h, TRUE, TRUE)

Spec == Init /\ [][Next]_Vars
Hysteresis == latched = expected
OverflowOnce == overflowCount \in 0..1
====
