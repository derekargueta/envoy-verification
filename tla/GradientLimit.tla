---- MODULE GradientLimit ----
EXTENDS Naturals

CONSTANT NoFinalClamp
VARIABLES limit, prior, sample

Vars == <<limit, prior, sample>>
Samples == {1, 3, 4, 6, 12, 24}
Lower == 2
Upper == 16
Buffered == 6

Clamp(lo, hi, n) ==
    IF n < lo THEN lo ELSE IF n > hi THEN hi ELSE n

Gradient(s) == Clamp(2, 8, (4 * Buffered) \div s)

Fits(work, n) ==
    LET delta == IF 4 * n < work THEN 0 ELSE 4 * n - work
    IN delta * delta <= 4 * work

Rounded(work) ==
    CHOOSE n \in 0..64 :
        Fits(work, n) /\ ~Fits(work, n + 1)

Apply(base, s) ==
    LET candidate == Rounded(base * Gradient(s))
    IN IF NoFinalClamp THEN candidate ELSE Clamp(Lower, Upper, candidate)

Init == /\ limit = Lower
        /\ prior = Lower
        /\ sample = 24

Update(s) == /\ sample' = s
             /\ prior' = limit
             /\ limit' = Apply(limit, s)

Next == \E s \in Samples : Update(s)
Spec == Init /\ [][Next]_Vars

Bounded == limit \in Lower..Upper
GradientBounded == Gradient(sample) \in 2..8
LatencyMonotone ==
    \A fast, slow \in Samples : fast <= slow => Apply(prior, slow) <= Apply(prior, fast)
====
