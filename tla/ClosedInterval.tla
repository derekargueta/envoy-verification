------------------------- MODULE ClosedInterval -------------------------
EXTENDS Integers
CONSTANT IgnoreLowerOffset
VARIABLES low, high, value, original, inverted
vars == <<low, high, value, original, inverted>>
Clamp(l,h,x) == IF x < l THEN l ELSE IF x > h THEN h ELSE x
Reflect(l,h,x) == h - (x - (IF IgnoreLowerOffset THEN 0 ELSE l))
Init == /\ low \in -3..3 /\ high \in low..3
        /\ \E input \in -5..5 : value = Clamp(low,high,input)
        /\ original = value /\ inverted = FALSE
Flip == /\ value' = Reflect(low,high,value) /\ inverted' = ~inverted
        /\ UNCHANGED <<low, high, original>>
Spec == Init /\ [][Flip]_vars
WithinBounds == value \in low..high
EvenInversionsRestore == ~inverted => value = original
==========================================================================
