---- MODULE RetryBudgetWindow ----
EXTENDS Naturals, Sequences

CONSTANT DropEmptySlots
VARIABLES total, recording, current, closed, reference, retiring, written, ticking
Vars == <<total, recording, current, closed, reference, retiring, written, ticking>>

Slots == 3
MaxWrites == 6
RECURSIVE Sum(_)
Sum(q) == IF Len(q) = 0 THEN 0 ELSE Head(q) + Sum(Tail(q))

Init ==
    /\ total = 0
    /\ recording = 0
    /\ current = 0
    /\ closed = <<>>
    /\ reference = <<>>
    /\ retiring = 0
    /\ written = 0
    /\ ticking = FALSE

BeginRequest ==
    /\ written < MaxWrites
    /\ written' = written + 1
    /\ total' = total + 1
    /\ recording' = recording + 1
    /\ UNCHANGED <<current, closed, reference, retiring, ticking>>

FinishRequest ==
    /\ recording > 0
    /\ recording' = recording - 1
    /\ current' = current + 1
    /\ UNCHANGED <<total, closed, reference, retiring, written, ticking>>

Retain(q) == IF Len(q) >= Slots THEN Tail(q) ELSE q

Rotate ==
    /\ ~ticking
    /\ LET updated == IF DropEmptySlots /\ current = 0 THEN closed ELSE Append(closed, current)
       IN /\ closed' = Retain(updated)
          /\ retiring' = IF Len(updated) >= Slots THEN Head(updated) ELSE 0
    /\ reference' = Retain(Append(reference, current))
    /\ current' = 0
    /\ ticking' = TRUE
    /\ UNCHANGED <<total, recording, written>>

Expire ==
    /\ ticking
    /\ total' = total - retiring
    /\ retiring' = 0
    /\ ticking' = FALSE
    /\ UNCHANGED <<recording, current, closed, reference, written>>

Next == BeginRequest \/ FinishRequest \/ Rotate \/ Expire
Spec == Init /\ [][Next]_Vars

Conserved == total = recording + current + Sum(closed) + retiring
ExpiryDoesNotUnderflow == total >= retiring
MatchesWindow == ~ticking => total = recording + current + Sum(reference)
BoundedSlots == Len(closed) < Slots
====
