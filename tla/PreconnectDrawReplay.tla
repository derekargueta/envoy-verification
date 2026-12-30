---- MODULE PreconnectDrawReplay ----
EXTENDS Integers, Sequences

CONSTANT KeepStashOnRebuild
VARIABLES queue, cap, nextDraw, chosen, expected, issued, consumed
Vars == <<queue, cap, nextDraw, chosen, expected, issued, consumed>>
Caps == 0..3
MaxDraws == 6
NoChoice == -1

Init ==
    /\ queue = <<>>
    /\ cap \in Caps
    /\ nextDraw = 0
    /\ chosen = NoChoice
    /\ expected = NoChoice
    /\ issued = <<>>
    /\ consumed = 0

Peek ==
    /\ Len(queue) < cap
    /\ nextDraw < MaxDraws
    /\ queue' = Append(queue, nextDraw)
    /\ issued' = Append(issued, nextDraw)
    /\ nextDraw' = nextDraw + 1
    /\ UNCHANGED <<cap, chosen, expected, consumed>>

Choose ==
    /\ Len(queue) > 0 \/ nextDraw < MaxDraws
    /\ IF Len(queue) > 0 THEN
           /\ chosen' = Head(queue)
           /\ queue' = Tail(queue)
           /\ UNCHANGED nextDraw
       ELSE
           /\ chosen' = nextDraw
           /\ nextDraw' = nextDraw + 1
           /\ UNCHANGED queue
    /\ IF consumed < Len(issued) THEN
           /\ expected' = issued[consumed + 1]
           /\ consumed' = consumed + 1
       ELSE
           /\ expected' = nextDraw
           /\ UNCHANGED consumed
    /\ UNCHANGED <<cap, issued>>

Rebuild(newCap) ==
    /\ cap' = newCap
    /\ IF KeepStashOnRebuild THEN UNCHANGED queue ELSE queue' = <<>>
    /\ issued' = <<>>
    /\ consumed' = 0
    /\ UNCHANGED <<nextDraw, chosen, expected>>

Next == Peek \/ Choose \/ (\E newCap \in Caps : Rebuild(newCap))
Spec == Init /\ [][Next]_Vars

PendingMatches == queue = SubSeq(issued, consumed + 1, Len(issued))
ReplayMatches == chosen = expected
WithinCap == Len(queue) <= cap
====
