---- MODULE SlowStartRebuild ----
EXTENDS Integers, Sequences

CONSTANT KeepOldDraws
VARIABLES enabled, expired, marked, generation, pending, lastDraw
Vars == <<enabled, expired, marked, generation, pending, lastDraw>>

None == -1
MaxGeneration == 3
MaxPending == 2

Init ==
    /\ enabled \in BOOLEAN
    /\ expired = FALSE
    /\ marked = TRUE
    /\ generation = 0
    /\ pending = <<>>
    /\ lastDraw = None

Toggle == /\ enabled' = ~enabled
          /\ UNCHANGED <<expired, marked, generation, pending, lastDraw>>

EndWindow == /\ ~expired
             /\ expired' = TRUE
             /\ UNCHANGED <<enabled, marked, generation, pending, lastDraw>>

NewWindow == /\ expired
             /\ generation < MaxGeneration
             /\ expired' = FALSE
             /\ marked' = TRUE
             /\ UNCHANGED <<enabled, generation, pending, lastDraw>>

Access(peeking) ==
    LET rebuild == enabled /\ expired /\ marked
    IN /\ generation' = IF rebuild THEN generation + 1 ELSE generation
       /\ marked' = (marked /\ ~rebuild)
       /\ LET usable == IF rebuild /\ ~KeepOldDraws THEN <<>> ELSE pending
          IN IF peeking THEN
                 /\ pending' = IF Len(usable) < MaxPending THEN Append(usable, generation') ELSE usable
                 /\ lastDraw' = None
             ELSE IF Len(usable) > 0 THEN
                 /\ pending' = Tail(usable)
                 /\ lastDraw' = Head(usable)
             ELSE
                 /\ pending' = <<>>
                 /\ lastDraw' = generation'
       /\ UNCHANGED <<enabled, expired>>

Next == Toggle \/ EndWindow \/ NewWindow \/ (\E peeking \in BOOLEAN : Access(peeking))
Spec == Init /\ [][Next]_Vars

PicksUseCurrentGeneration == lastDraw = None \/ lastDraw = generation
OnlyCurrentDrawsArePending == \A i \in 1..Len(pending) : pending[i] = generation
GenerationBounded == generation <= MaxGeneration
====
