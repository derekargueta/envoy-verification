--------------------------- MODULE OtelTimestamps ---------------------------
EXTENDS Naturals
CONSTANT AdvanceBeforeFlush
VARIABLES born, last, now, baseline, open, kind, point
vars == <<born,last,now,baseline,open,kind,point>>
NoStart == 0
Kinds == {"gauge","delta","cumulative"}

Init == /\ born \in 1..2 /\ last = born /\ now = born /\ baseline = born
        /\ open = FALSE /\ kind = "gauge" /\ point = <<1,NoStart>>

Begin(t) == /\ ~open /\ t \in (last+1)..5
            /\ open' = TRUE /\ now' = t /\ baseline' = last
            /\ last' = IF AdvanceBeforeFlush THEN t ELSE last
            /\ point' = <<t,NoStart>> /\ kind' = "gauge" /\ UNCHANGED born

Emit(k) ==
  /\ open /\ kind' = k
  /\ point' = <<now, CASE k = "cumulative" -> born
                       [] k = "delta" -> last
                       [] OTHER -> NoStart>>
  /\ UNCHANGED <<born,last,now,baseline,open>>

Finish == /\ open /\ open' = FALSE /\ last' = now
          /\ UNCHANGED <<born,now,baseline,kind,point>>

Next == Finish \/ (\E t \in 1..5 : Begin(t)) \/ (\E k \in Kinds : Emit(k)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
WindowMatches ==
  open => (point[1] = now /\ point[2] =
    (CASE kind = "cumulative" -> born [] kind = "delta" -> baseline [] OTHER -> NoStart))
StartPrecedesEnd == IF point[2] = NoStart THEN TRUE ELSE point[2] <= point[1]
=============================================================================
