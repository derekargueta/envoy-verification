------------------------- MODULE EdfOrdering -------------------------
EXTENDS Naturals, FiniteSets

CONSTANT ReverseTie
VARIABLES queue, picked, previous
vars == <<queue, picked, previous>>
Entries == (0..2) \X (0..2)
Lower(a, b) ==
  a[1] > b[1] \/ (a[1] = b[1] /\
    (IF ReverseTie THEN a[2] < b[2] ELSE a[2] > b[2]))

Init == /\ queue \in SUBSET Entries
        /\ previous = {}
        /\ picked = <<>>
Pop == \E e \in queue :
         /\ \A other \in queue : ~Lower(e, other)
         /\ previous' = queue
         /\ picked' = e
         /\ queue' = queue \ {e}
Next == Pop \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
EarliestDeadline ==
  IF previous = {} THEN TRUE ELSE \A e \in previous : picked[1] <= e[1]
FirstOnTie ==
  IF previous = {} THEN TRUE ELSE
    \A e \in previous : e[1] = picked[1] => picked[2] <= e[2]
AvailableWinner == queue # {} => ENABLED Pop
======================================================================
