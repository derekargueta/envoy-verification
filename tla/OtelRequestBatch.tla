------------------------- MODULE OtelRequestBatch -------------------------
EXTENDS Naturals, Sequences
CONSTANT LateFlush
VARIABLES cap, arrived, accepted, sent, pending
vars == <<cap,arrived,accepted,sent,pending>>
Init == /\ cap \in 0..3 /\ arrived = 0
        /\ accepted = <<>> /\ sent = <<>> /\ pending = <<>>

Full == cap > 0 /\ (IF LateFlush THEN Len(pending) > cap ELSE Len(pending) >= cap)

Arrive(keep) ==
  /\ arrived < 7 /\ arrived' = arrived + 1 /\ UNCHANGED cap
  /\ sent' = IF Full THEN Append(sent,pending) ELSE sent
  /\ LET ready == IF Full THEN <<>> ELSE pending
     IN pending' = IF keep THEN Append(ready,arrived') ELSE ready
  /\ accepted' = IF keep THEN Append(accepted,arrived') ELSE accepted

Flush ==
  /\ pending # <<>> /\ sent' = Append(sent,pending) /\ pending' = <<>>
  /\ UNCHANGED <<cap,arrived,accepted>>

Next == Flush \/ (\E keep \in BOOLEAN : Arrive(keep)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars

RECURSIVE Flatten(_)
Flatten(batches) == IF batches = <<>> THEN <<>> ELSE Head(batches) \o Flatten(Tail(batches))
ExactlyOnceInOrder == Flatten(sent) \o pending = accepted
RequestBound ==
  /\ cap = 0 \/ Len(pending) <= cap
  /\ \A i \in DOMAIN sent : Len(sent[i]) > 0 /\ (cap = 0 \/ Len(sent[i]) <= cap)
=============================================================================
