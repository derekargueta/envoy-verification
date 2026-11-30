---------------------------- MODULE EdfPrepick ----------------------------
EXTENDS Naturals, Sequences
CONSTANTS Hosts, Limit, DoubleSelect
VARIABLES selected, delivered, pending
vars == <<selected, delivered, pending>>

Init == /\ selected = <<>>
        /\ delivered = <<>>
        /\ pending = <<>>

Peek(h) == /\ Len(selected) < Limit
           /\ selected' = Append(selected, h)
           /\ pending' = Append(pending, h)
           /\ UNCHANGED delivered

Direct(h) == /\ pending = <<>>
             /\ Len(selected) < Limit
             /\ selected' = Append(selected, h)
             /\ delivered' = Append(delivered, h)
             /\ UNCHANGED pending

Consume == /\ pending # <<>>
           /\ delivered' = Append(delivered, Head(pending))
           /\ pending' = Tail(pending)
           /\ selected' = IF DoubleSelect THEN Append(selected, Head(pending))
                           ELSE selected

Next == Consume \/ (\E h \in Hosts : Peek(h) \/ Direct(h)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
ConservesOrder == selected = delivered \o pending
===========================================================================
