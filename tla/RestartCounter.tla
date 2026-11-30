------------------------- MODULE RestartCounter -------------------------
EXTENDS Naturals, Sequences

CONSTANTS Modulus, Capacity, Overwrite
VARIABLES produced, own, child, pending, messages
vars == <<produced, own, child, pending, messages>>

Init == /\ produced = 0 /\ pending = 0 /\ messages = <<>>
        /\ own \in 0..(Modulus-1) /\ child = own

ParentAdd(n) == /\ produced' = (produced + n) % Modulus
                /\ pending' = (pending + n) % Modulus
                /\ UNCHANGED <<own, child, messages>>

ChildAdd(n) == /\ own' = (own + n) % Modulus
               /\ child' = (child + n) % Modulus
               /\ UNCHANGED <<produced, pending, messages>>

Export == /\ pending # 0 /\ Len(messages) < Capacity
          /\ messages' = Append(messages, pending) /\ pending' = 0
          /\ UNCHANGED <<produced, own, child>>

Merge == /\ messages # <<>>
         /\ child' = IF Overwrite THEN Head(messages)
                      ELSE (child + Head(messages)) % Modulus
         /\ messages' = Tail(messages)
         /\ UNCHANGED <<produced, own, pending>>

Next == Export \/ Merge \/ (\E n \in 1..(Modulus-1) : ParentAdd(n) \/ ChildAdd(n))
Spec == Init /\ [][Next]_vars

RECURSIVE Sum(_)
Sum(q) == IF q = <<>> THEN 0 ELSE Head(q) + Sum(Tail(q))

Balanced == (child + Sum(messages) + pending) % Modulus = (own + produced) % Modulus
=========================================================================
