------------------------- MODULE LuaDynamicMetadata -------------------------
EXTENDS TLC

CONSTANTS Namespaces, Keys, Values, Missing, EagerInsert
VARIABLES fields, present, before, outcome

vars == <<fields, present, before, outcome>>
Slots == Namespaces \X Keys

Init ==
  /\ fields = [slot \in Slots |-> Missing]
  /\ present = {}
  /\ before = <<fields, present>>
  /\ outcome = <<"initial">>

Attempt(ns, key, value, converting, iterating) ==
  /\ before' = <<fields, present>>
  /\ IF iterating THEN
       /\ UNCHANGED <<fields, present>>
       /\ outcome' = <<"rejected">>
     ELSE IF converting THEN
       /\ fields' = [fields EXCEPT ![<<ns, key>>] = value]
       /\ present' = present \cup {ns}
       /\ outcome' = <<"written", ns, key, value>>
     ELSE
       /\ UNCHANGED fields
       /\ present' = IF EagerInsert THEN present \cup {ns} ELSE present
       /\ outcome' = <<"rejected">>

Next ==
  \E ns \in Namespaces, key \in Keys, value \in Values,
     converting \in BOOLEAN, iterating \in BOOLEAN :
       Attempt(ns, key, value, converting, iterating)

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ fields \in [Slots -> Values \cup {Missing}]
  /\ present \subseteq Namespaces
  /\ before \in ([Slots -> Values \cup {Missing}] \X (SUBSET Namespaces))
  /\ outcome \in {<<"initial">>, <<"rejected">>} \cup
                   ({"written"} \X Namespaces \X Keys \X Values)

RejectedWriteIsAtomic ==
  outcome[1] = "rejected" => <<fields, present>> = before

SuccessfulWriteIsLocal ==
  IF outcome[1] # "written" THEN TRUE
  ELSE
    LET ns == outcome[2]
        slot == <<ns, outcome[3]>>
    IN /\ fields[slot] = outcome[4]
       /\ present = before[2] \cup {ns}
       /\ \A other \in Slots \ {slot} : fields[other] = before[1][other]
=============================================================================
