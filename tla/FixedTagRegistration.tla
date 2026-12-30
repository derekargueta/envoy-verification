---- MODULE FixedTagRegistration ----
EXTENDS Naturals, Sequences

CONSTANT BootstrapOverrides
VARIABLES cli, bootstrap, cursor, registered

Vars == <<cli, bootstrap, cursor, registered>>
Tag == [name: {"service", "region"}, value: {"a", "b"}]
Inputs == UNION {[1..n -> Tag] : n \in 0..2}

Init ==
    /\ cli \in Inputs
    /\ bootstrap \in Inputs
    /\ cursor = 0
    /\ registered = <<>>

Next ==
    LET incoming == cli \o bootstrap
    IN /\ cursor < Len(incoming)
       /\ UNCHANGED <<cli, bootstrap>>
       /\ cursor' = cursor + 1
       /\ LET tag == incoming[cursor']
              present == \E i \in DOMAIN registered : registered[i].name = tag.name
          IN registered' =
               IF ~present THEN Append(registered, tag)
               ELSE IF BootstrapOverrides /\ cursor' > Len(cli) THEN
                   [i \in DOMAIN registered |-> IF registered[i].name = tag.name
                                                 THEN tag ELSE registered[i]]
               ELSE registered

Spec == Init /\ [][Next]_Vars

FirstOccurrence ==
    LET input == cli \o bootstrap
        winners == SelectSeq([i \in 1..cursor |-> i], LAMBDA i :
                    \A j \in 1..(i - 1) : input[j].name # input[i].name)
    IN registered = [i \in DOMAIN winners |-> input[winners[i]]]
====
