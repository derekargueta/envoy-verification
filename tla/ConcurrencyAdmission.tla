---- MODULE ConcurrencyAdmission ----
EXTENDS Naturals, FiniteSets

CONSTANT IgnoreCasMismatch
VARIABLES capacity, outstanding, phase, seen

Workers == {"a", "b", "c"}
Vars == <<capacity, outstanding, phase, seen>>

Init ==
    /\ capacity \in 1..2
    /\ outstanding = 0
    /\ phase = [w \in Workers |-> "idle"]
    /\ seen = [w \in Workers |-> 0]

Read(w) ==
    /\ phase[w] = "idle"
    /\ phase' = [phase EXCEPT ![w] = "trying"]
    /\ seen' = [seen EXCEPT ![w] = outstanding]
    /\ UNCHANGED outstanding

Try(w, spurious) ==
    /\ phase[w] = "trying"
    /\ IF seen[w] >= capacity THEN
           /\ phase' = [phase EXCEPT ![w] = "idle"]
           /\ UNCHANGED <<seen, outstanding>>
       ELSE IF ~spurious /\ (seen[w] = outstanding \/ IgnoreCasMismatch) THEN
           /\ phase' = [phase EXCEPT ![w] = "admitted"]
           /\ outstanding' = outstanding + 1
           /\ UNCHANGED seen
       ELSE
           /\ seen' = [seen EXCEPT ![w] = outstanding]
           /\ UNCHANGED <<phase, outstanding>>

Release(w) ==
    /\ phase[w] = "admitted"
    /\ outstanding' = outstanding - 1
    /\ phase' = [phase EXCEPT ![w] = "idle"]
    /\ UNCHANGED seen

Next ==
    /\ UNCHANGED capacity
    /\ \E w \in Workers : Read(w) \/ Release(w) \/ \E spurious \in BOOLEAN : Try(w, spurious)

Spec == Init /\ [][Next]_Vars

WithCapacity == outstanding \in 0..capacity
MatchesAdmissions == outstanding = Cardinality({w \in Workers : phase[w] = "admitted"})
====
