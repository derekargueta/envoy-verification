---- MODULE LocalityUtilizationHistory ----
EXTENDS Integers

CONSTANT UsePositionAsKey
VARIABLES sites, stored, reference, stale, time
Vars == <<sites, stored, reference, stale, time>>

Ids == 1..3
Slots == 1..2
Absent == 0
Missing == -1
Unit == 64
MaxRefreshes == 4
Topologies == {layout \in [Slots -> (Ids \cup {Absent})] :
                 layout[1] = Absent \/ layout[2] = Absent \/ layout[1] # layout[2]}
Readings == [Ids -> {Missing, 0, Unit}]

Init ==
    /\ sites = [i \in Slots |-> Absent]
    /\ stored = [i \in Slots |-> Missing]
    /\ reference = [id \in Ids |-> Missing]
    /\ stale = {}
    /\ time = 0

Combine(old, sample) ==
    IF sample = Missing THEN old
    ELSE IF old = Missing THEN sample
    ELSE (old + sample) \div 2

Member(layout, id) == \E i \in Slots : layout[i] = id

Previous(i, id) ==
    IF UsePositionAsKey THEN stored[i]
    ELSE IF sites[1] = id THEN stored[1]
    ELSE IF sites[2] = id THEN stored[2]
    ELSE Missing

Refresh(layout, readings) ==
    /\ sites' = layout
    /\ stored' = [i \in Slots |->
                    IF layout[i] = Absent THEN Missing
                    ELSE Combine(Previous(i, layout[i]), readings[layout[i]])]
    /\ reference' = [id \in Ids |->
                       IF Member(layout, id) THEN Combine(reference[id], readings[id])
                       ELSE Missing]
    /\ stale' = {i \in Slots : layout[i] # Absent /\
                   readings[layout[i]] = Missing /\ Previous(i, layout[i]) # Missing}
    /\ time' = time + 1

Next == time < MaxRefreshes /\
        \E layout \in Topologies, readings \in Readings : Refresh(layout, readings)
Spec == Init /\ [][Next]_Vars

MatchesIdentity ==
    \A i \in Slots : stored[i] =
      IF sites[i] = Absent THEN Missing ELSE reference[sites[i]]
NoGhostHistory == \A id \in Ids : ~Member(sites, id) => reference[id] = Missing
StaleHasHistory == \A i \in stale : sites[i] # Absent /\ stored[i] # Missing
Bounded == \A i \in Slots : stored[i] \in {Missing} \cup (0..Unit)
====
