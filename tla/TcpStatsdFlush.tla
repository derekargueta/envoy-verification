---- MODULE TcpStatsdFlush ----
EXTENDS Naturals, Sequences

CONSTANT HostLoopInsideRegular
VARIABLES regularCount, used, hostCount, regularCursor, hostCursor, wire

Vars == <<regularCount, used, hostCount, regularCursor, hostCursor, wire>>
Regular(i) == [kind |-> "regular", id |-> i]
Host(i) == [kind |-> "host", id |-> i]

Init ==
    /\ regularCount \in 0..3
    /\ used \in [1..3 -> BOOLEAN]
    /\ hostCount \in 0..2
    /\ regularCursor = 0
    /\ hostCursor = 0
    /\ wire = <<>>

EmitRegular ==
    /\ regularCursor < regularCount
    /\ regularCursor' = regularCursor + 1
    /\ LET part == IF used[regularCursor'] THEN <<Regular(regularCursor')>> ELSE <<>>
       IN wire' = wire \o part \o
           (IF HostLoopInsideRegular THEN [i \in 1..hostCount |-> Host(i)] ELSE <<>>)
    /\ UNCHANGED hostCursor

EmitHost ==
    /\ ~HostLoopInsideRegular
    /\ regularCursor = regularCount
    /\ hostCursor < hostCount
    /\ hostCursor' = hostCursor + 1
    /\ wire' = Append(wire, Host(hostCursor'))
    /\ UNCHANGED regularCursor

Next ==
    /\ UNCHANGED <<regularCount, used, hostCount>>
    /\ (EmitRegular \/ EmitHost)

Spec == Init /\ [][Next]_Vars

Finished ==
    regularCursor = regularCount /\ (HostLoopInsideRegular \/ hostCursor = hostCount)

GaugeOrder ==
    LET regular == SelectSeq([i \in 1..regularCount |-> Regular(i)], LAMBDA g : used[g.id])
        hosts == [i \in 1..hostCount |-> Host(i)]
    IN Finished => wire = regular \o hosts
====
