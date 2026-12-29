---- MODULE ZoneResidual ----
EXTENDS Naturals, Sequences

CONSTANT InclusiveResidualThreshold
VARIABLES demand, supply, hasLocal, localityDraw, residualDraw, selected

Zones == 1..3
Scale == 3
Draws == 0..(Scale - 1)
Vars == <<demand, supply, hasLocal, localityDraw, residualDraw, selected>>

Shares ==
    {a \in [Zones -> 0..Scale] : a[1] + a[2] + a[3] \in (Scale - 1)..Scale}

RECURSIVE SumPrefix(_, _)
SumPrefix(a, n) == IF n = 0 THEN 0 ELSE SumPrefix(a, n - 1) + a[n]

Capacity(d, s, local) ==
    [i \in Zones |-> IF (i = 1 /\ local) \/ s[i] <= d[i] THEN 0 ELSE s[i] - d[i]]

Direct(d, s, local) == local /\ s[1] > 0 /\ s[1] >= d[1]
LocalGate(d, s, local) ==
    IF local /\ d[1] > 0 THEN (Scale * s[1]) \div d[1] ELSE 0

RECURSIVE Scan(_, _, _)
Scan(a, threshold, i) ==
    IF i > 3 THEN 0
    ELSE LET upper == SumPrefix(a, i)
         IN IF IF InclusiveResidualThreshold THEN threshold <= upper ELSE threshold < upper
            THEN i ELSE Scan(a, threshold, i + 1)

Route(d, s, local, directDraw, crossDraw) ==
    IF Direct(d, s, local) \/ directDraw < LocalGate(d, s, local) THEN 1
    ELSE LET caps == Capacity(d, s, local)
             total == SumPrefix(caps, 3)
         IN IF total = 0 THEN 1 + (crossDraw % 3)
            ELSE Scan(caps, crossDraw % total, 1)

Init ==
    /\ demand \in Shares
    /\ supply \in Shares
    /\ hasLocal \in BOOLEAN
    /\ localityDraw = 0
    /\ residualDraw = 0
    /\ selected = Route(demand, supply, hasLocal, localityDraw, residualDraw)

Next ==
    /\ UNCHANGED <<demand, supply, hasLocal>>
    /\ localityDraw' \in Draws
    /\ residualDraw' \in Draws
    /\ selected' = Route(demand, supply, hasLocal, localityDraw', residualDraw')

Spec == Init /\ [][Next]_Vars

Repeat(zone, n) == [i \in 1..n |-> zone]

MatchesTicketTable ==
    IF Direct(demand, supply, hasLocal) \/ localityDraw < LocalGate(demand, supply, hasLocal)
    THEN selected = 1
    ELSE LET caps == Capacity(demand, supply, hasLocal)
             table == Repeat(1, caps[1]) \o Repeat(2, caps[2]) \o Repeat(3, caps[3])
         IN IF Len(table) = 0 THEN selected = 1 + (residualDraw % 3)
            ELSE selected = table[1 + (residualDraw % Len(table))]

GateBounded == ~Direct(demand, supply, hasLocal) => LocalGate(demand, supply, hasLocal) < Scale
====
