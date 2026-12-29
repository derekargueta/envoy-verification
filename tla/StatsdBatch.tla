---- MODULE StatsdBatch ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT SkipSeparatorBudget
VARIABLES capacity, pending, sent, offered

Metrics == 1..4
Bytes == <<1, 2, 3, 5>>
Vars == <<capacity, pending, sent, offered>>

RECURSIVE Payload(_)
Payload(lines) == IF Len(lines) = 0 THEN 0 ELSE Bytes[Head(lines)] + Payload(Tail(lines))

WireLength(lines) == IF Len(lines) = 0 THEN 0 ELSE Payload(lines) + Len(lines) - 1
Packet(lines, direct) == [lines |-> lines, direct |-> direct]

Flush(packets, lines) ==
    IF Len(lines) = 0 THEN packets ELSE Append(packets, Packet(lines, FALSE))

Init ==
    /\ capacity \in 0..6
    /\ pending = <<>>
    /\ sent = <<>>
    /\ offered = {}

Offer(m) ==
    /\ offered' = offered \cup {m}
    /\ IF Bytes[m] >= capacity THEN
           /\ sent' = Append(sent, Packet(<<m>>, TRUE))
           /\ UNCHANGED pending
       ELSE IF WireLength(pending) + Bytes[m] + (IF SkipSeparatorBudget THEN 0 ELSE 1) > capacity THEN
           /\ sent' = Flush(sent, pending)
           /\ pending' = <<m>>
       ELSE
           /\ UNCHANGED sent
           /\ pending' = Append(pending, m)

Drain ==
    /\ sent' = Flush(sent, pending)
    /\ pending' = <<>>
    /\ UNCHANGED offered

Next == /\ UNCHANGED capacity
        /\ (Drain \/ \E m \in Metrics \ offered : Offer(m))

Spec == Init /\ [][Next]_Vars

BufferedFits ==
    /\ WireLength(pending) <= capacity
    /\ \A i \in DOMAIN sent :
           IF sent[i].direct THEN Len(sent[i].lines) = 1 /\ WireLength(sent[i].lines) >= capacity
           ELSE Len(sent[i].lines) > 0 /\ WireLength(sent[i].lines) <= capacity

Contents(lines) == {lines[i] : i \in DOMAIN lines}

RECURSIVE LinesSent(_)
LinesSent(packets) ==
    IF Len(packets) = 0 THEN 0 ELSE Len(Head(packets).lines) + LinesSent(Tail(packets))

Conservation ==
    /\ Contents(pending) \cup UNION {Contents(sent[i].lines) : i \in DOMAIN sent} = offered
    /\ Len(pending) + LinesSent(sent) = Cardinality(offered)
====
