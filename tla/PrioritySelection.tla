---- MODULE PrioritySelection ----
EXTENDS Naturals, Sequences

CONSTANT ResetBeforeDegraded
VARIABLES loads, hash, selected

Budget == 8
Slots == 1..4
Hashes == 0..(2 * Budget - 1)
Vars == <<loads, hash, selected>>

ValidLoads ==
    {w \in [Slots -> 0..Budget] : w[1] + w[2] + w[3] + w[4] = Budget}

RECURSIVE FirstCover(_, _, _, _)
FirstCover(w, ticket, slot, accumulated) ==
    IF slot > 4 THEN 0
    ELSE LET previous == IF slot = 3 /\ ResetBeforeDegraded THEN 0 ELSE accumulated
             next == previous + w[slot]
         IN IF ticket <= next THEN slot ELSE FirstCover(w, ticket, slot + 1, next)

Pick(w, h) == FirstCover(w, 1 + (h % Budget), 1, 0)

Init ==
    /\ loads = <<Budget, 0, 0, 0>>
    /\ hash = 0
    /\ selected = Pick(loads, hash)

Reallocate(w) ==
    /\ loads' = w
    /\ UNCHANGED hash
    /\ selected' = Pick(w, hash)

Choose(h) ==
    /\ hash' = h
    /\ UNCHANGED loads
    /\ selected' = Pick(loads, h)

Next == (\E w \in ValidLoads : Reallocate(w)) \/ (\E h \in Hashes : Choose(h))
Spec == Init /\ [][Next]_Vars

Repeat(slot, n) == [i \in 1..n |-> slot]
Reference(w) ==
    Repeat(1, w[1]) \o Repeat(2, w[2]) \o Repeat(3, w[3]) \o Repeat(4, w[4])

MatchesTicketTable == selected = Reference(loads)[1 + (hash % Budget)]
====
