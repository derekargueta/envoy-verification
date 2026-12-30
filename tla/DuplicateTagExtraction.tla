---- MODULE DuplicateTagExtraction ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT RememberFailedExtractor
VARIABLES rules, prefix, cursor, seen, retained

Vars == <<rules, prefix, cursor, seen, retained>>
Rule == [tag: {"a", "b"}, scope: {"global", "cluster", "listener"}, matched: BOOLEAN]
Registrations == UNION {[1..n -> Rule] : n \in 0..3}

Order(r, p) ==
    LET indices == [i \in DOMAIN r |-> i]
    IN SelectSeq(indices, LAMBDA i : r[i].scope = "global") \o
       SelectSeq(indices, LAMBDA i : r[i].scope = p)

Shared(tag) == Cardinality({i \in DOMAIN rules : rules[i].tag = tag}) > 1

Init ==
    /\ rules \in Registrations
    /\ prefix \in {"cluster", "listener", "none"}
    /\ cursor = 0
    /\ seen = {}
    /\ retained = <<>>

Next ==
    LET visits == Order(rules, prefix)
    IN /\ cursor < Len(visits)
       /\ UNCHANGED <<rules, prefix>>
       /\ cursor' = cursor + 1
       /\ LET i == visits[cursor']
              candidate == rules[i]
              tracked == Shared(candidate.tag)
              duplicate == tracked /\ candidate.tag \in seen
          IN /\ retained' =
                   IF ~duplicate /\ candidate.matched THEN Append(retained, i) ELSE retained
             /\ seen' =
                   IF ~duplicate /\ tracked /\ (candidate.matched \/ RememberFailedExtractor)
                   THEN seen \cup {candidate.tag} ELSE seen

Spec == Init /\ [][Next]_Vars

FirstSuccessful ==
    LET visits == Order(rules, prefix)
        positions == [j \in 1..cursor |-> j]
        winners == SelectSeq(positions, LAMBDA j :
                        rules[visits[j]].matched /\
                        \A k \in 1..(j - 1) :
                            ~(rules[visits[k]].matched /\ rules[visits[k]].tag = rules[visits[j]].tag))
    IN retained = [j \in DOMAIN winners |-> visits[winners[j]]]
====
