---- MODULE StatNameRemoval ----
EXTENDS Naturals

CONSTANT KeepAdjacentSpans
VARIABLES spans, removed

Vars == <<spans, removed>>
Endpoints == 0..6
Candidates == {pair \in Endpoints \X Endpoints : pair[1] <= pair[2]}

Init == /\ spans = {}
        /\ removed = {}

SharesBoundary(a, b) ==
    IF KeepAdjacentSpans THEN a[1] < b[2] /\ b[1] < a[2]
    ELSE a[1] <= b[2] /\ b[1] <= a[2]

Hull(group) ==
    LET lower == {s[1] : s \in group}
        upper == {s[2] : s \in group}
    IN <<CHOOSE l \in lower : \A n \in lower : l <= n,
         CHOOSE r \in upper : \A n \in upper : n <= r>>

Insert(incoming) ==
    /\ removed' = (removed \cup (incoming[1]..(incoming[2] - 1)))
    /\ IF incoming[1] = incoming[2] THEN UNCHANGED spans
       ELSE LET merged == {s \in spans : SharesBoundary(s, incoming)}
            IN spans' = ((spans \ merged) \cup {Hull(merged \cup {incoming})})

Next == \E incoming \in Candidates : Insert(incoming)
Spec == Init /\ [][Next]_Vars

Canonical ==
    /\ \A s \in spans : s[1] < s[2]
    /\ \A a, b \in spans : a # b => (a[2] < b[1] \/ b[2] < a[1])

RemovesExactly ==
    removed = UNION {s[1]..(s[2] - 1) : s \in spans}
====
