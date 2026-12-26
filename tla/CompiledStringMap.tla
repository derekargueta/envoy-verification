-------------------------- MODULE CompiledStringMap --------------------------
EXTENDS Naturals, Sequences
CONSTANT SkipEmptyBucket
VARIABLES mapping, query, candidates, pending, done, result
vars == <<mapping, query, candidates, pending, done, result>>
Bytes == {"a", "b"}
Keys == {<<>>} \cup {<<x>> : x \in Bytes} \cup {<<x,y>> : x \in Bytes, y \in Bytes}
Values == {0,1,2}

Init == /\ mapping \in [Keys -> Values]
        /\ query \in Keys
        /\ candidates = {k \in Keys : Len(k) = Len(query) /\ mapping[k] # 0 /\
                                         (~SkipEmptyBucket \/ k # <<>>)}
        /\ pending = DOMAIN query
        /\ done = FALSE /\ result = 0

Branch(i) == /\ ~done /\ i \in pending
             /\ candidates' = {k \in candidates : k[i] = query[i]}
             /\ pending' = pending \ {i}
             /\ UNCHANGED <<mapping, query, done, result>>

Leaf == /\ ~done
        /\ result' = IF query \in candidates THEN mapping[query] ELSE 0
        /\ done' = TRUE
        /\ UNCHANGED <<mapping, query, candidates, pending>>

Next == Leaf \/ (\E i \in pending : Branch(i)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars
LookupAgrees == done => result = mapping[query]
SameLength == \A k \in candidates : Len(k) = Len(query)
============================================================================
