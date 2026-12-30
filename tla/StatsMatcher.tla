---- MODULE StatsMatcher ----
EXTENDS Naturals, Sequences

CONSTANT RejectFastInclusion
VARIABLES inclusive, hasSlow, slowMatch, keys, name, fastResult, rejected

Vars == <<inclusive, hasSlow, slowMatch, keys, name, fastResult, rejected>>
Prefixes == {<<1>>, <<2>>, <<1, 2>>}
Symbol(n) == <<"symbol", n>>
Dynamic(n) == <<"dynamic", n>>
Tokens == {Symbol(1), Symbol(2), Dynamic(1), Dynamic(2)}
Names == UNION {[1..len -> Tokens] : len \in 0..3}

RECURSIVE StartsWithSymbols(_, _)
StartsWithSymbols(k, n) ==
    IF Len(k) = 0 THEN TRUE
    ELSE IF Len(n) = 0 THEN FALSE
    ELSE Head(n) = Symbol(Head(k)) /\ StartsWithSymbols(Tail(k), Tail(n))

Fast(i, s, prefix) ==
    IF (i \/ ~s) /\ prefix = i THEN "rejects"
    ELSE IF prefix THEN IF RejectFastInclusion THEN "rejects" ELSE "matches"
         ELSE "no-match"

Reject(result, i, s) ==
    IF result = "no-match" THEN s = i ELSE result = "rejects"

Init ==
    /\ inclusive \in BOOLEAN
    /\ hasSlow \in BOOLEAN
    /\ slowMatch \in (IF hasSlow THEN BOOLEAN ELSE {FALSE})
    /\ keys \in Prefixes
    /\ name \in Names
    /\ fastResult = Fast(inclusive, hasSlow, StartsWithSymbols(keys, name))
    /\ rejected = Reject(fastResult, inclusive, slowMatch)

Next == /\ UNCHANGED Vars
Spec == Init /\ [][Next]_Vars

PrefixBySlice ==
    IF Len(name) < Len(keys) THEN FALSE
    ELSE SubSeq(name, 1, Len(keys)) = [j \in DOMAIN keys |-> Symbol(keys[j])]

MatchesCombinedRules == rejected = ((PrefixBySlice \/ slowMatch) = inclusive)
====
