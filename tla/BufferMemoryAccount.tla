---- MODULE BufferMemoryAccount ----
EXTENDS Naturals

CONSTANT KeepOldMembership
VARIABLES balance, attached, cached, members

Accounts == {"a", "b"}
Balances == 0..10
Buckets == 1..3
Vars == <<balance, attached, cached, members>>

(* Positive ranks encode zero-based indices plus one. Divide by two to model shift 1. *)
Rank(n) ==
    LET shifted == n \div 2
    IN CASE shifted = 0 -> 0
         [] shifted = 1 -> 1
         [] shifted < 4 -> 2
         [] OTHER -> 3

Init ==
    /\ balance = [a \in Accounts |-> 0]
    /\ attached = Accounts
    /\ cached = [a \in Accounts |-> 0]
    /\ members = [b \in Buckets |-> {}]

Reclassify(a, desired) ==
    LET old == cached[a]
    IN /\ cached' = [cached EXCEPT ![a] = desired]
       /\ members' = [b \in Buckets |->
              IF old = desired THEN members[b]
              ELSE IF b = desired THEN members[b] \cup {a}
                   ELSE IF b = old /\ ~KeepOldMembership THEN members[b] \ {a}
                        ELSE members[b]]

ChangeBalance(a, n) ==
    /\ balance' = [balance EXCEPT ![a] = n]
    /\ UNCHANGED attached
    /\ Reclassify(a, IF a \in attached THEN Rank(n) ELSE 0)

Detach(a) ==
    /\ attached' = attached \ {a}
    /\ UNCHANGED balance
    /\ Reclassify(a, 0)

Next ==
    \/ \E a \in Accounts, n \in Balances : ChangeBalance(a, n)
    \/ \E a \in Accounts : Detach(a)

Spec == Init /\ [][Next]_Vars

(* Reference membership from balance intervals rather than cached ranks. *)
InRange(b, n) ==
    /\ 2 ^ b <= n
    /\ (b = 3 \/ n < 2 ^ (b + 1))

MembershipMatches ==
    \A b \in Buckets : members[b] = {a \in attached : InRange(b, balance[a])}

CacheMatches ==
    \A a \in Accounts :
        IF cached[a] = 0
        THEN \A b \in Buckets : a \notin members[b]
        ELSE a \in members[cached[a]]
====
