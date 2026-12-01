-------------------------- MODULE LuaVmCount --------------------------
EXTENDS Naturals
CONSTANT ChargeReuse
VARIABLES owner, count, temporary
vars == <<owner,count,temporary>>
Slots == {1,2,3}
Keys == {1,2}
Live(k) == \E s \in Slots : owner[s] = k
Weight(k) == k + 1
Contribution(k) == IF Live(k) THEN Weight(k) ELSE 0
Init == /\ owner = [s \in Slots |-> 0] /\ count = 0 /\ temporary = 0

Acquire(s,k) ==
  /\ owner[s] = 0 /\ temporary = 0
  /\ owner' = [owner EXCEPT ![s] = k]
  /\ count' = IF Live(k) /\ ~ChargeReuse THEN count ELSE count + Weight(k)
  /\ UNCHANGED temporary

Release(s) ==
  /\ owner[s] # 0
  /\ owner' = [owner EXCEPT ![s] = 0]
  /\ count' = IF \E t \in Slots \ {s} : owner[t] = owner[s]
              THEN count ELSE count - Weight(owner[s])
  /\ UNCHANGED temporary

BeginFailure(k) ==
  /\ temporary = 0 /\ ~Live(k)
  /\ temporary' = k /\ count' = count + Weight(k) /\ UNCHANGED owner

Unwind ==
  /\ temporary # 0
  /\ count' = count - Weight(temporary) /\ temporary' = 0 /\ UNCHANGED owner

Next == (\E s \in Slots, k \in Keys : Acquire(s,k)) \/
        (\E s \in Slots : Release(s)) \/ (\E k \in Keys : BeginFailure(k)) \/ Unwind
Spec == Init /\ [][Next]_vars
Balanced == count = Contribution(1) + Contribution(2) +
                    (IF temporary = 0 THEN 0 ELSE Weight(temporary))
========================================================================
