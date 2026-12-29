---- MODULE LocalityWeight ----
EXTENDS Naturals

CONSTANT CountExcludedHosts
VARIABLES inputs, factor, effective, scheduled

Sites == {1, 2}
Classes == {"healthy", "degraded"}
Vars == <<inputs, factor, effective, scheduled>>

Counts ==
    {r \in [total: 0..2, excluded: 0..2, healthy: 0..2, degraded: 0..2, weight: 0..2] :
         r.excluded + r.healthy + r.degraded <= r.total}

Min(a, b) == IF a <= b THEN a ELSE b

Weight(r, kind, f) ==
    LET capacity == IF CountExcludedHosts THEN r.total ELSE r.total - r.excluded
        den == 100 * capacity
    IN <<r.weight * Min(den, f * r[kind]), den>>

Build(i, f) == [k \in Classes |-> [s \in Sites |-> Weight(i[s], k, f)]]
Schedule(e) == [k \in Classes |-> {s \in Sites : e[k][s][1] > 0}]

Init ==
    /\ inputs = [s \in Sites |-> [total |-> 0, excluded |-> 0, healthy |-> 0,
                                 degraded |-> 0, weight |-> 0]]
    /\ factor = 100
    /\ effective = Build(inputs, factor)
    /\ scheduled = Schedule(effective)

Update(i, f) ==
    /\ inputs' = i
    /\ factor' = f
    /\ effective' = Build(i, f)
    /\ scheduled' = Schedule(effective')

Next ==
    \/ \E s \in Sites, r \in Counts : Update([inputs EXCEPT ![s] = r], factor)
    \/ \E f \in {100, 140, 200} : Update(inputs, f)

Spec == Init /\ [][Next]_Vars

ExpectedRatio ==
    \A k \in Classes, s \in Sites :
        LET r == inputs[s]
            cap == 100 * (r.total - r.excluded)
            available == factor * r[k]
            num == effective[k][s][1]
            den == effective[k][s][2]
        IN IF cap = 0 THEN num = 0
           ELSE /\ den > 0
                /\ IF cap <= available THEN num = r.weight * den
                   ELSE num * cap = r.weight * available * den

EligibleMembership ==
    \A k \in Classes :
        scheduled[k] = {s \in Sites : inputs[s].weight > 0 /\ inputs[s][k] > 0}
====
