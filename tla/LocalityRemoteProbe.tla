---- MODULE LocalityRemoteProbe ----
EXTENDS Integers

CONSTANT SplitEqually
VARIABLES inputs, result
Vars == <<inputs, result>>
Scale == 10
Localities == 0..2
Remote == 1..2
Counts == [Localities -> 0..3]
BaseWeights == [Localities -> 0..3]

InputSet ==
    { [hosts |-> hosts, base |-> base, frac |-> frac, local |-> local, snap |-> snap] :
        hosts \in Counts, base \in BaseWeights, frac \in 0..(Scale - 1),
        local \in BOOLEAN, snap \in BOOLEAN }

Legal(s) ==
    /\ \A i \in Localities : s.hosts[i] = 0 => s.base[i] = 0
    /\ s.snap => (s.local /\ s.hosts[0] > 0 /\ s.hosts[1] + s.hosts[2] > 0)

Sum(xs) == xs[0] + xs[1] + xs[2]
RemoteHosts(s) == s.hosts[1] + s.hosts[2]
UsesHeadroom(s) == Sum(s.base) > 0
ProbeEligible(s) == UsesHeadroom(s) /\ s.local /\ RemoteHosts(s) > 0

Before(s) ==
    IF ~UsesHeadroom(s) THEN s.hosts
    ELSE IF s.snap THEN [i \in Localities |-> IF i = 0 THEN 1 ELSE 0]
    ELSE s.base

Target(s) == Sum(Before(s)) * s.frac
RemoteBefore(s) == Scale * (Before(s)[1] + Before(s)[2])
Min(a, b) == IF a < b THEN a ELSE b
Max(a, b) == IF a > b THEN a ELSE b

Compute(s) ==
    LET base == Before(s)
        probe == ProbeEligible(s) /\ RemoteBefore(s) < Target(s)
        moved == IF probe THEN Min(Target(s) - RemoteBefore(s), Scale * base[0]) ELSE 0
        \* Use a shared denominator for the fraction and both remote shares.
        denom == Scale * Max(1, RemoteHosts(s)) * 2
        weight == [i \in Localities |->
                     base[i] * denom +
                       (IF i = 0 THEN -moved * Max(1, RemoteHosts(s)) * 2
                        ELSE IF SplitEqually THEN moved * Max(1, RemoteHosts(s))
                        ELSE moved * s.hosts[i] * 2)]
    IN [weight |-> weight, denom |-> denom, probe |-> probe,
        direct |-> UsesHeadroom(s) /\ s.snap /\ ~probe]

Init == /\ inputs \in {s \in InputSet : Legal(s)}
        /\ result = Compute(inputs)

Spec == Init /\ [][UNCHANGED Vars]_Vars

ConservesWeight == Sum(result.weight) = Sum(Before(inputs)) * result.denom
Nonnegative == \A i \in Localities : result.weight[i] >= 0
Gain(i) == result.weight[i] - Before(inputs)[i] * result.denom
Proportional == Gain(1) * inputs.hosts[2] = Gain(2) * inputs.hosts[1]
NoEmptyDestinations == \A i \in Localities : inputs.hosts[i] = 0 => result.weight[i] = 0
RemoteFloor ==
    ProbeEligible(inputs) =>
      Scale * (result.weight[1] + result.weight[2]) =
        Max(RemoteBefore(inputs), Target(inputs)) * result.denom
DirectHasNoRemote == result.direct => result.weight[1] + result.weight[2] = 0
====
