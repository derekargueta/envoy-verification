---- MODULE SlowStartTracking ----
EXTENDS Integers

CONSTANT IgnoreExistingHealthTimestamp
VARIABLES now, window, healthy, stamps, latest
Vars == <<now, window, healthy, stamps, latest>>

Hosts == 1..2
Missing == -1
Limit == 7

Init ==
    /\ now = 0
    /\ window \in 1..3
    /\ healthy = {}
    /\ stamps = [h \in Hosts |-> Missing]
    /\ latest = 0

Observe(h, isHealthy, inputStamp) ==
    LET newStamp == IF isHealthy /\ inputStamp = Missing THEN now ELSE inputStamp
        relevant == isHealthy /\ newStamp > latest /\ now <= newStamp + window
        track == relevant /\ (~IgnoreExistingHealthTimestamp \/ inputStamp = Missing)
    IN /\ healthy' = IF isHealthy THEN healthy \cup {h} ELSE healthy \ {h}
       /\ stamps' = [stamps EXCEPT ![h] = newStamp]
       /\ latest' = IF track THEN newStamp ELSE latest
       /\ UNCHANGED <<now, window>>

Tick ==
    /\ now < Limit
    /\ now' = now + 1
    /\ UNCHANGED <<window, healthy, stamps, latest>>

Next == Tick \/
    \E h \in Hosts, isHealthy \in BOOLEAN, inputStamp \in {Missing} \cup (0..now) :
      Observe(h, isHealthy, inputStamp)
Spec == Init /\ [][Next]_Vars

Ramping(stamp) == stamp # Missing /\ now < stamp + window
NoFalseFastPath ==
    now > latest + window => \A h \in healthy : ~Ramping(stamps[h])
LiveTimestampCovered ==
    \A h \in healthy : Ramping(stamps[h]) => stamps[h] <= latest
ObservedHealthyHasTimestamp == \A h \in healthy : stamps[h] # Missing
====
