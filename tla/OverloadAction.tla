---- MODULE OverloadAction ----
EXTENDS Naturals, FiniteSets

CONSTANT ReportLastTrigger
VARIABLES pressure, action, active, scale, timerScale

Resources == {"memory", "cpu"}
Full == 4
Pressures == 0..6
Trigger(p) == IF p <= 1 THEN 0 ELSE IF p >= 5 THEN Full ELSE p - 1
MaxTrigger(p) ==
    CHOOSE m \in 0..Full :
        /\ \E r \in Resources : Trigger(p[r]) = m
        /\ \A r \in Resources : Trigger(p[r]) <= m

Init ==
    /\ pressure = [r \in Resources |-> 0]
    /\ action = 0
    /\ active = FALSE
    /\ scale = 0
    /\ timerScale = Full

Update(r, p) ==
    /\ pressure' = [pressure EXCEPT ![r] = p]
    /\ action' = MaxTrigger(pressure')
    /\ timerScale' = Full - action'
    /\ IF Trigger(pressure[r]) = Trigger(p)
          THEN UNCHANGED <<active, scale>>
          ELSE LET reported == IF ReportLastTrigger THEN Trigger(p) ELSE action'
               IN /\ active' = (reported = Full)
                  /\ scale' = (100 * reported) \div Full

Next == \E r \in Resources, p \in Pressures : Update(r, p)
Spec == Init /\ [][Next]_<<pressure, action, active, scale, timerScale>>

TimerMatchesAction ==
    /\ action = MaxTrigger(pressure)
    /\ \A r \in Resources : timerScale <= Full - Trigger(pressure[r])

MetricsMatchAction ==
    /\ active = (action = Full)
    /\ scale = (100 * action) \div Full
====
