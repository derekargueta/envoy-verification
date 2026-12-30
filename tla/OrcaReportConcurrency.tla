---- MODULE OrcaReportConcurrency ----
EXTENDS Integers

CONSTANT SplitReportState
VARIABLES initial, data, reportPc, refreshPc, output
Vars == <<initial, data, reportPc, refreshPc, output>>

Missing == -1
ReportTime == 6
ReportWeight == 9
MaxFirst == 4
MinLast == 3
InitialStates ==
    {[first |-> 0, last |-> last, weight |-> 2] : last \in 0..5}
    \cup {[first |-> Missing, last |-> Missing, weight |-> 1],
          [first |-> 5, last |-> 5, weight |-> 2]}

Publish(s) ==
    [s EXCEPT !.weight = ReportWeight, !.last = ReportTime,
              !.first = IF s.first = Missing THEN ReportTime ELSE s.first]
Refresh(s) ==
    IF s.first = Missing \/ MaxFirst < s.first THEN <<s, Missing>>
    ELSE IF s.last < MinLast THEN <<[s EXCEPT !.first = Missing], Missing>>
    ELSE <<s, s.weight>>

Init ==
    /\ initial \in InitialStates
    /\ data = initial
    /\ reportPc = 0
    /\ refreshPc = 0
    /\ output = Missing

ReportAtomic ==
    /\ reportPc = 0
    /\ reportPc' = 3
    /\ data' = Publish(data)
    /\ UNCHANGED <<initial, refreshPc, output>>

RefreshAtomic ==
    /\ refreshPc = 0
    /\ refreshPc' = 3
    /\ LET refreshed == Refresh(data)
       IN /\ data' = refreshed[1]
          /\ output' = refreshed[2]
    /\ UNCHANGED <<initial, reportPc>>

ReportSplit ==
    /\ CASE reportPc = 0 ->
               /\ data' = [data EXCEPT !.weight = ReportWeight]
               /\ reportPc' = 1
         [] reportPc = 1 ->
               /\ data' = [data EXCEPT !.last = ReportTime]
               /\ reportPc' = 2
         [] reportPc = 2 ->
               /\ data' = [data EXCEPT !.first =
                               IF data.first = Missing THEN ReportTime ELSE data.first]
               /\ reportPc' = 3
         [] OTHER -> FALSE
    /\ UNCHANGED <<initial, refreshPc, output>>

RefreshSplit ==
    /\ CASE refreshPc = 0 ->
               /\ refreshPc' = IF data.first = Missing \/ MaxFirst < data.first THEN 3 ELSE 1
               /\ UNCHANGED <<data, output>>
         [] refreshPc = 1 ->
               /\ refreshPc' = IF data.last < MinLast THEN 2 ELSE 4
               /\ UNCHANGED <<data, output>>
         [] refreshPc = 2 ->
               /\ data' = [data EXCEPT !.first = Missing]
               /\ refreshPc' = 3
               /\ UNCHANGED output
         [] refreshPc = 4 ->
               /\ output' = data.weight
               /\ refreshPc' = 3
               /\ UNCHANGED data
         [] OTHER -> FALSE
    /\ UNCHANGED <<initial, reportPc>>

Next == IF SplitReportState THEN ReportSplit \/ RefreshSplit ELSE ReportAtomic \/ RefreshAtomic
Spec == Init /\ [][Next]_Vars

HasSerialOutcome ==
    (reportPc = 3 /\ refreshPc = 3) =>
      LET refreshFirst == Refresh(initial)
      IN <<data, output>> \in
           {<<Publish(refreshFirst[1]), refreshFirst[2]>>, Refresh(Publish(initial))}
====
