------------------------ MODULE LuaStatsMutation ------------------------
EXTENDS Integers, Sequences
CONSTANT MutateBeforeReject
VARIABLES metrics, previous, request, accepted
vars == <<metrics, previous, request, accepted>>

Ops == {"counterAdd", "gaugeAdd", "gaugeSub", "gaugeSet", "histogramRecord"}
Zero == [counter |-> 0, gauge |-> 0, samples |-> <<>>]
Init == /\ metrics = Zero /\ previous = Zero
        /\ request = <<"counterAdd", 0>> /\ accepted = TRUE

Update(m, op, amount) ==
  LET n == amount % 4
  IN CASE op = "counterAdd" -> [m EXCEPT !.counter = (@ + n) % 4]
       [] op = "gaugeAdd" -> [m EXCEPT !.gauge = (@ + n) % 4]
       [] op = "gaugeSub" -> [m EXCEPT !.gauge = (@ - n) % 4]
       [] op = "gaugeSet" -> [m EXCEPT !.gauge = n]
       [] OTHER -> [m EXCEPT !.samples = Append(@, n)]

Invoke(op, n) ==
  /\ IF op = "histogramRecord" /\ (n >= 0 \/ MutateBeforeReject)
       THEN Len(metrics.samples) < 2 ELSE TRUE
  /\ ((op = "gaugeSub" /\ n >= 0) => n <= metrics.gauge)
  /\ request' = <<op, n>> /\ previous' = metrics
  /\ accepted' = (n >= 0)
  /\ metrics' = IF accepted' \/ MutateBeforeReject THEN Update(metrics, op, n)
                ELSE metrics

Next == \E op \in Ops, n \in -2..2 : Invoke(op, n)
Spec == Init /\ [][Next]_vars
RejectsNegative == accepted = (request[2] >= 0)
RejectedIsAtomic == ~accepted => metrics = previous
PreservesOtherMetrics ==
  /\ (request[1] # "counterAdd" => metrics.counter = previous.counter)
  /\ (request[1] \notin {"gaugeAdd", "gaugeSub", "gaugeSet"} => metrics.gauge = previous.gauge)
  /\ (request[1] # "histogramRecord" => metrics.samples = previous.samples)
=========================================================================
