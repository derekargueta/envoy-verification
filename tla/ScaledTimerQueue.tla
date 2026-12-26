---------------------------- MODULE ScaledTimerQueue ----------------------------
EXTENDS Naturals, Sequences
CONSTANT PushAtFront
VARIABLES now, scale, nextId, queue, fired, expected
vars == <<now,scale,nextId,queue,fired,expected>>

Init == /\ now = 0 /\ scale = 2 /\ nextId = 1
        /\ queue = <<>> /\ fired = <<>> /\ expected = <<>>

Due(timer) == timer[2] + scale <= now

RECURSIVE ReadyPrefix(_)
ReadyPrefix(q) ==
  IF q = <<>> THEN <<>>
  ELSE IF Due(Head(q)) THEN <<Head(q)>> \o ReadyPrefix(Tail(q))
  ELSE <<>>

Activate == /\ nextId <= 4 /\ nextId' = nextId + 1
            /\ LET item == <<nextId,now>>
               IN queue' = IF PushAtFront THEN <<item>> \o queue ELSE Append(queue,item)
            /\ UNCHANGED <<now,scale,fired,expected>>

Cancel(i) == /\ queue' = SelectSeq(queue, LAMBDA t: t[1] # i)
             /\ UNCHANGED <<now,scale,nextId,fired,expected>>

Advance(t) == /\ now' = t /\ UNCHANGED <<scale,nextId,queue,fired,expected>>
Rescale(s) == /\ scale' = s /\ UNCHANGED <<now,nextId,queue,fired,expected>>

RunQueue == /\ LET prefix == ReadyPrefix(queue)
               IN /\ fired' = prefix
                  /\ expected' = SelectSeq(queue, LAMBDA t: Due(t))
                  /\ queue' = SubSeq(queue,Len(prefix)+1,Len(queue))
            /\ UNCHANGED <<now,scale,nextId>>

Next == Activate \/ RunQueue \/ (\E i \in 1..4 : Cancel(i)) \/
        (\E t \in now..4 : Advance(t)) \/ (\E s \in 0..2 : Rescale(s))
Spec == Init /\ [][Next]_vars
QueueWorks ==
  /\ fired = expected
  /\ ReadyPrefix(queue) = SelectSeq(queue, LAMBDA t: Due(t))
  /\ \A i,j \in DOMAIN queue : i < j => queue[i][2] <= queue[j][2]
===============================================================================
