------------------------- MODULE OtelHistogramMerge -------------------------
EXTENDS Naturals, Sequences
CONSTANT OmitOverflowMerge
VARIABLES mode, bound, buckets, count, history
vars == <<mode,bound,buckets,count,history>>
Batches == {<<>>} \cup {<<a>> : a \in {1,4}} \cup
           {<<a,b>> : a \in {1,4}, b \in {1,4}}

RECURSIVE Below(_,_)
Below(samples, limit) ==
  IF samples = <<>> THEN 0
  ELSE (IF Head(samples) <= limit THEN 1 ELSE 0) + Below(Tail(samples),limit)

Init == /\ mode \in {"delta","cumulative"}
        /\ bound = 0 /\ buckets = <<0,0>> /\ count = 0 /\ history = <<>>

Receive(limit, samples) ==
  /\ Len(history) + Len(samples) <= 5
  /\ UNCHANGED mode
  /\ IF (mode = "delta" /\ samples = <<>>) \/ (bound # 0 /\ bound # limit)
     THEN UNCHANGED <<bound,buckets,count,history>>
     ELSE LET inside == Below(samples,limit)
              outside == Len(samples) - inside
              overflow == IF OmitOverflowMerge /\ bound # 0 THEN 0 ELSE outside
          IN /\ bound' = limit /\ count' = count + Len(samples)
             /\ buckets' = <<buckets[1] + inside, buckets[2] + overflow>>
             /\ history' = history \o samples

Next == \E limit \in {2,3}, samples \in Batches : Receive(limit,samples)
Spec == Init /\ [][Next]_vars
CountAgrees == count = Len(history) /\ buckets[1] + buckets[2] = count
BucketAgrees == buckets = <<Below(history,bound), Len(history) - Below(history,bound)>>
=============================================================================
