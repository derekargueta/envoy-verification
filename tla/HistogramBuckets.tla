-------------------------- MODULE HistogramBuckets --------------------------
EXTENDS Naturals
CONSTANT OverlapBoundary
VARIABLES counts, bins, outside
vars == <<counts, bins, outside>>

Total(c) == c[1] + c[2] + c[3] + c[4]
Cumulative(c) == <<c[1], c[1] + c[2], c[1] + c[2] + c[3]>>
Disjoint(c) ==
  LET cumulative == Cumulative(c)
  IN <<cumulative[1], cumulative[2] - cumulative[1], cumulative[3] - cumulative[2]>>
Overflow(c) ==
  IF OverlapBoundary THEN c[3] + c[4] ELSE Total(c) - Cumulative(c)[3]

Init == /\ counts = <<0,0,0,0>> /\ bins = Disjoint(counts) /\ outside = Overflow(counts)
Refresh(c) == /\ counts' = c /\ bins' = Disjoint(c) /\ outside' = Overflow(c)
Next == \E c \in {<<a,b,c,d>> : a,b,c,d \in 0..2} : Refresh(c)
Spec == Init /\ [][Next]_vars
Conservation == bins[1] + bins[2] + bins[3] + outside = Total(counts)
=============================================================================
