----------------------- MODULE OtelResourceRegistry ------------------------
EXTENDS Naturals, Sequences
CONSTANT OmitAttributeSort
VARIABLES catalog, cache
vars == <<catalog, cache>>
Conversions == 1..3
Values == 0..1
Attrs == 1..3

Raw(c,v) == CASE c = 1 -> <<1,2+v>>
               [] c = 2 -> <<2+v,1>>
               [] OTHER -> <<2+v>>
Select(s,a) == SelectSeq(s, LAMBDA element: element = a)
Canonical(s) == Select(s,1) \o Select(s,2) \o Select(s,3)
Bag(s) == [a \in Attrs |-> Len(Select(s,a))]
Init == /\ catalog = <<<<1,2>>>>
        /\ cache = [c \in Conversions |-> [v \in Values |-> 0]]

Resolve(c,v) ==
  /\ cache[c][v] = 0
  /\ LET attrs == IF OmitAttributeSort THEN Raw(c,v) ELSE Canonical(Raw(c,v))
         found == {i \in DOMAIN catalog : catalog[i] = attrs}
     IN IF found = {} THEN
          /\ catalog' = Append(catalog,attrs)
          /\ cache' = [cache EXCEPT ![c][v] = Len(catalog)+1]
        ELSE
          /\ \E i \in found : cache' = [cache EXCEPT ![c][v] = i]
          /\ UNCHANGED catalog

Next == (\E c \in Conversions, v \in Values : Resolve(c,v)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars

CacheAgrees == \A c \in Conversions, v \in Values :
  IF cache[c][v] = 0 THEN TRUE ELSE Bag(catalog[cache[c][v]]) = Bag(Raw(c,v))

UniqueResourceIds ==
  \A i,j \in DOMAIN catalog : Bag(catalog[i]) = Bag(catalog[j]) => i = j
SinkRemainsFirst == catalog[1] = <<1,2>>
=============================================================================
