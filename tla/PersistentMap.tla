--------------------------- MODULE PersistentMap ---------------------------
EXTENDS Naturals, FiniteSets
CONSTANT ReplaceDuplicate
VARIABLES root, pages, size, reference
vars == <<root, pages, size, reference>>
Slots == {1,2}
Pages == {1,2,3}
Keys == {"x","y"}
Values == {1,2}
Empty == [k \in Keys |-> 0]

Init == /\ root = [s \in Slots |-> 1]
        /\ pages = [p \in Pages |-> Empty]
        /\ size = [s \in Slots |-> 0]
        /\ reference = [s \in Slots |-> Empty]

Editable(s) ==
  LET p == root[s]
  IN IF \E other \in Slots \ {s} : root[other] = p
     THEN Pages \ {root[i] : i \in Slots}
     ELSE {p}

Copy(from,to) ==
  /\ root' = [root EXCEPT ![to] = root[from]]
  /\ size' = [size EXCEPT ![to] = size[from]]
  /\ reference' = [reference EXCEPT ![to] = reference[from]]
  /\ UNCHANGED pages

Insert(s,k,v) ==
  LET absent == pages[root[s]][k] = 0
  IN /\ IF absent \/ ReplaceDuplicate THEN
          \E p \in Editable(s) :
            /\ root' = [root EXCEPT ![s] = p]
            /\ pages' = [pages EXCEPT ![p] = [pages[root[s]] EXCEPT ![k] = v]]
        ELSE UNCHANGED <<root,pages>>
     /\ size' = [size EXCEPT ![s] = IF absent THEN @ + 1 ELSE @]
     /\ reference' = IF reference[s][k] = 0 THEN [reference EXCEPT ![s][k] = v]
                     ELSE reference

Erase(s,k) ==
  /\ IF pages[root[s]][k] # 0 THEN
        \E p \in Editable(s) :
          /\ root' = [root EXCEPT ![s] = p]
          /\ pages' = [pages EXCEPT ![p] = [pages[root[s]] EXCEPT ![k] = 0]]
          /\ size' = [size EXCEPT ![s] = @ - 1]
      ELSE UNCHANGED <<root,pages,size>>
  /\ reference' = [reference EXCEPT ![s][k] = 0]

Next == (\E a,b \in Slots : Copy(a,b)) \/
        (\E s \in Slots, k \in Keys : Erase(s,k) \/ (\E v \in Values : Insert(s,k,v)))
Spec == Init /\ [][Next]_vars
LookupAgrees == \A s \in Slots : pages[root[s]] = reference[s]
SizeAgrees == \A s \in Slots : size[s] = Cardinality({k \in Keys : reference[s][k] # 0})
=============================================================================
