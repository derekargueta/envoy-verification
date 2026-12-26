----------------------- MODULE CustomStatNamespace -----------------------
EXTENDS Naturals, Sequences
CONSTANT StripLast
VARIABLES registered, name, result
vars == <<registered, name, result>>
Parts == {"app", "app2", "", "metric"}
Names == {<<a>> : a \in Parts} \cup {<<a,b>> : a \in Parts, b \in Parts}
         \cup {<<a,b,c>> : a \in Parts, b \in Parts, c \in Parts}

Strip(r, s) ==
  LET index == IF StripLast THEN Len(s)-1 ELSE 1
  IN IF Len(s) < 2 THEN <<"missing", <<>>>>
     ELSE IF s[index] \in r
     THEN <<"found", SubSeq(s, index+1, Len(s))>> ELSE <<"missing", <<>>>>

Init == /\ registered = {} /\ name = <<"metric">> /\ result = Strip(registered,name)
Register(p) == /\ registered' = registered \cup {p}
               /\ result' = Strip(registered',name) /\ UNCHANGED name
Lookup(s) == /\ name' = s /\ result' = Strip(registered,s) /\ UNCHANGED registered
Next == (\E p \in Parts : Register(p)) \/ (\E s \in Names : Lookup(s))
Spec == Init /\ [][Next]_vars

OnlyFirstComponent ==
  IF Len(name) >= 2 /\ Head(name) \in registered
  THEN result[1] = "found" /\ name = <<Head(name)>> \o result[2]
  ELSE result[1] = "missing"
=========================================================================
