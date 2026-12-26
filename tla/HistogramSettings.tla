------------------------- MODULE HistogramSettings -------------------------
EXTENDS Naturals, Sequences
CONSTANT StopAtMissingField
VARIABLES rules, buckets, bins
vars == <<rules, buckets, bins>>
RuleSet == BOOLEAN \X (0..2) \X (0..2)

RECURSIVE Select(_,_)
Select(rs, field) ==
  IF rs = <<>> THEN 0
  ELSE LET rule == Head(rs)
       IN IF rule[1] /\ (StopAtMissingField \/ rule[field] # 0)
          THEN rule[field]
          ELSE Select(Tail(rs), field)

Init == /\ rules = <<>> /\ buckets = 0 /\ bins = 0
AppendRule(r) ==
  /\ Len(rules) < 3 /\ rules' = Append(rules, r)
  /\ buckets' = Select(rules',2) /\ bins' = Select(rules',3)
Next == (\E r \in RuleSet : AppendRule(r)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars

Matches(field, i) == rules[i][1] /\ rules[i][field] # 0
Agrees(field, value) ==
  LET eligible == {i \in DOMAIN rules : Matches(field, i)}
  IN IF eligible = {} THEN value = 0
     ELSE \E i \in eligible : (\A j \in eligible : i <= j) /\ value = rules[i][field]
PerFieldPrecedence == Agrees(2,buckets) /\ Agrees(3,bins)
=============================================================================
