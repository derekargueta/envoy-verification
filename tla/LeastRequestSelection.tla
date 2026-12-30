---- MODULE LeastRequestSelection ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANT KeepOldTieCount
VARIABLES loads, mode, sampled, candidate, ties
Vars == <<loads, mode, sampled, candidate, ties>>
Hosts == 1..3
None == 0
Full == "full"
Choices == "choices"

Init ==
    /\ loads \in [Hosts -> 0..3]
    /\ mode \in {Full, Choices}
    /\ sampled = <<>>
    /\ candidate = None
    /\ ties = 0

Visit(host, replaceTie) ==
    /\ Len(sampled) < 3
    /\ IF mode = Full THEN host = Len(sampled) + 1 ELSE TRUE
    /\ sampled' = Append(sampled, host)
    /\ IF candidate = None THEN
           /\ candidate' = host
           /\ ties' = 1
       ELSE IF loads[host] < loads[candidate] THEN
           /\ candidate' = host
           /\ ties' = IF KeepOldTieCount /\ mode = Full THEN ties ELSE 1
       ELSE IF loads[host] = loads[candidate] /\ mode = Full THEN
           /\ candidate' = IF replaceTie THEN host ELSE candidate
           /\ ties' = ties + 1
       ELSE
           /\ UNCHANGED <<candidate, ties>>
    /\ UNCHANGED <<loads, mode>>

Next == \E host \in Hosts, replaceTie \in BOOLEAN : Visit(host, replaceTie)
Spec == Init /\ [][Next]_Vars

CandidateIsMinimum ==
    Len(sampled) > 0 =>
        /\ \E i \in 1..Len(sampled) : sampled[i] = candidate
        /\ \A i \in 1..Len(sampled) : loads[candidate] <= loads[sampled[i]]
TieCountMatches ==
    mode = Full /\ Len(sampled) > 0 =>
        ties = Cardinality({i \in 1..Len(sampled) : loads[candidate] = loads[sampled[i]]})
FirstSampledMinimum ==
    mode = Choices /\ Len(sampled) > 0 =>
        \E i \in 1..Len(sampled) :
            /\ sampled[i] = candidate
            /\ \A j \in 1..(i - 1) : loads[sampled[j]] > loads[candidate]
====
