---- MODULE StatsdTags ----
EXTENDS Naturals, Sequences

CONSTANT KeepShadowedTag
VARIABLES fixed, metric, enabled, graphite, wire

Vars == <<fixed, metric, enabled, graphite, wire>>
F1 == <<"service", "global">>
F2 == <<"region", "west">>
M1 == <<"service", "local">>
M2 == <<"zone", "a">>
Inputs(a, b) == {<<>>, <<a>>, <<b>>, <<a, b>>, <<b, a>>}
Shadows(m, t) == \E i \in DOMAIN m : m[i][1] = t[1]

RECURSIVE JoinTags(_, _, _)
JoinTags(tags, assign, separator) ==
    IF Len(tags) = 0 THEN <<>>
    ELSE <<tags[1][1], assign, tags[1][2]>> \o
         (IF Len(tags) = 1 THEN <<>> ELSE <<separator>> \o JoinTags(Tail(tags), assign, separator))

Encode(f, m, on, g) ==
    LET tags == IF on THEN SelectSeq(f, LAMBDA t : KeepShadowedTag \/ ~Shadows(m, t)) \o m ELSE <<>>
        assign == IF g THEN "=" ELSE ":"
        separator == IF g THEN ";" ELSE ","
        start == IF g THEN ";" ELSE "|#"
        block == IF Len(tags) = 0 THEN <<>> ELSE <<start>> \o JoinTags(tags, assign, separator)
    IN IF g THEN <<"envoy.metric">> \o block \o <<":", "1|g">>
       ELSE <<"envoy.metric", ":", "1|g">> \o block

Init ==
    /\ fixed \in Inputs(F1, F2)
    /\ metric \in Inputs(M1, M2)
    /\ enabled \in BOOLEAN
    /\ graphite \in BOOLEAN
    /\ wire = Encode(fixed, metric, enabled, graphite)

Next ==
    /\ fixed' \in Inputs(F1, F2)
    /\ metric' \in Inputs(M1, M2)
    /\ enabled' \in BOOLEAN
    /\ graphite' \in BOOLEAN
    /\ wire' = Encode(fixed', metric', enabled', graphite')

Spec == Init /\ [][Next]_Vars
Has(text) == \E i \in DOMAIN wire : wire[i] = text
Membership ==
    /\ Has("global") = (enabled /\ (\E i \in DOMAIN fixed : fixed[i] = F1) /\
                                   (\A i \in DOMAIN metric : metric[i] # M1))
    /\ Has("west") = (enabled /\ (\E i \in DOMAIN fixed : fixed[i] = F2))
    /\ Has("local") = (enabled /\ (\E i \in DOMAIN metric : metric[i] = M1))
    /\ Has("a") = (enabled /\ (\E i \in DOMAIN metric : metric[i] = M2))

Placement ==
    IF ~enabled \/ (Len(fixed) = 0 /\ Len(metric) = 0) THEN
        wire = <<"envoy.metric", ":", "1|g">>
    ELSE IF graphite THEN wire[2] = ";" /\ wire[Len(wire)] = "1|g"
         ELSE wire[3] = "1|g" /\ wire[4] = "|#"
====
