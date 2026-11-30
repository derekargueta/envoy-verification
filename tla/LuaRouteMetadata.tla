-------------------------- MODULE LuaRouteMetadata --------------------------
EXTENDS TLC

CONSTANTS Configured, Legacy, Other, V1, V2, Missing, Default, ExplicitFallback
VARIABLES input, result

Namespaces == {Configured, Legacy, Other}
Values == {V1, V2, Missing}
Requests == Namespaces \cup {Default}

Lookup(route, metadata, request) ==
  IF ~route THEN Missing
  ELSE IF request = Default THEN
    IF metadata[Configured] # Missing THEN metadata[Configured]
    ELSE metadata[Legacy]
  ELSE IF ExplicitFallback /\ metadata[request] = Missing THEN metadata[Legacy]
  ELSE metadata[request]

Init ==
  /\ input = <<FALSE, [ns \in Namespaces |-> Missing], Default>>
  /\ result = Missing

Next ==
  \E route \in BOOLEAN, metadata \in [Namespaces -> Values], request \in Requests :
    /\ input' = <<route, metadata, request>>
    /\ result' = Lookup(route, metadata, request)

Spec == Init /\ [][Next]_<<input, result>>

NoRouteIsEmpty == ~input[1] => result = Missing

ExplicitNamespaceIsExact ==
  (input[1] /\ input[3] # Default) => result = input[2][input[3]]

ConfiguredNamespaceWins ==
  (input[1] /\ input[3] = Default /\ input[2][Configured] # Missing)
    => result = input[2][Configured]

DefaultFallsBack ==
  (input[1] /\ input[3] = Default /\ input[2][Configured] = Missing)
    => result = input[2][Legacy]
=============================================================================
