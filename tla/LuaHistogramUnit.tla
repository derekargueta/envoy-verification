-------------------------- MODULE LuaHistogramUnit --------------------------
EXTENDS TLC

CONSTANTS WrongDefault
VARIABLES input, result

Omitted == "<omitted>"
Rejected == "<rejected>"
Alias == "ms"
Canonical ==
  {"milliseconds", "microseconds", "nanoseconds", "bytes", "unspecified"}
Inputs == Canonical \cup {Omitted, Alias, "", "MS", "seconds", " ms"}

Parse(arg) ==
  CASE arg = Omitted -> IF WrongDefault THEN "milliseconds" ELSE "unspecified"
    [] arg = Alias -> "milliseconds"
    [] arg \in Canonical -> arg
    [] OTHER -> Rejected

Init == /\ input = "unspecified"
        /\ result = "unspecified"

Next ==
  \E arg \in Inputs :
    /\ input' = arg
    /\ result' = Parse(arg)

Spec == Init /\ [][Next]_<<input, result>>

OmittedUsesUnspecified == input = Omitted => result = "unspecified"
MillisecondsAlias == input = "ms" => result = "milliseconds"
CanonicalNameIsPreserved == input \in Canonical => result = input
UnknownIsRejected == input \notin Canonical \cup {Omitted, Alias} => result = Rejected
=============================================================================
