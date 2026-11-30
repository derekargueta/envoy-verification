--------------------------- MODULE LuaTimestamp ---------------------------
EXTENDS Integers, TLC
CONSTANT FloorMillis
VARIABLES ns, api, arg, result
vars == <<ns,api,arg,result>>
Times == {-1000001,-1000000,-999999,-1001,-1000,-999,-1,0,1,999,1000,1001,
           999999,1000000,1000001}
Args == {"default","millis","micros","invalid"}
Truncate(n,d) == IF n < 0 THEN -((-n) \div d) ELSE n \div d
Millis(n) == IF FloorMillis THEN n \div 1000000 ELSE Truncate(n,1000000)
Reply(n,kind,a) == CASE a = "default" \/ a = "millis" -> <<"ok",Millis(n)>>
                [] a = "micros" /\ kind = "string" -> <<"ok",Truncate(n,1000)>>
                [] OTHER -> <<"error",0>>
Init == /\ ns \in Times /\ arg \in Args /\ api \in {"string","number"} /\ result = Reply(ns,api,arg)
Spec == Init /\ [][UNCHANGED vars]_vars
ConsistentResolution ==
  arg \in {"default","millis"} => result = <<"ok",Truncate(Truncate(ns,1000),1000)>>
ValidMicros == (arg = "micros" /\ api = "string") => result = <<"ok",Truncate(ns,1000)>>
InvalidRejected == (arg = "invalid" \/ (arg = "micros" /\ api = "number")) => result[1] = "error"
=============================================================================
