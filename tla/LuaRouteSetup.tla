-------------------------- MODULE LuaRouteSetup --------------------------
EXTENDS TLC
CONSTANT StickyMissingRoute
VARIABLES cache, expected

NoRoute == <<"inherit","absent">>
Choices == {"inherit","disabled","namedHit","namedMiss","inline"}
Contexts == {"absent","empty","custom"}
Routes == Choices \X Contexts
Script(r) == CASE r[1] = "inherit" -> "globalScript"
               [] r[1] = "inline" -> "inlineScript"
               [] r[1] = "namedHit" -> "namedScript"
               [] OTHER -> "noScript"
Context(r) == IF r[2] = "absent" THEN "globalContext" ELSE r[2]

Init == /\ cache = NoRoute /\ expected = NoRoute
Resolve(r) == /\ cache' = IF StickyMissingRoute /\ r = NoRoute THEN cache ELSE r
              /\ expected' = r
Next == (\E r \in Routes : Resolve(r)) \/ UNCHANGED <<cache,expected>>
Spec == Init /\ [][Next]_<<cache,expected>>
CurrentSetup == <<Script(cache),Context(cache)>> = <<Script(expected),Context(expected)>>
=========================================================================
