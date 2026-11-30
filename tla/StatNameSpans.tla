------------------------- MODULE StatNameSpans -------------------------
EXTENDS Sequences, Naturals
CONSTANT SingleAsSymbol
VARIABLES original, pos, output, buffered
vars == <<original, pos, output, buffered>>
Alphabet == {"", "x"}
Symbol(x) == <<"symbol", <<x>>>>
Dynamic(xs) == <<"dynamic", xs>>
Components == {Symbol(x) : x \in Alphabet} \cup {Dynamic(<<x>>) : x \in Alphabet}
              \cup {Dynamic(<<x,y>>) : x \in Alphabet, y \in Alphabet}
RECURSIVE Flat(_), Bounds(_,_)
Flat(cs) == IF cs = <<>> THEN <<>> ELSE Head(cs)[2] \o Flat(Tail(cs))
Bounds(cs,i) ==
  IF cs = <<>> THEN {} ELSE
    LET c == Head(cs)
        n == Len(c[2])
        here == IF c[1] = "dynamic" THEN {<<i,i+n-1>>} ELSE {}
    IN here \cup Bounds(Tail(cs),i+n)

Init ==
  /\ original \in {<<>>} \cup {<<a>> : a \in Components} \cup
       {<<a,b>> : a \in Components, b \in Components} \cup
       {<<a,b,c>> : a \in Components, b \in Components, c \in Components}
  /\ pos = 1 /\ output = <<>> /\ buffered = <<>>

Read ==
  /\ pos <= Len(Flat(original))
  /\ LET token == Flat(original)[pos]
         bounds == Bounds(original,1)
         begins == \E s \in bounds : s[1] = pos
         ends == \E s \in bounds : s[2] = pos
         nextBuffer == Append(buffered, token)
     IN IF ends THEN
          /\ buffered' = <<>>
          /\ output' = Append(output, IF begins /\ SingleAsSymbol THEN Symbol(token)
                                       ELSE Dynamic(nextBuffer))
        ELSE IF begins \/ buffered # <<>> THEN
          /\ buffered' = nextBuffer /\ UNCHANGED output
        ELSE /\ UNCHANGED buffered /\ output' = Append(output,Symbol(token))
  /\ pos' = pos + 1 /\ UNCHANGED original

Spec == Init /\ [][Read]_vars
RoundTrip == pos > Len(Flat(original)) => (output = original /\ buffered = <<>>)
=========================================================================
