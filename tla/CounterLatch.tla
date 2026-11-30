-------------------------- MODULE CounterLatch --------------------------
EXTENDS Naturals
CONSTANTS Modulus, SplitLatch
VARIABLES value, issued, flight, pending, latched, snapshot
vars == <<value, issued, flight, pending, latched, snapshot>>
Idle == Modulus
Producers == {1, 2}
Init == /\ value = 0 /\ issued = 0 /\ pending = 0 /\ latched = 0
        /\ flight = [p \in Producers |-> 0] /\ snapshot = Idle

Begin(p,n) ==
  /\ flight[p] = 0
  /\ flight' = [flight EXCEPT ![p] = n]
  /\ issued' = (issued + n) % Modulus
  /\ value' = (value + n) % Modulus
  /\ UNCHANGED <<pending, latched, snapshot>>

Credit(p) ==
  /\ flight[p] # 0
  /\ pending' = (pending + flight[p]) % Modulus
  /\ flight' = [flight EXCEPT ![p] = 0]
  /\ UNCHANGED <<value, issued, latched, snapshot>>

Latch ==
  /\ ~SplitLatch
  /\ latched' = (latched + pending) % Modulus
  /\ pending' = 0
  /\ UNCHANGED <<value, issued, flight, snapshot>>

ReadLatch ==
  /\ SplitLatch /\ snapshot = Idle /\ snapshot' = pending
  /\ UNCHANGED <<value, issued, flight, pending, latched>>

ClearLatch ==
  /\ SplitLatch /\ snapshot # Idle
  /\ latched' = (latched + snapshot) % Modulus
  /\ pending' = 0 /\ snapshot' = Idle
  /\ UNCHANGED <<value, issued, flight>>

Reset == /\ value' = 0 /\ UNCHANGED <<issued, flight, pending, latched, snapshot>>

Next == (\E p \in Producers : Credit(p) \/ (\E n \in 1..2 : Begin(p,n)))
        \/ Latch \/ ReadLatch \/ ClearLatch \/ Reset
Spec == Init /\ [][Next]_vars
Conservation == issued = (latched + pending + flight[1] + flight[2]) % Modulus
=========================================================================
