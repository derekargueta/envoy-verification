---- MODULE LeastRequestWeightFloor ----
EXTENDS Naturals

CONSTANT ReturnZeroWeight
VARIABLES configured, divisor, slowNumerator, raw, effective
Vars == <<configured, divisor, slowNumerator, raw, effective>>
Scale == 8
MinWeight == 1
DeadlineUnits == 16
MaxPicks == 7

Adjusted(weight, discount, slow) == (weight * Scale * slow) \div (discount * Scale)
Weight(candidate) == IF ReturnZeroWeight THEN candidate
                     ELSE IF candidate < MinWeight THEN MinWeight ELSE candidate

Init ==
    /\ configured \in 1..4
    /\ divisor \in 1..32
    /\ slowNumerator \in 1..Scale
    /\ raw = Adjusted(configured, divisor, slowNumerator)
    /\ effective = Weight(raw)

Spec == Init /\ [][UNCHANGED Vars]_Vars

Positive == effective > 0
KeepsRepresentable == raw >= MinWeight => effective = raw
KeepsLoadPenaltyMonotone ==
    \A larger \in divisor..32 : Weight(Adjusted(configured, larger, slowNumerator)) <= effective
DeadlineBudget ==
    effective > 0 => MaxPicks * (DeadlineUnits \div effective) <= (MaxPicks * DeadlineUnits)
====
