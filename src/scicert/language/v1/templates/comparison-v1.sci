language "1.0";
module science.comparison version "1";
import science.scores version "1" as scores;

# Divide both residual and nonnegative observation radius by the same
# positive tolerance in the study, before converting to rationals.
# The favorable endpoint is signed, only for comparison to +1.
fn endpoint(delta: Rational, radius: Rational, worst: Bool) -> Rational {
    return scores.magnitude(delta)+(if worst then radius else -radius);
}

record Decision {
    gap: String;
    excluded: Bool;
    supported: Bool;
}
# Require the common-support guard and physical closure of both arms.
# "Possible" means no channel individually rules out the prediction.
# A simultaneous fit can still fail under correlated measurement errors.
fn decide(closed: Bool, current_all: Bool, current_possible: Bool, prior_possible: Bool) -> Decision {
    if not closed { return Decision("Repair both budget checks before interpreting measurements.",false,false); }
    if current_all and not current_possible { return Decision("Inconsistent error endpoints.",false,false); }
    if not current_possible { return Decision("",true,false); }
    if prior_possible { return Decision("Neither arm is excluded on individual channel bounds.",false,false); }
    if not current_all { return Decision("The control is excluded but the proposed response crosses tolerance.",false,false); }
    return Decision("",false,true);
}
