language "1.0";
module templates.flood_warning version "1";

# GC040 historical policy. Rain after direct runoff, before the soil split.
# Use only weather and opening states available by issue minus the reserve.
input remaining_rain: Quantity<"m/s">;
input saturation: Rational;
input issue_time: Quantity<"s">;
input latest_receipt: Quantity<"s">;
input policy_probability: Rational;

question flood_warning {
    unknown first_crossing_lower: Quantity<"s">;
    unknown probability_lower, probability_upper: Rational;
    assume basin = remaining_rain >= 0[m/s] and saturation >= 0 and saturation <= 1;
    constraint timely = latest_receipt + 900[s] <= issue_time;
    constraint probability = 0 <= probability_lower and probability_lower <= probability_upper
        and probability_upper <= 1 and 0 < policy_probability and policy_probability <= 1;
    alternative linear = remaining_rain * (1 - saturation);
    alternative quadratic = linear * (1 - saturation);
    decision useful_warning = basin and timely and probability and probability_lower >= policy_probability
        and first_crossing_lower >= issue_time + 3600[s];

    # Routing from these partitions to a joint crossing distribution is open.
    # Leave the complete held gauge and quiet-deadline ledger outside prediction.
    distinguish soil_split between linear, quadratic;
    evidence lead via deduction given timely = first_crossing_lower >= issue_time + 3600[s];
}
