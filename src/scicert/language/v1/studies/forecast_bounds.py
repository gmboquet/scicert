"""Discharge uncertainty and conditional continuous contacts from six hourly means."""
from fractions import Fraction as Q

from scicert.numerics.lipschitz_attainment import threshold_study

from ..physical_source import _text
from ..types import unit_info
from . import forecast_calibration
from .balance import require, wire
from .experiment import fields
from .inverse import number

TERMS = ("spatial", "boundary", "parameter_error", "closure", "instrument")
HOUR = 3600


def _limit(node, unit):
    if node.kind == "string":
        require(_text(node) == "open", "Supply a magnitude or declare an open term", node)
        return None
    value = number(node, unit_info(unit)[0])
    require(value >= 0, "An absolute allowance cannot be negative", node)
    return value


def policy(props, model, basins, cycles, originals, reserved, asset):
    if "flow_bounds" not in props:
        return None
    spec = fields(props["flow_bounds"], " ".join((*TERMS, "maximum_change", "calibration")))
    terms = {k: _limit(spec[k], "m^3/s") for k in TERMS}
    rate = _limit(spec["maximum_change"], "m^3/s^2")
    calibration = forecast_calibration.load(spec["calibration"], model, props, basins, cycles, originals,
                                            reserved, asset)
    return {"unit": "m^3/s", "allowances": terms, "maximum_change_m3_s2": rate,
            "simultaneous_support": "opening_and_six_hourly_means_all_members",
            "assumption": "declared_absolute_output_perturbations_including_interactions",
            "open_terms": [key for key, value in terms.items() if value is None],
            "dependence": "joint_weather_member_fixed_across_hours_arbitrary_within_member",
            "calibration": calibration, "empirically_qualified": False}


def _wire(x):
    return wire(x) if x is not None else None


def _contacts(opening, initial_error, means, rate, threshold):
    if rate is None:
        return {"status": "OPEN_INSTANTANEOUS_RATE"}
    # For L-Lipschitz q on [a,b], |q(t)-mean| <= L*mean_s |t-s|.
    # For an hour the factor is 900 s at its midpoint and 1800 s at the end.
    times = [Q(0)]
    bands = [(max(Q(0), opening-initial_error), opening+initial_error)]
    for i, (lo, hi) in enumerate(means):
        times.append(Q(i*HOUR+1800))
        bands.append((max(Q(0), lo-900*rate), hi+900*rate))
    times.append(Q(len(means)*HOUR))
    bands.append((max(Q(0), means[-1][0]-1800*rate), means[-1][1]+1800*rate))
    study = threshold_study(tuple(times), tuple(bands), rate, (threshold, threshold))
    contacts = study.possible_contact_windows
    return {"status": study.first.status, "support": "instantaneous_from_mean_outer_bands_seconds_since_issue",
            "earliest_possible_s": _wire(study.first.earliest_possible),
            "latest_guaranteed_s": _wire(study.first.latest_guaranteed),
            "possible_contact_windows_s": None if contacts is None else [list(map(wire, w)) for w in contacts],
            "required_transitions": [{"direction": t.direction, "anchors_s": list(map(wire, t.anchors))}
                                     for t in study.guaranteed_transitions],
            "crossing_count": "OPEN", "strict_transversality": "OPEN",
            "scope": "necessary_outer_windows_only_for_a_signal_satisfying_every_mean_and_rate_premise"}


def contributions(area, errors, blocks, norms):
    opening = area * sum(errors.values(), Q(0)) / HOUR
    rain, pet, jumps = Q(0), Q(0), Q(0)
    result = []
    for block in blocks:
        for _ in range((block["end"]-block["start"]) // HOUR):
            rain += area * norms["precipitation"] * block["precipitation_error"]
            pet += area * norms["potential_evaporation"] * block["evaporation_error"]
            terms = {"initial": opening, "precipitation": rain, "potential_evaporation": pet}
            if "volume_errors" in block:
                terms["previous_impulses"] = jumps / HOUR
                jumps += sum(block["volume_errors"], Q(0))
            result.append(terms)
            if len(result) == 6:
                return result
    raise ValueError("Missing disturbance support")


def allowance(policy):
    if policy is None or policy["open_terms"]:
        return Q(0)
    return sum(policy["allowances"].values(), Q(0))


def discharge_enclosure(center, radius):
    """Enclose nonnegative discharge given an absolute error radius."""
    return max(Q(0), center - radius), center + radius


def member(policy, initial, initial_error, components, flows, numerical, threshold, *, rounding=None):
    terms = dict.fromkeys(TERMS) if policy is None else policy["allowances"]
    missing = [key for key in terms if terms[key] is None]
    rows, means = [], []
    for i, (flow, radius, parts) in enumerate(zip(flows, numerical, components, strict=True)):
        known = sum(parts.values(), Q(0)) + sum((q for q in terms.values() if q is not None), Q(0))
        band = discharge_enclosure(flow, radius + known)
        means.append(band)
        projection = Q(0) if rounding is None else rounding[i]["radius_m3_s"]
        change = Q(0) if rounding is None else rounding[i]["signed_water_change_m"]
        if not 0 <= projection <= radius:
            raise ValueError("Projection error must be contained in the numerical radius")
        rows.append({"support_s": [i*HOUR, (i+1)*HOUR],
                     "cumulative_projection_change_m": wire(change),
                     "absolute_m3_s": {k: _wire(q) for k, q in
                                        {**parts, **terms, "time_integration": radius-projection,
                                         "roundoff": projection}.items()},
                     "interval_m3_s": None if missing else list(map(wire, band)),
                     "signed_margin_m3_s": None if missing else [wire(v-threshold) for v in band]})
    contact = ({"status": "OPEN_PHYSICAL_ALLOWANCES"} if missing else
               _contacts(initial, initial_error, means, policy["maximum_change_m3_s2"], threshold))
    return {"opening_m3_s": wire(initial), "opening_radius_within_scope_m3_s": wire(initial_error),
            "hourly": rows, "unbounded_terms": missing, "instantaneous": contact,
            "scope": "conditional_on_simultaneous_perturbation_bounds", "dependence": "arbitrary_within_path"}
