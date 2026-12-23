"""Finite histories conditional on a common dating offset and recovered taxa."""

from fractions import Fraction

from scicert.core.errors import VerificationError
from scicert.numerics.rational import format_q, rational


def _require(condition, reason):
    if not condition:
        raise ValueError("Fossil history: " + reason)


def _fields(x, names):
    _require(type(x) is dict and x.keys() == set(names.split()), "expected fields " + names)
    return x


def _names(values):
    return (type(values) is list and 0 < len(values) <= 32
            and all(type(v) is str and v.isascii() and v.isprintable()
                    and v.strip() == v and 0 < len(v) <= 80 for v in values)
            and len(set(values)) == len(values))


def _q(x):
    try:
        return rational(x, max_bits=32)
    except VerificationError as exc:
        raise ValueError("Fossil history: expected a reduced rational") from exc


def _mass(x):
    _require(max(x.numerator.bit_length(), x.denominator.bit_length()) <= 2048, "mass exceeds bit budget")
    return x


def _observation(row, operator, unit, depths, used):
    _fields(row, "id role horizon operator unit value tolerance")
    _require(_names([row["id"]]) and row["id"] not in used and row["role"] == "confirmation",
             "confirmation observations must be distinct from fitted ties and specimens")
    used.add(row["id"])
    _require(_names([row["horizon"]]) and row["horizon"] in depths and row["operator"] == operator
             and row["unit"] == unit, "unknown observation horizon, operator or unit")
    value, tolerance = _q(row["value"]), _q(row["tolerance"])
    _require(value >= 0 and tolerance >= 0, "invalid observation interval")
    return row["horizon"], value, tolerance


def _recovered(state, recovery):
    _fields(state, "temperature abundance")
    temperature, counts = _q(state["temperature"]), state["abundance"]
    _require(temperature > 0 and type(counts) is dict and counts.keys() == recovery.keys()
             and all(type(n) is int and 0 <= n <= 10**6 for n in counts.values()),
             "expected positive Kelvin temperature and complete nonnegative taxon counts")
    weights = {taxon: counts[taxon] * rate for taxon, rate in recovery.items()}
    total = sum(weights.values())
    _require(total > 0, "cannot condition on recovery with zero recovery probability")
    return temperature, {taxon: w / total for taxon, w in weights.items()}


def evaluate(inputs):
    """Compute exact posterior history masses, retaining all compatible alternatives."""
    _fields(inputs, "specimens preservation_operator shared_chronology history_model history_method "
            "dating_observation climate_observation assurance_plan protocol")
    protocol = _fields(inputs["protocol"], "intended_use preservation_errors joint_history_target "
                       "historical_assumptions competing_histories resource_limits")
    _require(inputs["history_method"] == "exact-conditional-history-mass"
             and inputs["preservation_operator"] == "identity-on-recovered-rows"
             and protocol["intended_use"] == "synthetic-method-check"
             and inputs["assurance_plan"] == {"claims": ["historical_support"], "scope": "conditional",
                                              "use": protocol["intended_use"]}, "unsupported method, operator or use")
    _require(protocol["historical_assumptions"] == {
        "offset": "independent-of-history",
        "sampling": "independent-recovered-draws-given-history-and-offset",
        "measurements": "closed-interval-events",
    }, "unsupported dependence assumptions")
    names = protocol["competing_histories"]
    model = _fields(inputs["history_model"], "origin age_unit temperature_unit years_per_m histories")
    histories = model["histories"]
    _require(_names(names) and len(names) >= 2 and type(histories) is dict and histories.keys() == set(names),
             "expected at least two histories and the complete declared alternatives")
    target = _fields(protocol["joint_history_target"], "history minimum_probability")
    threshold = _q(target["minimum_probability"])
    _require(target["history"] in names and 0 < threshold <= 1, "invalid history target")
    prior = {name: _q(_fields(histories[name], "prior states")["prior"]) for name in names}
    _require(min(prior.values()) > 0 and sum(prior.values()) == 1, "invalid prior")

    clock = _fields(inputs["shared_chronology"], "law unit fitted_ties probability")
    slope = _q(model["years_per_m"])
    _require(clock["law"] == "common-core-offset" and clock["unit"] == "yr"
             and model["origin"] == "1950-01-01" and model["age_unit"] == "yr_BP"
             and model["temperature_unit"] == "K" and slope > 0, "unsupported clock, units or age gradient")
    limit = _fields(protocol["resource_limits"], "max_history_offsets")["max_history_offsets"]
    law = clock["probability"]
    _require(type(limit) is int and type(law) is dict and 0 < len(law) * len(names) <= limit <= 64,
             "invalid or exceeded history-offset budget")
    offsets = {_q(key): _q(value) for key, value in law.items()}
    _require(min(offsets.values()) > 0 and sum(offsets.values()) == 1, "invalid scalar offset law")
    _require(_names(clock["fitted_ties"]), "missing or repeated calibration tie")
    used = set(clock["fitted_ties"])
    rates = _fields(protocol["preservation_errors"], "recovery_probability")["recovery_probability"]
    _require(type(rates) is dict and 1 <= len(rates) <= 16 and _names(list(rates)), "invalid taxon roster")
    recovery = {k: _q(v) for k, v in rates.items()}
    _require(all(0 <= v <= 1 for v in recovery.values()), "invalid recovery probability")

    rows = inputs["specimens"]
    _require(type(rows) is list and 1 <= len(rows) <= 32, "expected 1 to 32 recovered specimens")
    depths = {}
    for row in rows:
        _fields(row, "specimen horizon taxon depth")
        for key in ("specimen", "horizon", "taxon"):
            _require(_names([row[key]]), "invalid " + key)
        depth = _fields(row["depth"], "value unit")
        metres = _q(depth["value"])
        _require(row["specimen"] not in used and row["taxon"] in recovery and depth["unit"] == "m"
                 and metres >= 0 and depths.setdefault(row["horizon"], metres) == metres,
                 "duplicate specimen, unknown taxon or inconsistent depth")
        used.add(row["specimen"])
    date_h, date, date_tol = _observation(inputs["dating_observation"], "depositional-age", "yr_BP", depths, used)
    temp_h, temp, temp_tol = _observation(inputs["climate_observation"], "temperature", "K", depths, used)
    ages = {shift: {h: _mass(z * slope + shift) for h, z in depths.items()} for shift in offsets}
    required = {format_q(age) for by_horizon in ages.values() for age in by_horizon.values()}
    _require(all(age >= 0 for by_horizon in ages.values() for age in by_horizon.values()), "age before clock support")

    joint, weights = {}, {}
    for name in names:
        states = histories[name]["states"]
        _require(type(states) is dict and states.keys() == required, "history must span exactly the indexed ages")
        kernel = {age: _recovered(state, recovery) for age, state in states.items()}
        joint[name] = {}
        weights[name] = Fraction()
        for shift, by_horizon in ages.items():
            # Draw the offset once for the whole core. Condition on a recovered
            # specimen at each recorded depth, with taxon-specific selection.
            value = prior[name] * offsets[shift]
            temperature = kernel[format_q(by_horizon[temp_h])][0]
            if abs(by_horizon[date_h] - date) > date_tol or abs(temperature - temp) > temp_tol:
                value = Fraction()
            for row in rows:
                age = by_horizon[row["horizon"]]
                value = _mass(value * kernel[format_q(age)][1][row["taxon"]])
            weights[name] = _mass(weights[name] + value)
            joint[name][format_q(shift)] = format_q(value)

    normalizer = _mass(sum(weights.values()))
    posterior = {key: _mass(w / normalizer) for key, w in weights.items()} if normalizer else {}
    decision = "INCONCLUSIVE"
    if posterior:
        decision = "SUPPORTED" if posterior[target["history"]] >= threshold else "REFUTED"
    return {"historical_support": {
        "decision": decision,
        "evidence": {
            "ages_yr_bp": {format_q(s): {h: format_q(a) for h, a in by_h.items()} for s, by_h in ages.items()},
            "joint_mass": joint, "normalizer": format_q(normalizer),
            "conditional_probability": {key: format_q(p) for key, p in posterior.items()},
            "supported_histories": [key for key in names if weights[key]],
            "history": target["history"], "minimum_probability": format_q(threshold),
        },
        "assumptions": [
            "One age-depth slope and one random dating offset per core, independent of the history.",
            "Recovered taxa are conditionally independent draws weighted by abundance and recovery.",
            "Date and temperature data denote interval events on the same core chronology.",
        ],
        "limits": [
            "Synthetic evidence conditional on the supplied histories, priors, dating law and recovery rates.",
            "Empty joint support leaves the conditional probability undefined. No field validation.",
        ],
    }}
