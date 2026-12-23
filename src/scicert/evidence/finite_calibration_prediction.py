"""Check a finite joint law against the registered calibration and prediction study."""
from fractions import Fraction

from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields


REQUEST = "scicert-calibration-prediction-request/2"
LAW = "scicert-joint-calibration-prediction-law/1"
_PREFIX = "CALIBRATION_PREDICTION_JOINT"
EVENT_ROLES = ("calibration", "contrast", "eligibility")
AXES = ("bias", "calibration", "prediction")
COVARIANCE = {
    "bias": (0, 0), "calibration": (1, 1), "prediction": (2, 2),
    "bias_calibration": (0, 1), "bias_prediction": (0, 2), "calibration_prediction": (1, 2),
}


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _same(left, right, budget):
    return canonical(left, budget.limits) == canonical(right, budget.limits)


def _time(value, frozen, code):
    require(type(value) is int and 0 <= value <= frozen, code)


def _band(value, budget):
    code = _PREFIX + "_READING"
    fields(value, ("lower", "upper"), code)
    lower, upper = (_q(value[key], budget) for key in ("lower", "upper"))
    require(lower <= upper, code)
    return lower, upper


def _readings(design, unit, document, budget):
    code = _PREFIX + "_READING"

    def reading(reference, role, key):
        entry = fields(document(reference), ("format", "unit", key), code)
        require(entry["format"] == f"scicert-joint-calibration-{role}/1"
                and _same(entry["unit"], unit, budget), code)
        return entry[key]

    fit = [_band(reading(ref, "fit", "residual"), budget) for ref in design["fit"]]
    trials = []
    for forecast, observation in design["readings"]:
        prediction = _q(reading(forecast, "forecast", "prediction"), budget)
        measured = reading(observation, "held-out", "observed")
        trials.append((prediction, None if measured is None else _band(measured, budget)))
    return fit, trials


def _atoms(value, trials, budget):
    code = _PREFIX + "_LAW"
    require(type(value) is list and 0 < len(value) <= budget.limits.objects, code)
    atoms = {}
    total = Fraction()
    for row in value:
        budget.tick(len(trials))
        fields(row, ("id", "mass", *AXES, "reported"), code)
        name = row["id"]
        require(type(name) is str and name and name not in atoms, code)
        mass = _q(row["mass"], budget)
        reported = row["reported"]
        require(mass > 0 and type(reported) is list and len(reported) == len(trials)
                and all(type(flag) is bool for flag in reported), code)
        atoms[name] = (mass, tuple(_q(row[axis], budget) for axis in AXES), reported)
        total = budget.fraction(total + mass)
    require(total == 1, code)
    return atoms


def _check_covariance(atoms, basis, budget):
    code = _PREFIX + "_MOMENTS"
    means = [Fraction() for _ in AXES]
    second_moments = dict.fromkeys(COVARIANCE, Fraction())
    for mass, coordinates, _ in atoms.values():
        for i, coordinate in enumerate(coordinates):
            means[i] = budget.fraction(means[i] + mass * coordinate)
        for key, (i, j) in COVARIANCE.items():
            second_moments[key] = budget.fraction(second_moments[key] + mass * coordinates[i] * coordinates[j])
    for key, (i, j) in COVARIANCE.items():
        actual = budget.fraction(second_moments[key] - means[i] * means[j])
        require(actual == _q(basis["covariance"][key], budget), code, key)


def _check_risk(declaration, failures, atoms, frozen, document, budget):
    code = _PREFIX + "_RISK"
    events = {}
    for role, event in zip(EVENT_ROLES, declaration["uses"], strict=True):
        pin = event["sha256"]
        event_roles = events.setdefault(pin, [])
        require(not event_roles or failures[role] == failures[event_roles[0]], code, role)
        event_roles.append(role)
    union = set().union(*failures.values())
    union_mass = budget.fraction(sum(atoms[name][0] for name in union))
    for marginal in declaration["marginals"]:
        event = marginal["event"]
        roles = events[event["sha256"]]
        meaning = {"format": "scicert-joint-calibration-failure/1", "law": declaration["law"], "roles": roles}
        require(_same(document(event), meaning, budget), code)
        warrant = fields(document(marginal["warrant"]), ("format", "law", "event", "failure_upper", "available_at"), code)
        _time(warrant["available_at"], frozen, code)
        require(warrant["format"] == "scicert-joint-calibration-risk-warrant/1"
                and _same(warrant["law"], declaration["law"], budget) and _same(warrant["event"], event, budget), code)
        bound = _q(marginal["risk"], budget)
        actual = budget.fraction(sum(atoms[name][0] for name in failures[roles[0]]))
        require(actual <= bound == _q(warrant["failure_upper"], budget), code, roles[0])
    return union_mass, union


def check_finite_joint_event(witness, *, identity, frozen, design, basis, declaration, physical_unit,
                             bounds, document, independent_document, budget):
    """Check common-law failure events and an observationally compatible positive-mass atom."""
    code = _PREFIX + "_LAW"
    law = fields(independent_document(identity["joint_law"]), (
        "format", "candidate", "protocol", "selection_rule", "available_at", "unit",
        "fit", "trial_blocks", "measurement_radius", "atoms",
    ), code)
    require(law["format"] == LAW and all(_same(law[role], identity[role], budget)
            for role in ("candidate", "protocol", "selection_rule")), code)
    require(_same(law["unit"], physical_unit, budget) and _same(law["fit"], design["fit"], budget)
            and _same(law["trial_blocks"], design["trial_blocks"], budget), _PREFIX + "_DESIGN")
    _time(law["available_at"], frozen, code)
    measurement = _q(law["measurement_radius"], budget)
    require(measurement >= 0, code)
    fit, trials = _readings(design, law["unit"], document, budget)
    atoms = _atoms(law["atoms"], trials, budget)
    _check_covariance(atoms, basis, budget)

    calibration_loading = _q(basis["calibration_loading"], budget)
    delta = _q(basis["prediction_loading"], budget) - calibration_loading
    failures = {role: set() for role in EVENT_ROLES}
    compatible = set()
    padding = budget.fraction(bounds["physical"] + measurement)
    observed_pattern = [observed is not None for _, observed in trials]
    for name, (_, (bias, calibration, prediction), reported) in atoms.items():
        calibration_error = budget.fraction(calibration_loading * bias + calibration)
        contrast = budget.fraction(delta * bias - calibration + prediction)
        if abs(calibration_error) > bounds["calibration"]:
            failures["calibration"].add(name)
        if abs(contrast) > bounds["contrast"]:
            failures["contrast"].add(name)
        if not all(reported):
            failures["eligibility"].add(name)
        if (reported == observed_pattern and all(lo <= calibration_error <= hi for lo, hi in fit)
                and all(observed is None or observed[0] - forecast - padding <= contrast <= observed[1] - forecast + padding
                        for forecast, observed in trials)):
            compatible.add(name)
    require(type(witness) is str and witness in compatible, _PREFIX + "_NONVACUITY")
    union_mass, union = _check_risk(declaration, failures, atoms, frozen, independent_document, budget)
    return measurement, {
        "law_sha256": identity["joint_law"]["sha256"],
        "compatible_atom": witness, "compatible_atom_mass": format_q(atoms[witness][0]),
        "measurement_radius": format_q(measurement), "physical_radius": format_q(bounds["physical"]),
        "exact_failure_union_mass": format_q(union_mass), "all_trial_readings_present": all(observed_pattern),
        "compatible_atom_in_joint_success_event": witness not in union,
        "scope": "Conditional on the original enrolled finite law and the calibrated additive observation interpretation.",
    }
