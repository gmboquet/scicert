"""Prepare source-bound calibration and prediction composition."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .discrepancy_transfer import prepare_original_discrepancy_transfer
from .finite_calibration_prediction import AXES, COVARIANCE, EVENT_ROLES, REQUEST as FINITE_REQUEST, check_finite_joint_event
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .statistical_family_intake import check_dependent_risk_sources

REQUEST = "geolean-calibration-prediction-request/1"
REPORT = "geolean-calibration-prediction-result/1"
PROFILE = "calibration-prediction-composition/v1"
_PREFIX = "CALIBRATION_PREDICTION"
_IDENTITY = ("candidate", "protocol", "selection_rule", "joint_law")
_BLOCK = ("physical", "support", "bias_group")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _same(first, second, budget):
    return canonical(first, budget.limits) == canonical(second, budget.limits)


def _rows(value, budget, code):
    require(type(value) is list and len(value) <= budget.limits.objects, code)
    budget.tick(len(value))
    return value


def _time(value, code):
    require(type(value) is int and value >= 0, code)
    return value


def _block(record, material, budget, code):
    fields(record, (*_BLOCK, "dependence"), code)
    pins = [material(record[role]) for role in _BLOCK]
    return pins + [material(ref) for ref in _rows(record["dependence"], budget, code)]


def _study(selection, open_document, material, budget):
    code = _PREFIX + "_STUDY"
    fields(selection, ("study", "release"), code)
    study = fields(open_document(selection["study"]), ("format", "identity", "frozen_at", "calibration", "trials"), code)
    release = fields(open_document(selection["release"]), ("format", "identity", "study", "trials"), code)
    require(study["format"] == "geolean-calibration-prediction-composition/1"
            and release["format"] == "geolean-calibration-prediction-release/1", code)
    identity = fields(study["identity"], _IDENTITY, code)
    require(_same(release["identity"], identity, budget) and _same(release["study"], selection["study"], budget), code)
    for role in _IDENTITY:
        material(identity[role])
    frozen = _time(study["frozen_at"], code)
    calibration = _rows(study["calibration"], budget, code)
    selected = _rows(study["trials"], budget, code)
    released = _rows(release["trials"], budget, code)
    require(calibration and selected and len(selected) == len(released), code)
    fit, physical = set(), set()
    for row in calibration:
        fields(row, ("block", "measurement"), code)
        keys = _block(row["block"], material, budget, code)
        require(keys[0] not in physical, code)
        physical.add(keys[0])
        fit.update((*keys, material(row["measurement"])))

    forecasts, observations, metadata, released_physical = set(), set(), set(), set()
    readings = []
    for trial, result in zip(selected, released):
        fields(trial, ("block", "forecast"), code)
        fields(result, ("selected", "observation"), code)
        require(_same(trial, result["selected"], budget), code)
        keys = _block(trial["block"], material, budget, code)
        require(keys[0] not in released_physical, code)
        released_physical.add(keys[0])
        dates, pins = {}, {}
        payloads = []
        for role, source_index in (("forecast", trial["forecast"]), ("observation", result["observation"])):
            record = fields(open_document(source_index), ("format", "identity", "block", "available_at", "original"), code)
            require(record["format"] == f"geolean-calibration-prediction-{role}/1"
                    and _same(record["identity"], identity, budget)
                    and _same(record["block"], trial["block"], budget), code)
            dates[role] = _time(record["available_at"], code)
            pins[role] = (source_index["sha256"], material(record["original"]))
            payloads.append(record["original"])
        require(max(frozen, dates["forecast"]) < dates["observation"], _PREFIX + "_CHRONOLOGY")
        forecast_meta, forecast = pins["forecast"]
        observation_meta, observation = pins["observation"]
        require(observation_meta not in metadata and observation not in observations
                and len({forecast_meta, observation_meta, forecast, observation}) == 4, _PREFIX + "_PARTITION")
        require(fit.isdisjoint((*keys, forecast_meta, observation_meta, forecast, observation)), _PREFIX + "_PARTITION")
        metadata.update((forecast_meta, observation_meta))
        forecasts.add(forecast)
        observations.add(observation)
        readings.append(payloads)
    require(observations.isdisjoint(forecasts | metadata), _PREFIX + "_PARTITION")
    heldout = observations | {row["observation"]["sha256"] for row in released}
    design = {"fit": [row["measurement"] for row in calibration],
              "trial_blocks": [row["block"] for row in selected], "readings": readings}
    return identity, frozen, heldout, design


def _empirical(selection, law, open_document, material, budget):
    code = _PREFIX + "_EMPIRICAL"
    fields(selection, ("request", "report", "roles", "maximum_risk"), code)
    roles = fields(selection["roles"], EVENT_ROLES, code)
    request = fields(open_document(selection["request"]), ("format", "declaration"), code)
    require(request["format"] == "geolean-dependent-risk-request/1", code)
    declaration = request["declaration"]
    total, _, _ = check_dependent_risk_sources(declaration, material, budget)
    require(_same(declaration["law"], law, budget)
            and _same(declaration["uses"], [roles[role] for role in EVENT_ROLES], budget)
            and _q(declaration["maximum_risk"], budget) == _q(selection["maximum_risk"], budget), code)
    for row in declaration["marginals"]:
        require(row["event"]["sha256"] != row["warrant"]["sha256"], code)
    report = open_document(selection["report"])
    coverage = budget.fraction(1 - total)
    expected = {"format": "geolean-dependent-risk-report/1", "declaration": declaration,
                "report": {"failure_upper": format_q(total), "success_lower": format_q(coverage)}}
    require(_same(report, expected, budget), code)
    return coverage, declaration


def _variance(selection, study_pins, identity, frozen, open_document, budget):
    code = _PREFIX + "_COVARIANCE"
    fields(selection, ("basis", "report"), code)
    basis = fields(open_document(selection["basis"]),
                   ("format", "law", "selection_rule", "available_at", "covariance", "factors",
                    "calibration_loading", "prediction_loading"), code)
    require(basis["format"] == "geolean-calibration-prediction-covariance/1"
            and _same(basis["law"], identity["joint_law"], budget)
            and _same(basis["selection_rule"], identity["selection_rule"], budget)
            and _time(basis["available_at"], code) <= frozen, code)
    covariance = fields(basis["covariance"], COVARIANCE, code)
    gram = dict.fromkeys(COVARIANCE, Fraction())
    delta = budget.fraction(_q(basis["prediction_loading"], budget) - _q(basis["calibration_loading"], budget))
    variance = Fraction(0)
    for row in _rows(basis["factors"], budget, code):
        fields(row, ("weight", *AXES), code)
        weight = _q(row["weight"], budget)
        require(weight >= 0, code)
        components = [_q(row[axis], budget) for axis in AXES]
        for key, (left, right) in COVARIANCE.items():
            gram[key] = budget.fraction(gram[key] + weight * components[left] * components[right])
        bias, calibration, prediction = components
        contrast = budget.fraction(delta * bias - calibration + prediction)
        variance = budget.fraction(variance + weight * contrast ** 2)
    require(all(gram[key] == _q(covariance[key], budget) for key in gram), code)
    report = open_document(selection["report"])
    expected = {"format": "geolean-calibration-prediction-variance/1", **study_pins, "law": basis["law"],
                "basis": selection["basis"], "contrast_variance": format_q(variance)}
    require(_same(report, expected, budget), code)
    return variance, basis


def _physical(selection, candidate, radius, original, read, heldout, budget):
    code = _PREFIX + "_PHYSICAL"
    fields(selection, ("request", "report", "quantity", "target"), code)
    request_raw = original(selection["request"])
    report_raw = original(selection["report"])
    prepared = prepare_original_discrepancy_transfer(
        request_raw, report_raw, adopted_request_sha256=selection["request"]["sha256"],
        originals=read, restricted=heldout, budget=budget,
    )
    request = decode(request_raw, budget.limits)
    require(_same(request["candidate"], candidate, budget)
            and _same(request["quantity"], selection["quantity"], budget)
            and _same(request["target"], selection["target"], budget)
            and _q(prepared["outcome"]["upper"], budget) == radius, code)
    return prepared


def prepare_original_calibration_prediction(request_raw, report_raw, *, adopted_request_sha256, originals,
                                            restricted=(), budget=None):
    """Bind the released study, conditional coverage, covariance and physical bound."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_REQUEST"
    require(type(request_raw) is bytes and type(report_raw) is bytes, code)
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(request_pin == adopted_request_sha256, _PREFIX + "_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    require(not blocked.intersection((request_pin, report_pin)), _PREFIX + "_RESTRICTED")
    read = original_reader(originals, blocked | {request_pin, report_pin}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    def open_document(reference):
        return decode(read(material(reference), limits.bytes), limits)

    request = decode(request_raw, limits)
    require(type(request) is dict and request.get("format") in (REQUEST, FINITE_REQUEST), code)
    finite = request["format"] == FINITE_REQUEST
    names = ("format", "study", "empirical", "physical", "covariance", "budget", "maximum_error", "minimum_coverage")
    fields(request, (*names, "compatible_atom") if finite else names, code)
    radii = fields(request["budget"], ("calibration", "contrast", "physical"), code)
    bounds = {role: _q(value, budget) for role, value in radii.items()}
    maximum, minimum = _q(request["maximum_error"], budget), _q(request["minimum_coverage"], budget)
    require(all(value >= 0 for value in bounds.values()) and maximum >= 0 and 0 <= minimum <= 1, code)
    identity, frozen, heldout, design = _study(request["study"], open_document, material, budget)

    def independent(reference):
        pin = material(reference)
        require(pin not in heldout, _PREFIX + "_HELDOUT_LEAKAGE")
        return pin

    def independent_original(reference):
        return read(independent(reference), limits.bytes)

    def independent_document(reference):
        return decode(independent_original(reference), limits)

    coverage, declaration = _empirical(request["empirical"], identity["joint_law"], independent_document, independent, budget)
    variance, basis = _variance(request["covariance"], request["study"], identity, frozen, independent_document, budget)
    physical = _physical(request["physical"], identity["candidate"], bounds["physical"],
                         independent_original, read, heldout, budget)
    upper = budget.fraction(sum(bounds.values()))
    compatible_success = True
    world = None
    if finite:
        measurement, world = check_finite_joint_event(
            request["compatible_atom"], identity=identity, frozen=frozen, design=design, basis=basis,
            declaration=declaration, physical_unit=request["physical"]["quantity"]["unit"],
            bounds=bounds, document=open_document, independent_document=independent_document, budget=budget,
        )
        upper = budget.fraction(upper + measurement)
        compatible_success = world["compatible_atom_in_joint_success_event"]
    expected = {
        "format": REPORT, "request": {"sha256": request_pin, "bytes": len(request_raw)},
        "upper": format_q(upper), "coverage": format_q(coverage), "contrast_variance": format_q(variance),
        "conditional": "within-requirements" if compatible_success and upper <= maximum and minimum <= coverage else "unresolved",
    }
    require(_same(decode(report_raw, limits), expected, budget), _PREFIX + "_REPORT")
    return {
        "format": "scicert-calibration-prediction-preparation/1",
        "status": "OPEN",
        "request_sha256": request_pin, "report_sha256": report_pin, "outcome": expected,
        "study": request["study"], "budget": radii, "physical_projection": physical["outcome"],
        **({"finite_joint_event": world} if finite else {}),
        "native_kernel_checked": False, "empirical_qualification_established": False,
    }
