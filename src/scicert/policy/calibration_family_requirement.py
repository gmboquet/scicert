"""Assess an adopted target-event probability interval across a registered joint prior family."""
from collections.abc import Mapping
from dataclasses import dataclass
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.evidence import calibrated_originals, calibration_mixture_family, calibration_mixture_posterior as mixture
from scicert.evidence import continuous_history as history, finite_world_measurements as model
from scicert.numerics.closed_intervals import endpoint
from scicert.numerics.rational import rational
from .gates import gate


METHOD = "source-calibration-family-event/strict-lean/v1"
FORMAT = "scicert-calibration-family-use-criterion/1"
PROFILE = "measurement_inference.calibration_mixture_posterior"
METRIC = "joint-prior-family-target-event-probability/v1"
TARGET_FIELDS = {"claim", "intended_use", "protocol_digest", "target_id", "metric", "admissible_interval"}
_LIMITS = Limits(input_integer_bits=256, arithmetic_bits=8192)
_RESULT = "NUMERICAL_CRITERION_RESULT"
_FAMILY_NUMERIC = {"family_generators", "family_evidence", "conditional_family_bounds", "family_target_event_probability",
                   "family_calibration_probabilities", "family_world_probabilities", "family_joint_probabilities"}
_FAMILY_FIELDS = _FAMILY_NUMERIC | {"prior_family", "base_request_sha256", "base_finding_sha256", "family_status",
                                     "family_result_kind"}


def _pin(value):
    return type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def validate_target(target):
    require(type(target) is dict and target.keys() == TARGET_FIELDS, "NUMERICAL_CRITERION_FIELDS")
    require(all(_pin(target[k]) for k in ("claim", "intended_use", "protocol_digest")), "NUMERICAL_CRITERION_DIGEST")
    require(model._name(target["target_id"]), "NUMERICAL_CRITERION_LABEL")
    require(target["metric"] == METRIC, "NUMERICAL_CRITERION_METRIC")
    band = target["admissible_interval"]
    require(type(band) is list and len(band) == 2, "NUMERICAL_CRITERION_INTERVAL")
    lo, hi = (rational(v, _LIMITS.input_integer_bits) for v in band)
    require(0 <= lo <= hi <= 1, "NUMERICAL_CRITERION_INTERVAL")


@dataclass(frozen=True)
class Admission:
    request: dict
    registered: dict
    originals: list
    base_request_sha256: str
    identities: frozenset


def check_originals(request, originals, target):
    """Resolve the signed protocol, every wrapper, physical law, reading and curve before evaluating the fit."""
    validate_target(target)
    budget = Budget(_LIMITS)
    q = decode(request, _LIMITS)
    base_pin = raw_digest(calibration_mixture_family.base_request(q, budget))
    require(q["law"] == mixture.LAW and type(q["steps"]) is int and 1 <= q["steps"] <= 4096
            and all(q[k] == target[k] for k in ("protocol_digest", "target_id")), "NUMERICAL_CRITERION_REQUEST")
    model._fields(q["event"], ("lower", "upper"))
    model._interval([q["event"]["lower"], q["event"]["upper"]])
    require(isinstance(originals, Mapping), "NUMERICAL_CRITERION_ROSTER")
    reader = calibrated_originals.Originals(originals, request, budget, diagnostic="NUMERICAL_CRITERION")
    reader.roles[base_pin] = "request"
    registered = {}
    token = history._budget.set(budget)
    try:
        worlds, _ = mixture._register(q, reader, registered, budget)
    except (KeyError, TypeError, ValueError) as error:
        raise VerificationError("NUMERICAL_CRITERION_ORIGINAL") from error
    finally:
        history._budget.reset(token)
    mixture._priors(q["joint_priors"], registered["calibrations"], worlds, budget)
    require(reader.opened.keys() == originals.keys(), "NUMERICAL_CRITERION_ROSTER")
    return Admission(q, registered, sorted(reader.opened), base_pin, frozenset(reader.roles))


def bind_report(report, request, admission):
    q, originals, base_pin = admission.request, admission.originals, admission.base_request_sha256
    require(type(report) is dict and report.get("format") == mixture.FAMILY_RESULT
            and report.get("request_sha256") == raw_digest(request)
            and all(report.get(k) == q[k] for k in ("prior_family", "law", "protocol_digest", "target_id")), _RESULT)
    if "diagnostic" in report:
        opened = report.get("originals")
        require(report.get("base_request_sha256") in (None, base_pin) and type(opened) is list
                and all(_pin(pin) for pin in opened) and set(opened) <= set(originals), _RESULT)
        return
    require(report.get("base_request_sha256") == base_pin and report.get("originals") == originals
            and all(report.get(k) == v for k, v in admission.registered.items())
            and all(report.get(k) == q[k] for k in ("steps", "event", "withheld_channels")), _RESULT)
    posteriors = report.get("posteriors")
    require(type(posteriors) is dict and posteriors.keys() == q["joint_priors"].keys()
            and all(type(row) is dict and row.get("prior") == q["joint_priors"][k] for k, row in posteriors.items()), _RESULT)


def _band(value, *, probability):
    require(type(value) is list and len(value) == 2, _RESULT)
    lo, hi = map(endpoint, value)
    require(0 <= lo <= hi and (not probability or hi <= 1), _RESULT)
    return lo, hi


def classify(report, target):
    """Return the adopted verdict plus its first definite generator counterexample, when one exists."""
    if "diagnostic" in report:
        d = report["diagnostic"]
        require(type(d) is dict and type(d.get("code")) is str
                and (d.get("code") in RESOURCE_CODES and report.get("status") == "RESOURCE_LIMIT"
                or d.get("code") == "UNRESOLVED_OBLIGATION" and report.get("status") == "OPEN")
                and report.get("result_kind") == "unresolved" and report.get("family_status") == "positivity-unresolved"
                and all(report.get(k) is None for k in _FAMILY_NUMERIC), _RESULT)
        return "unresolved", None
    require(report.get("status") == "OPEN", _RESULT)
    base = {k: v for k, v in report.items() if k not in _FAMILY_FIELDS}
    base.update(format=mixture.RESULT, request_sha256=report.get("base_request_sha256"))
    require(_pin(base["request_sha256"]) and raw_digest(canonical(base, _LIMITS)) == report.get("base_finding_sha256"), _RESULT)
    generators, priors = report.get("family_generators"), report.get("posteriors")
    require(type(priors) is dict and type(generators) is dict and generators and generators.keys() == priors.keys(), _RESULT)
    lo, hi = map(rational, target["admissible_interval"])
    statuses, evidences, conditional, witness = set(), [], [], None
    for name, row in sorted(generators.items()):
        original = priors[name]
        require(type(row) is dict and type(original) is dict and row.get("evidence") == original.get("evidence")
                and row.get("status") == original.get("status"), _RESULT)
        low, high = _band(row.get("evidence"), probability=False)
        evidences.append((low, high))
        expected = "BOUNDED" if low > 0 else "ZERO_EVIDENCE" if high == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        require(row["status"] == expected, _RESULT)
        statuses.add(expected)
        if expected == "ZERO_EVIDENCE":
            require(row.get("target_event_probability") is None, _RESULT)
            continue
        probability = _band(row.get("target_event_probability"), probability=True)
        conditional.append(probability)
        if expected == "BOUNDED":
            require(row["target_event_probability"] == original.get("target_event_probability"), _RESULT)
            if witness is None and (probability[1] < lo or hi < probability[0]):
                witness = name
    if statuses == {"BOUNDED"}:
        status = "all-positive"
    elif statuses == {"ZERO_EVIDENCE"}:
        status = "zero-evidence"
    elif {"BOUNDED", "ZERO_EVIDENCE"} <= statuses:
        status = "partly-defined"
    else:
        status = "positivity-unresolved"
    require(report.get("family_status") == status and _band(report.get("family_evidence"), probability=False) ==
            (min(a for a, _ in evidences), max(b for _, b in evidences)), _RESULT)
    bounds = report.get("conditional_family_bounds")
    if conditional:
        hull = min(a for a, _ in conditional), max(b for _, b in conditional)
        require(type(bounds) is dict and _band(bounds.get("target_event_probability"), probability=True) == hull, _RESULT)
    else:
        require(bounds is None, _RESULT)
    family = report.get("family_target_event_probability")
    if "BOUNDED" in statuses:
        lower, upper = _band(family, probability=True)
        require((lower, upper) == hull, _RESULT)
        if status == "all-positive" and lo <= lower and upper <= hi:
            return "established", None
    else:
        require(family is None, _RESULT)
    return ("witnessed-violation", witness) if witness is not None else ("unresolved", None)


def decision(report, target):
    validate_target(target)
    require(type(report) is dict and report.get("format") == mixture.FAMILY_RESULT and _pin(report.get("request_sha256"))
            and report.get("prior_family") == mixture.PRIOR_FAMILY and report.get("law") == mixture.LAW
            and all(report.get(k) == target[k] for k in ("protocol_digest", "target_id")), "NUMERICAL_CRITERION_TARGET")
    status, witness = classify(report, target)
    decisions = {
        "established": ("SATISFIED", "Every registered convex prior has positive evidence and meets the adopted event-probability interval"),
        "witnessed-violation": ("VIOLATED", "A positive-evidence prior generator gives an event-probability bound wholly outside the adopted interval"),
        "unresolved": ("UNRESOLVED", "The registered prior family does not settle the adopted criterion"),
    }
    detail = {k: report.get(k) for k in ("family_status", "family_target_event_probability", "family_evidence",
                                           "base_request_sha256", "base_finding_sha256")}
    detail.update(criterion_status=status, admissible_interval=target["admissible_interval"], criterion_witness_generator=witness,
                  witness_event_probability=report["family_generators"][witness]["target_event_probability"] if witness else None)
    if "diagnostic" in report:
        detail["diagnostic"] = report["diagnostic"]
    return gate("candidate", *decisions[status]), detail


def dependencies(report):
    pins = {v for k in ("base_request_sha256", "base_finding_sha256") if _pin(v := report.get(k))}
    for row in report.get("child_findings", {}).values():
        pins.update(v for k in ("request_sha256", "finding_sha256") if _pin(v := row.get(k)))
    for pin, stages in report.get("calibration_chains", {}).items():
        pins.update((pin, *stages))
    return pins
