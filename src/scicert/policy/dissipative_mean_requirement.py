"""Apply an adopted intended-use criterion to a fitted physical window observable."""
from collections.abc import Mapping
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import RESOURCE_CODES, require
from scicert.core.measures import unit
from scicert.evidence import calibrated_originals, dissipative_mean_criterion as criterion
from scicert.evidence import dissipative_window_mean as mean, finite_world_measurements as model
from scicert.numerics import closed_intervals, coupled_history, proxy_calibration
from scicert.numerics.rational import format_q, rational
from .gates import gate


METHOD = "source-dissipative-window-mean/v1"
FORMAT = "scicert-dissipative-mean-use-criterion/1"
NATIVE_METHOD = "source-dissipative-window-mean/strict-lean/v1"
NATIVE_FORMAT = "scicert-dissipative-mean-use-criterion/2"
RATE_METHOD = "source-dissipative-window-net-rate/v1"
RATE_FORMAT = "scicert-dissipative-net-rate-use-criterion/1"
RATE_NATIVE_METHOD = "source-dissipative-window-net-rate/strict-lean/v1"
RATE_NATIVE_FORMAT = "scicert-dissipative-net-rate-use-criterion/2"
INTERVENTION_METHOD = "source-dissipative-forcing-intervention/v1"
INTERVENTION_FORMAT = "scicert-dissipative-intervention-use-criterion/1"
INTERVENTION_NATIVE_METHOD = "source-dissipative-forcing-intervention/strict-lean/v1"
INTERVENTION_NATIVE_FORMAT = "scicert-dissipative-intervention-use-criterion/2"
FORMATS = {
    METHOD: FORMAT, NATIVE_METHOD: NATIVE_FORMAT, RATE_METHOD: RATE_FORMAT, RATE_NATIVE_METHOD: RATE_NATIVE_FORMAT,
    INTERVENTION_METHOD: INTERVENTION_FORMAT, INTERVENTION_NATIVE_METHOD: INTERVENTION_NATIVE_FORMAT,
}
METHODS = tuple(FORMATS)
NATIVE_METHODS = (NATIVE_METHOD, RATE_NATIVE_METHOD, INTERVENTION_NATIVE_METHOD)
PROFILE = "measurement_inference.dissipative_window_mean"
METRIC = "fitted-dissipative-state-window-mean/v1"
RATE_METRIC = "fitted-dissipative-state-window-net-rate/v1"
INTERVENTION_METRIC = "fitted-dissipative-window-forcing-effect/v1"
_CRITERIA_BY_METRIC = {METRIC: criterion.MEAN, RATE_METRIC: criterion.RATE, INTERVENTION_METRIC: criterion.INTERVENTION}
CRITERIA_BY_METHOD = {
    METHOD: criterion.MEAN, NATIVE_METHOD: criterion.MEAN,
    RATE_METHOD: criterion.RATE, RATE_NATIVE_METHOD: criterion.RATE,
    INTERVENTION_METHOD: criterion.INTERVENTION, INTERVENTION_NATIVE_METHOD: criterion.INTERVENTION,
}
TARGET_FIELDS = {"claim", "intended_use", "model_digest", "target", "unit", "window", "time_unit", "time_datum",
                 "metric", "admissible_interval", "maximum_width"}
_LIMITS = Limits(input_integer_bits=256, arithmetic_bits=8192)
_RESULT = "NUMERICAL_CRITERION_RESULT"
_PINS = ("mean_request_sha256", "mean_finding_sha256", "fit_request_sha256", "fit_finding_sha256")


def _pin(value):
    return type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def _criterion(target):
    return {"unit": target["unit"], "acceptable": target["admissible_interval"], "maximum_width": target["maximum_width"]}


def _window(target):
    return {"lower": target["window"][0], "upper": target["window"][1],
            "time_unit": target["time_unit"], "time_datum": target["time_datum"]}


def validate_target(target, *, method=None):
    require(type(target) is dict and type(target.get("metric")) is str, "NUMERICAL_CRITERION_FIELDS")
    profile = _CRITERIA_BY_METRIC.get(target["metric"])
    require(profile is not None and (method is None or profile == CRITERIA_BY_METHOD.get(method)),
            "NUMERICAL_CRITERION_METRIC")
    fields = TARGET_FIELDS | {"intervention"} if profile == criterion.INTERVENTION else TARGET_FIELDS
    require(target.keys() == fields, "NUMERICAL_CRITERION_FIELDS")
    require(all(_pin(target[k]) for k in ("claim", "intended_use", "model_digest", "time_datum")),
            "NUMERICAL_CRITERION_DIGEST")
    require(model._name(target["target"]) and model._name(target["unit"]), "NUMERICAL_CRITERION_LABEL")
    require(target["time_unit"] == "s", "NUMERICAL_CRITERION_METRIC")
    require(type(target["window"]) is list and len(target["window"]) == 2, "NUMERICAL_CRITERION_INTERVAL")
    lo, hi = (rational(v, _LIMITS.input_integer_bits) for v in target["window"])
    require(lo < hi, "NUMERICAL_CRITERION_INTERVAL")
    budget = Budget(_LIMITS)
    if profile == criterion.INTERVENTION:
        start, _, _ = mean.reduction.read_intervention(target["intervention"], budget)
        require(start <= lo, "DISSIPATIVE_INTERVENTION_TIME")
    criterion.read_criterion({"criterion": _criterion(target)}, budget)
    return profile


def check_originals(request, originals, target):
    """Bind the signed target to the original request and the complete physical study roster."""
    profile = validate_target(target)
    budget = Budget(_LIMITS)
    q = decode(request, _LIMITS)
    fields = {"format", *profile.fields, "criterion"}
    require(type(q) is dict and q.keys() == fields and q["format"] == profile.request and
            q["target_id"] == target["target"] and q["model_digest"] == target["model_digest"] and
            q["criterion"] == _criterion(target) and q["window"] == _window(target) and
            type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "NUMERICAL_CRITERION_REQUEST")
    switch = None
    if profile == criterion.INTERVENTION:
        require(q["intervention"] == target["intervention"], "NUMERICAL_CRITERION_INTERVENTION")
        switch, _, stop = mean.reduction.read_intervention(target["intervention"], budget)
    require(isinstance(originals, Mapping), "NUMERICAL_CRITERION_ROSTER")
    reader = calibrated_originals.Originals(originals, request, budget, diagnostic="NUMERICAL_CRITERION")
    _, ref, _, _, _, _, curves = calibrated_originals.read_physical(q, reader, budget)
    require(reader.opened.keys() == originals.keys(), "NUMERICAL_CRITERION_ROSTER")
    probe = ref["probes"]["target"]
    state_unit = ref["target_coordinate"]["display_unit"]
    expected_unit = f"{state_unit}/s" if profile == criterion.RATE else state_unit
    require(type(probe) is dict and probe.get("time_datum") == target["time_datum"] and
            expected_unit == target["unit"], "NUMERICAL_CRITERION_TARGET")
    laws = (coupled_history.DISSIPATIVE_FORMAT,) if profile == criterion.MEAN else mean.reduction.LAW_FORMATS
    for pin in {entry["dynamics"] for entry in ref["worlds"].values()}:
        law = reader.documents[pin]
        require(type(law) is dict and law.get("format") in laws and
                law.get("time_datum") == target["time_datum"] and law.get("time_unit") == "s",
                "NUMERICAL_CRITERION_ORIGINAL")
        if switch is not None:
            start = rational(law.get("start"), _LIMITS.input_integer_bits)
            finish = rational(law.get("end"), _LIMITS.input_integer_bits)
            states = law.get("states")
            require(start <= switch and (stop is None or stop <= finish) and
                    type(states) is dict and target["intervention"]["state"] in states,
                    "NUMERICAL_CRITERION_INTERVENTION")
    require(all(type(doc) is dict and doc.get("format") in proxy_calibration.FORMATS for _, doc in curves.values()),
            "NUMERICAL_CRITERION_ORIGINAL")


def _check_mean(report, budget, profile):
    quantity = profile.quantity
    steps = report.get("steps")
    require(type(steps) is int and 1 <= steps <= 4096 and all(_pin(report.get(k)) for k in _PINS)
            and all(key in report for key in profile.fields), _RESULT)
    require(report["mean_request_sha256"] == raw_digest(criterion.base_request(profile, report, budget)) and
            report["fit_request_sha256"] == raw_digest(mean.fit_request(report, steps, budget)), _RESULT)
    layer = {"criterion", "criterion_status", "criterion_witness_world", "mean_request_sha256", "mean_finding_sha256"}
    base = {k: v for k, v in report.items() if k not in layer}
    base.update(format=profile.base_result, request_sha256=report["mean_request_sha256"])
    require(raw_digest(canonical(base, _LIMITS)) == report["mean_finding_sha256"], _RESULT)

    coordinate = report.get("target_coordinate")
    require(type(coordinate) is dict and coordinate.get("display_unit") == report["unit"], _RESULT)
    _, scale, offset = unit(coordinate.get("chart"), budget)
    if profile == criterion.RATE:
        require(report.get("net_rate_unit") == f"{report['unit']}/s", _RESULT)
    if profile != criterion.MEAN:
        offset = 0
    worlds = report.get("worlds")
    model._inventory(worlds, 2)
    components = []
    inhabited = False
    for row in worlds.values():
        budget.tick()
        require(type(row) is dict, _RESULT)
        pieces = closed_intervals.components(row.get(f"conditioned_{quantity}_intervals"))
        status = row.get("physical_fit_status")
        require(status in (("attained", "unresolved") if pieces else
                           ("excluded", "individually-attainable-jointly-incompatible")), _RESULT)
        components.extend(pieces)
        inhabited |= status == "attained"
    fitted = closed_intervals.union(components)
    hull = mean._display_hull(fitted, scale, offset, budget)
    require(closed_intervals.components(report.get(f"conditioned_{quantity}_intervals")) == fitted and
            report.get(f"conditioned_{quantity}_hull") == hull and
            report.get(f"assessable_conditioned_{quantity}_hull") == (hull if inhabited else None) and
            report.get("conditioned_fit_status") == ("inhabited" if inhabited else "unresolved" if fitted else "excluded") and
            report["result_kind"] == ("outer-enclosure" if fitted else "empty-world-class"), _RESULT)
    if hull is None:
        return None
    lo, hi = map(closed_intervals.endpoint, hull)
    return format_q(budget.fraction(hi - lo))


def decision(report, target):
    profile = validate_target(target)
    quantity = profile.quantity
    require(type(report) is dict and report.get("format") == profile.result and
            _pin(report.get("request_sha256")), _RESULT)
    diagnosed = "diagnostic" in report
    adopted = _criterion(target)
    expected = {"model_digest": target["model_digest"], "target_id": target["target"], profile.unit_field: target["unit"],
                "window": _window(target), "criterion": adopted}
    if profile == criterion.INTERVENTION:
        expected["intervention"] = target["intervention"]
    for key, value in expected.items():
        require((diagnosed and report.get(key) is None) or report.get(key) == value, "NUMERICAL_CRITERION_TARGET")
    if diagnosed:
        diagnostic = report["diagnostic"]
        require(type(diagnostic) is dict and type(diagnostic.get("code")) is str, _RESULT)
        code = diagnostic["code"]
        require((code in RESOURCE_CODES and report.get("status") == "RESOURCE_LIMIT" or
                 code == "UNRESOLVED_OBLIGATION" and report.get("status") == "OPEN") and
                report.get("result_kind") == report.get("conditioned_fit_status") == "unresolved" and
                all(report.get(k) is None for k in (f"conditioned_{quantity}_intervals", f"conditioned_{quantity}_hull",
                                                     f"assessable_conditioned_{quantity}_hull")), _RESULT)
        status, witness, width = "unresolved", None, None
    else:
        require(report.get("status") == "OPEN" and report.get("result_kind") in ("outer-enclosure", "empty-world-class"), _RESULT)
        budget = Budget(_LIMITS)
        width = _check_mean(report, budget, profile)
        thresholds = criterion.read_criterion({"criterion": adopted}, budget)
        status, witness = criterion._assess(report, *thresholds, budget, profile=profile)
    require(report.get("criterion_status") == status and "criterion_witness_world" in report and
            report["criterion_witness_world"] == witness, _RESULT)
    label = quantity.replace("_", " ")
    states = {
        "established": ("SATISFIED", f"An inhabited fitted class has a {label} enclosure within both adopted limits"),
        "witnessed-violation": ("VIOLATED", f"An attained world's fitted {label} components all lie outside the adopted interval"),
        "excluded": ("UNRESOLVED", "The compatible physical class is empty"),
        "unresolved": ("UNRESOLVED", f"The fitted histories do not settle the adopted {label} criterion"),
    }
    details = {k: report.get(k) for k in (*_PINS, "conditioned_fit_status", f"conditioned_{quantity}_hull")}
    details.update(requested_criterion=adopted, criterion_status=status, criterion_witness_world=witness, enclosure_width=width)
    if profile == criterion.INTERVENTION:
        details["requested_intervention"] = target["intervention"]
    if diagnosed:
        details["diagnostic"] = report["diagnostic"]
    return gate("candidate", *states[status]), details
