"""Assess a fitted window observable against an adopted interval and width."""
from dataclasses import dataclass

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import closed_intervals, continuous_forward
from . import dissipative_window_mean as mean, finite_world_measurements as model


REQUEST = "scicert-dissipative-window-mean-request/2"
RESULT = "scicert-dissipative-window-mean-result/2"
RATE_REQUEST = "scicert-dissipative-window-mean-request/4"
RATE_RESULT = "scicert-dissipative-window-mean-result/4"
INTERVENTION_REQUEST = "scicert-dissipative-window-mean-request/6"
INTERVENTION_RESULT = "scicert-dissipative-window-mean-result/6"


@dataclass(frozen=True)
class CriterionProfile:
    request: str
    result: str
    base_request: str
    base_result: str
    quantity: str

    @property
    def unit_field(self):
        return "net_rate_unit" if self.quantity == "net_rate" else "unit"

    @property
    def fields(self):
        fields = ("model_digest", "target_id", "steps", "window")
        return (*fields, "intervention") if self.quantity == "intervention_effect" else fields


MEAN = CriterionProfile(REQUEST, RESULT, mean.REQUEST, mean.RESULT, "mean")
RATE = CriterionProfile(RATE_REQUEST, RATE_RESULT, mean.RATE_REQUEST, mean.RATE_RESULT, "net_rate")
INTERVENTION = CriterionProfile(INTERVENTION_REQUEST, INTERVENTION_RESULT,
                                mean.INTERVENTION_REQUEST, mean.INTERVENTION_RESULT, "intervention_effect")
_BY_REQUEST = {profile.request: profile for profile in (MEAN, RATE, INTERVENTION)}
BY_RESULT = {profile.result: profile for profile in (MEAN, RATE, INTERVENTION)}
REQUESTS = tuple(_BY_REQUEST)
RESULTS = tuple(BY_RESULT)


def base_request(profile, q, budget):
    return canonical({"format": profile.base_request, **{field: q[field] for field in profile.fields}}, budget.limits)


def read_criterion(q, budget):
    criterion = q.get("criterion") if type(q) is dict else None
    model._fields(criterion, ("unit", "acceptable", "maximum_width"))
    band = criterion["acceptable"]
    require(model._name(criterion["unit"]) and type(band) is list and len(band) == 2, "DISSIPATIVE_MEAN_CRITERION")
    low, high = (continuous_forward._number(value, budget) for value in band)
    width = continuous_forward._number(criterion["maximum_width"], budget)
    require(low <= high and width >= 0, "DISSIPATIVE_MEAN_CRITERION")
    return low, high, width


def _disjoint(components, lower, upper, budget):
    for left, right in components:
        budget.tick()
        if closed_intervals.endpoint(left) <= upper and lower <= closed_intervals.endpoint(right):
            return False
    return bool(components)


def _assess(finding, low, high, maximum_width, budget, *, profile=MEAN):
    if "diagnostic" in finding or finding["result_kind"] == "unresolved":
        return "unresolved", None
    if finding["conditioned_fit_status"] == "excluded":
        return "excluded", None
    if finding["conditioned_fit_status"] != "inhabited":
        return "unresolved", None
    observable = profile.quantity
    left, right = map(closed_intervals.endpoint, finding[f"assessable_conditioned_{observable}_hull"])
    if low <= left and right <= high and budget.fraction(right - left) <= maximum_width:
        return "established", None

    # Fitted world components are in canonical units; transport the closed acceptable interval once.
    _, scale, offset = unit(finding["target_coordinate"]["chart"], budget)
    if profile != MEAN:
        offset = 0
    lower, upper = (budget.fraction(budget.fraction(v * scale) + offset) for v in (low, high))
    for name, row in sorted(finding["worlds"].items()):
        budget.tick()
        if row["physical_fit_status"] == "attained" and _disjoint(row[f"conditioned_{observable}_intervals"], lower, upper, budget):
            return "witnessed-violation", name
    return "unresolved", None


def evaluate_source(value, store, request, *, budget=None, materials=None):
    from ..packages.measurement_inference import DISSIPATIVE_MEAN, check_arguments

    check_arguments(DISSIPATIVE_MEAN, value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "DISSIPATIVE_WINDOW_REQUEST")
    layer = {"format": RESULT, "request_sha256": raw_digest(request), "mean_request_sha256": None,
             "mean_finding_sha256": None, "criterion": None, "criterion_status": "unresolved",
             "criterion_witness_world": None}
    finding = {"model_digest": value["model_digest"], "target_id": value["target_id"], "unit": None,
               "fit_request_sha256": None, "fit_finding_sha256": None, "reading_error_bounds": None,
               "originals": [], "kernel_checked": False, "training_reward_eligible": False}
    try:
        q = decode(request, budget.limits)
        require(type(q) is dict and type(q.get("format")) is str and q["format"] in _BY_REQUEST,
                "DISSIPATIVE_WINDOW_REQUEST")
        profile = _BY_REQUEST[q["format"]]
        model._fields(q, ("format", *profile.fields, "criterion"))
        require(all(q[k] == value[k] for k in ("model_digest", "target_id")), "DISSIPATIVE_WINDOW_REQUEST")
        layer.update(format=profile.result, criterion=q["criterion"])
        if profile == INTERVENTION:
            layer["intervention"] = q["intervention"]
        low, high, width = read_criterion(q, budget)
        mean_request = base_request(profile, q, budget)
        layer["mean_request_sha256"] = raw_digest(mean_request)
        finding = mean.evaluate_source(value, store, mean_request, budget=budget, materials=materials)
        if materials is not None:
            materials.update(mean_request=mean_request, mean_finding=finding)
        observed_unit = finding.get(profile.unit_field)
        if observed_unit is not None:
            require(q["criterion"]["unit"] == observed_unit, "DISSIPATIVE_MEAN_CRITERION_UNIT")
        layer["mean_finding_sha256"] = raw_digest(canonical(finding, budget.limits))
        layer["criterion_status"], layer["criterion_witness_world"] = _assess(finding, low, high, width, budget, profile=profile)
        report = {**finding, **layer}
        canonical(report, budget.limits)
        return report
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        # A limit in the criterion itself also withholds the numeric answers from this request.
        observable = BY_RESULT[layer["format"]].quantity
        unavailable = dict.fromkeys(
            field for quantity in dict.fromkeys(("mean", observable)) for field in (
                f"prior_{quantity}_intervals", f"conditioned_{quantity}_intervals", f"prior_{quantity}_hull",
                f"conditioned_{quantity}_hull", f"assessable_conditioned_{quantity}_hull"))
        return {**{k: v for k, v in finding.items() if k not in ("worlds", "calibration_chains")}, **layer, **unavailable,
                "status": error.status, "result_kind": "unresolved", "conditioned_fit_status": "unresolved",
                "criterion_status": "unresolved", "criterion_witness_world": None, "diagnostic": error.diagnostic()}
