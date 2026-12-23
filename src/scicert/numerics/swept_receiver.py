"""Mean of a verified transient rectangular PDE field on a triangulated moving support.

The integral is with respect to dx dy dt. Each stage's uniform physical field
error bounds every tetrahedron clipped to that stage; integrating the positive
bound does not presume independence or cancellation across cells or times.
"""
from bisect import bisect_left, bisect_right
from collections.abc import Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from itertools import product

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.types import unit_type
from scicert.evidence.vector_observations import _digest, _fields, _label
from . import rectangular_coupling as rect
from .rational import format_q, rational
from .tetrahedral_moments import clipped_moments
from .unstructured_transfer import _partition

REQUEST = "scicert-swept-receiver-mean-request/1"
RESULT = "scicert-swept-receiver-mean-result/1"
FILES = ("model_digest", "data_digest", "trajectory_digest", "pde_request_digest", "receiver_grid_digest")
READING = ("field", "target", "unit", "window", "maximum_absolute_error")
AREA_TIME = (2, 0, 1, 0, 0, 0, 0)
ZERO = Fraction(0)


def _wire(number):
    try:
        return format_q(number)
    except ValueError as exc:
        raise VerificationError("STRING_LIMIT", "Exact result exceeds integer serialization capacity") from exc


@dataclass
class CellIntegral:
    area_time: Fraction = ZERO
    field_integral: Fraction = ZERO
    error_integral: Fraction = ZERO
    absolute_integral_upper: Fraction = ZERO
    stage_support: dict = field(default_factory=dict)

    def add(self, stage, measure, integral, radius, candidate_bounds, budget):
        low, high = candidate_bounds
        # A one-signed candidate has exact integral of its magnitude. For a
        # sign-changing candidate the Bernstein envelope includes both signs.
        magnitude = abs(integral) if low >= 0 or high <= 0 else measure * max(-low, high)
        error = budget.fraction(measure * radius)
        self.area_time = budget.fraction(self.area_time + measure)
        self.field_integral = budget.fraction(self.field_integral + integral)
        self.error_integral = budget.fraction(self.error_integral + error)
        self.absolute_integral_upper = budget.fraction(self.absolute_integral_upper + magnitude + error)
        self.stage_support[stage] = budget.fraction(self.stage_support.get(stage, ZERO) + measure)

    def report(self, stages, budget):
        report = {
            "area_time": _wire(self.area_time), "candidate_integral": _wire(self.field_integral),
            "integrated_error_upper": _wire(self.error_integral),
            "integral_lower": _wire(budget.fraction(self.field_integral - self.error_integral)),
            "integral_upper": _wire(budget.fraction(self.field_integral + self.error_integral)),
            "absolute_integral_upper": _wire(self.absolute_integral_upper),
            "stage_support": [{"interval": list(map(_wire, stages[i][:2])), "area_time": _wire(measure),
                               "field_error_upper": _wire(stages[i][2])}
                              for i, measure in sorted(self.stage_support.items())],
        }
        if not self.area_time:
            return {**report, "candidate": None, "absolute_error_upper": None, "lower": None, "upper": None}
        center = budget.fraction(self.field_integral / self.area_time)
        radius = budget.fraction(self.error_integral / self.area_time)
        return {**report, "candidate": _wire(center), "absolute_error_upper": _wire(radius),
                "lower": _wire(budget.fraction(center - radius)), "upper": _wire(budget.fraction(center + radius))}


def _indices(grid, low, high):
    return range(max(0, bisect_right(grid, low) - 1), min(len(grid) - 1, bisect_left(grid, high)))


def _integrate(receiver, mesh, domain, window, stages, budget):
    (xs, ys, times), patches = mesh
    cells = {name: CellIntegral() for name in receiver.volumes}
    envelopes = {}
    for element in receiver.elements:
        budget.tick()
        if element.upper[2] <= window[0] or element.lower[2] >= window[1]:
            continue
        expected, _ = clipped_moments(element, (*domain, window), {}, budget)
        integrated = ZERO
        for stage, (lo, hi, radius) in enumerate(stages):
            if element.upper[2] <= lo or element.lower[2] >= hi:
                continue
            k = rect.line._index(times, lo)
            # The upstream common mesh contains every temporal patch boundary.
            require(times[k] <= lo < hi <= times[k + 1], "SWEPT_RECEIVER_STAGE_BINDING")
            for i, j in product(_indices(xs, element.lower[0], element.upper[0]),
                                _indices(ys, element.lower[1], element.upper[1])):
                budget.tick()
                bounds = (xs[i:i + 2], ys[j:j + 2], (lo, hi))
                measure, integral = clipped_moments(element, bounds, patches[i, j, k], budget)
                if measure:
                    key = i, j, stage
                    if key not in envelopes:
                        envelopes[key] = rect._bernstein(patches[i, j, k], bounds, budget)
                    integrated = budget.fraction(integrated + measure)
                    cells[element.cell].add(stage, measure, integral, radius, envelopes[key], budget)
        require(integrated == expected, "SWEPT_RECEIVER_COVERAGE")
    return cells


def _original(q, key, attachments, byte_limit):
    pin = q[key]
    _digest(pin)
    raw = attachments.get(pin)
    require(type(raw) is bytes, "SWEPT_RECEIVER_ORIGINAL")
    require(len(raw) <= byte_limit, "BYTE_LIMIT")
    require(raw_digest(raw) == pin, "SWEPT_RECEIVER_ORIGINAL")
    return raw


def evaluate(request: bytes, *, adopted_digest: str, attachments: Mapping, limits=None):
    """Recompute both the rectangular continuum enclosure and the receiver functional."""
    return receiver_series(attachments, limits=limits)(request, adopted_digest=adopted_digest)


def receiver_series(attachments, *, limits=None):
    """Verify successive footprints of a field, reusing one checked PDE solve.

    The cache lives for this series only. Its key includes every original PDE
    byte string and the independent request pin. Each window still checks the
    attachment hashes, frame, mesh, physical support and requested functional.
    """
    verify_pde = lru_cache(maxsize=1)(rect.verify_rectangular_coupling)
    def evaluate_window(request, *, adopted_digest):
        return _evaluate(request, adopted_digest=adopted_digest, attachments=attachments, limits=limits, verify_pde=verify_pde)
    return evaluate_window


def _evaluate(request, *, adopted_digest, attachments, limits, verify_pde):
    budget = Budget(limits or Limits())
    q = decode(request, budget.limits)
    require(raw_digest(request) == adopted_digest and isinstance(attachments, Mapping), "SWEPT_RECEIVER_REQUEST_PIN")
    _fields(q, ("format", *FILES, *READING), "SWEPT_RECEIVER_REQUEST")
    require(q["format"] == REQUEST, "SWEPT_RECEIVER_REQUEST")
    _label(q["field"])
    _label(q["target"])
    unit = unit_type(q["unit"])
    integral_unit = [a + b for a, b in zip(unit, AREA_TIME, strict=True)]
    unit_type(integral_unit)
    require(type(q["window"]) is list and len(q["window"]) == 2, "SWEPT_RECEIVER_WINDOW")
    window = tuple(rational(v, budget.limits.input_integer_bits) for v in q["window"])
    tolerance = rational(q["maximum_absolute_error"], budget.limits.input_integer_bits)
    require(window[0] < window[1] and tolerance >= 0, "SWEPT_RECEIVER_REQUEST")
    original = {key: _original(q, key, attachments, min(budget.limits.bytes, rect.line.LIMITS.bytes)
                               if key != "receiver_grid_digest" else budget.limits.bytes) for key in FILES}
    upstream = verify_pde(original["model_digest"], original["trajectory_digest"], data=original["data_digest"],
                          request=original["pde_request_digest"], expected_request_digest=q["pde_request_digest"])
    model, trajectory, inner = (decode(original[k], rect.line.LIMITS) for k in
                                ("model_digest", "trajectory_digest", "pde_request_digest"))
    horizon = rect.ode._bounds(inner["horizon"])
    require(horizon[0] <= window[0] < window[1] <= horizon[1], "SWEPT_RECEIVER_WINDOW")
    require(inner["target"]["field"] == q["field"] and unit_type(inner["target"]["unit"]) == unit, "SWEPT_RECEIVER_FIELD")
    domain, names, units, scales, *_ = rect._model(model)
    selected = names.index(q["field"])
    grid = decode(original["receiver_grid_digest"], budget.limits)
    require(type(grid) is dict and grid.get("axes") == ["x", "y"] and grid.get("frame") == model["space_datum"]
            and grid.get("time_datum") == model["time_datum"] and grid.get("space_unit") == model["space_unit"]
            and grid.get("time_unit") == model["time_unit"], "SWEPT_RECEIVER_COORDINATES")
    receiver = _partition(grid, False, horizon, budget)
    require(all(a <= e.lower[i] and e.upper[i] <= b for e in receiver.elements for i, (a, b) in enumerate(domain)),
            "SWEPT_RECEIVER_COVERAGE")
    require(q["target"] in receiver.volumes, "SWEPT_RECEIVER_TARGET")
    first, last = receiver.periods[q["target"]]
    require(first <= window[0] < window[1] <= last, "SWEPT_RECEIVER_TARGET_PERIOD")
    report = {
        "format": RESULT, "request_digest": adopted_digest, "originals": {k: q[k] for k in FILES},
        **{k: q[k] for k in READING}, **{k: grid[k] for k in ("frame", "time_datum", "axes", "space_unit", "time_unit")},
        "area_time_unit": list(AREA_TIME), "candidate_integral_unit": integral_unit,
        "upstream_status": upstream["status"], "upstream_report_digest": raw_digest(canonical(upstream)),
        "upstream_target": inner["target"], "upstream_horizon": inner["horizon"],
        "operation": "area-time-weighted-mean", "receiver_enclosure_established": False,
        "component_solver_execution_verified": False, "empirical_qualification_established": False,
        "native_kernel_checked": False,
    }
    if not upstream["continuum_enclosure_established"]:
        return {**report, "status": "INCONCLUSIVE_UPSTREAM", "tolerance_met": None, "quantity": None, "receivers": {}}
    mesh = rect._mesh(trajectory["fields"], inner["grids"], domain, horizon, names, units)[selected]
    stages = []
    for stage in upstream["stages"]:
        lo, hi = rect.ode._bounds(stage["interval"])
        lo, hi = max(lo, window[0]), min(hi, window[1])
        if lo < hi:
            radius = budget.fraction(Fraction(stage["weighted_sup_error_upper"]) * scales[selected])
            stages.append((lo, hi, radius))
    integrals = _integrate(receiver, mesh, domain, window, stages, budget)
    cells = {name: cell.report(stages, budget) for name, cell in integrals.items()}
    target = integrals[q["target"]]
    require(target.area_time > 0, "SWEPT_RECEIVER_COVERAGE")
    met = target.error_integral <= budget.fraction(tolerance * target.area_time)
    quantity = {k: cells[q["target"]][k] for k in ("candidate", "absolute_error_upper", "lower", "upper")}
    return {**report, "status": "ENCLOSURE_WITHIN_TOLERANCE" if met else "ENCLOSURE_TOO_WIDE",
            "receiver_enclosure_established": True, "tolerance_met": met, "receivers": cells,
            "quantity": {**quantity, "field": q["field"], "target": q["target"], "unit": list(unit), "window": q["window"]}}


def evaluate_source(value, store, request):
    q = decode(request)
    require(type(q) is dict and type(value) is dict and all(k in value and k in q and canonical(q[k]) == canonical(value[k])
            for k in (*FILES, *READING)), "SCIENTIFIC_SWEPT_RECEIVER_TARGET")
    return evaluate(request, adopted_digest=raw_digest(request), attachments=store)
