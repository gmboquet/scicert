"""Compare one pre-specified vector with an external run using exact joint moments.

The host independently selects the exact protocol digest. Each channel has a
registered frame, space-time support and affine measurement chart. The supplied
joint covariance describes the raw observed and predicted values in that order.
Calibration converts predictions to observed coordinates. It has fixed known
coefficients under the protocol; any unmodelled calibration error or bias
invalidates the conditional error-rate interpretation.
"""
from fractions import Fraction
from itertools import combinations, product
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import unit
from ..numerics.rational import format_q, rational
from .quantitative_validation import covariance_ldlt


PROTOCOL = "scicert-vector-observation-protocol/1"
OBSERVATIONS = "scicert-vector-measurements/1"
PARTIAL_PROTOCOL = "scicert-vector-observation-protocol/2"
PARTIAL_OBSERVATIONS = "scicert-vector-measurements/2"
DETECTION_PROTOCOL = "scicert-vector-observation-protocol/3"
DETECTION_OBSERVATIONS = "scicert-vector-measurements/3"
PREDICTIONS = "scicert-vector-run-predictions/1"
RUN = "scicert-vector-model-run/1"
CALIBRATION = "scicert-vector-diagonal-affine-operator/1"
MATRIX_CALIBRATION = "scicert-vector-affine-mixing-operator/1"
MOMENTS = "scicert-vector-joint-error-law/1"
METHOD = "finite-second-moment-joint-chebyshev/v1"
ASSUMPTIONS = ("held-out-single-vector", "known-fixed-calibration", "zero-mean-calibrated-residual",
               "supplied-joint-covariance-is-true")
LIMITS = Limits(bytes=250_000, depth=20, nodes=20_000, string_chars=512, input_integer_bits=64)
DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")


def _fields(obj, keys, code="VECTOR_FIELDS"):
    require(type(obj) is dict and set(obj) == set(keys), code)


def _digest(s):
    require(type(s) is str and DIGEST.fullmatch(s), "VECTOR_DIGEST")


def _label(s):
    require(type(s) is str and 0 < len(s.strip()) <= 160 and s == s.strip(), "VECTOR_LABEL")


def _number(s):
    return rational(s, 64)


def _same(a, b):
    # JSON booleans and integers must not compare equal.
    return canonical(a, LIMITS) == canonical(b, LIMITS)


def _span(span):
    require(type(span) is list and len(span) == 2, "VECTOR_SUPPORT")
    low, high = map(_number, span)
    require(high >= low, "VECTOR_SUPPORT")
    return high - low


def _support(spec):
    _fields(spec, ("frame", "axes", "space_unit", "bounds", "space_resolution", "time_datum",
                   "time_unit", "interval", "time_resolution", "aggregation"), "VECTOR_SUPPORT")
    _digest(spec["frame"])
    _digest(spec["time_datum"])
    require(spec["aggregation"] == "mean-over-support" and spec["space_unit"] == "m"
            and spec["time_unit"] == "s", "UNSUPPORTED_VECTOR_SUPPORT")
    axes, bounds, resolution = spec["axes"], spec["bounds"], spec["space_resolution"]
    require(type(axes) is list and 1 <= len(axes) <= 3 and type(bounds) is list and type(resolution) is list
            and len(bounds) == len(axes) == len(resolution), "VECTOR_SUPPORT")
    for axis in axes:
        _label(axis)
    require(len(set(axes)) == len(axes), "VECTOR_SUPPORT")
    for span, step in zip(bounds, resolution, strict=True):
        require(0 < _number(step) <= _span(span), "VECTOR_SUPPORT_RESOLUTION")
    require(0 < _number(spec["time_resolution"]) <= _span(spec["interval"]), "VECTOR_SUPPORT_RESOLUTION")


def _schema(document, *, role, components, budget):
    rows = document["rows"]
    require(type(rows) is list and len(rows) == len(components), "VECTOR_ROW_COVERAGE")
    readings, scales = [], []
    for row, component in zip(rows, components, strict=True):
        _fields(row, ("id", "quantity", "support", "unit", "status", "value"), "VECTOR_ROW_FIELDS")
        require(row["status"] == "complete", "UNSUPPORTED_VECTOR_MISSING_OR_CENSORED")
        require(all(_same(row[k], component[k]) for k in ("id", "quantity", "support"))
                and _same(row["unit"], component[role+"_unit"]), "VECTOR_COMPONENT_BINDING")
        _, scale, offset = unit(row["unit"], budget)
        readings.append(scale * _number(row["value"]) + offset)
        scales.append(scale)
    return readings, scales


def _joint_error(document, case, ids):
    _fields(document, ("format", "case", "order", "covariance", "coordinates", "assumptions", "estimation_inputs"))
    require(document["format"] == MOMENTS and document["case"] == case and document["order"] ==
            [[role, k] for role in ("observed", "predicted") for k in ids]
            and document["coordinates"] == "raw-component-unit-products" and document["assumptions"] == list(ASSUMPTIONS),
            "VECTOR_JOINT_LAW")
    n = 2 * len(ids)
    matrix = document["covariance"]
    require(type(matrix) is list and len(matrix) == n and all(type(row) is list and len(row) == n for row in matrix),
            "COVARIANCE_SHAPE")
    parsed = [[_number(v) for v in row] for row in matrix]
    _, pivots = covariance_ldlt(matrix)
    return parsed, sum(p > 0 for p in pivots), _fit_inputs(document["estimation_inputs"])


def _calibrated_prediction(pred, obs_scale, pred_scale, calibration, matrix):
    predicted = [sum(a * x for a, x in zip(gains, pred, strict=True)) + bias for gains, bias in calibration]
    # Apply [S_obs, -A S_pred] to the full joint covariance, including both cross blocks.
    transform = [[scale if i == j else 0 for j, scale in enumerate(obs_scale)] +
                 [-a * s for a, s in zip(gains, pred_scale, strict=True)]
                 for i, (gains, _) in enumerate(calibration)]
    left = [[sum(t * s for t, s in zip(row, column, strict=True)) for column in zip(*matrix)]
            for row in transform]
    covariance = [[format_q(sum(x * y for x, y in zip(row, other, strict=True))) for other in transform]
                  for row in left]
    return predicted, covariance


def _comparison(obs, pred, obs_scale, pred_scale, calibration, matrix, risk):
    n = len(obs)
    predicted, covariance = _calibrated_prediction(pred, obs_scale, pred_scale, calibration, matrix)
    residual = [x - y for x, y in zip(obs, predicted, strict=True)]
    lower, pivots = covariance_ldlt(covariance)
    # L inverse times residual. A nonzero transformed component at a zero pivot
    # violates an almost-sure linear equality of the adopted centered error law.
    z = []
    for i in range(n):
        z.append(residual[i] - sum(lower[i][j]*z[j] for j in range(i)))
    singular_mismatch = any(p == 0 and v != 0 for p, v in zip(pivots, z, strict=True))
    rank = sum(p > 0 for p in pivots)
    energy = sum((v*v/p for p, v in zip(pivots, z, strict=True) if p > 0), Fraction())
    # For observations drawn from this law, E[energy] = rank. Markov's
    # inequality at rank/alpha bounds the false-rejection probability by alpha.
    # The rank-zero case reduces to the exact almost-sure equality.
    exceeds = singular_mismatch or (rank > 0 and energy >= rank/risk)
    return {"status": "OUTSIDE_ADOPTED_REGION" if exceeds else "WITHIN_ADOPTED_REGION",
            "reference_residual": [format_q(v) for v in residual], "reference_residual_covariance": covariance,
            "residual_covariance_rank": rank, "zero_variance_contradiction": singular_mismatch,
            "squared_standardized_range_residual": None if singular_mismatch else format_q(energy),
            "rejection_threshold_inclusive": format_q(rank/risk) if rank else None,
            "covered_probability_lower_bound_under_adopted_law": format_q(1-risk)}


def _fit_inputs(values):
    require(type(values) is list and len(values) <= 32, "VECTOR_FIT_INPUTS")
    for source in values:
        _digest(source)
    require(len(values) == len(set(values)), "VECTOR_FIT_INPUTS")
    return values


def _detection_reading(limits, row):
    """Decode the registered instrument code in raw units, including boundary inclusivity."""
    lower_codes = {"below", "below_or_equal"}
    upper_codes = {"above", "above_or_equal", "saturated_at_or_above"}
    require(type(limits) is dict and limits and set(limits) <= lower_codes | upper_codes
            and len(set(limits) & lower_codes) <= 1 and len(set(limits) & upper_codes) <= 1,
            "VECTOR_DETECTION_LIMITS")
    limits = {code: _number(raw) for code, raw in limits.items()}
    low = next((limits[c] for c in limits if c in lower_codes), None)
    high = next((limits[c] for c in limits if c in upper_codes), None)
    require(low is None or high is None or low < high, "VECTOR_DETECTION_LIMITS")
    code = row["status"]
    value = _number(row["value"])
    if code == "complete":
        for rule, limit in limits.items():
            if rule in lower_codes:
                require(value >= limit if rule == "below" else value > limit, "VECTOR_REPORTING_RULE")
            else:
                require(value <= limit if rule == "above" else value < limit, "VECTOR_REPORTING_RULE")
        return value, value, (False, False)
    require(type(code) is str and code in limits and value == limits[code], "VECTOR_REPORTING_RULE")
    if code in lower_codes:
        return None, value, (False, code == "below")
    return value, None, (code == "above", False)


def _reporting_box(document, plan, components, budget, *, allow_detection=False):
    """Validate every row, including planned gaps, before projecting to measured coordinates."""
    rows = document["rows"]
    require(type(rows) is list and type(plan) is list and len(rows) == len(plan) == len(components),
            "VECTOR_REPORTING_INVENTORY")
    indices, bounds, exact, scales, open_ends = [], [], [], [], []
    for i, (row, rule, part) in enumerate(zip(rows, plan, components, strict=True)):
        require(type(rule) is dict and rule.get("id") == part["id"], "VECTOR_REPORTING_PLAN")
        mode = rule.get("mode")
        require(mode in ("not-observed", "exact", "instrument") or (allow_detection and mode == "detection-limits"),
                "VECTOR_REPORTING_PLAN")
        fields = {"id", "mode"}
        if mode == "instrument":
            fields.add("intervals")
        if mode == "detection-limits":
            fields.add("limits")
        _fields(rule, fields, "VECTOR_REPORTING_PLAN")
        _fields(row, ("id", "quantity", "support", "unit", "status", "value"), "VECTOR_ROW_FIELDS")
        require(all(_same(row[k], part[k]) for k in ("id", "quantity", "support"))
                and _same(row["unit"], part["observed_unit"]), "VECTOR_COMPONENT_BINDING")
        _, scale, offset = unit(row["unit"], budget)
        scales.append(scale)
        if mode == "not-observed":
            require(row["status"] == "not-observed" and row["value"] is None, "VECTOR_PLANNED_MASK")
            continue
        bins = []
        if mode == "instrument":
            raw = rule["intervals"]
            require(type(raw) is list and 1 <= len(raw) <= 32, "VECTOR_REPORTING_LIMITS")
            for pair in raw:
                require(_span(pair) > 0, "VECTOR_REPORTING_LIMITS")
                lo, hi = map(_number, pair)
                require(not bins or bins[-1][1] < lo, "VECTOR_REPORTING_LIMITS")
                bins.append((lo, hi))
        excluded = (False, False)
        if mode == "detection-limits":
            lo, hi, excluded = _detection_reading(rule["limits"], row)
        elif row["status"] == "complete":
            lo = hi = _number(row["value"])
            require(not any(a <= lo <= b for a, b in bins), "VECTOR_REPORTING_RULE")
        else:
            require(mode == "instrument" and row["status"] == "interval-censored"
                    and type(row["value"]) is list and len(row["value"]) == 2, "VECTOR_REPORTING_RULE")
            lo, hi = map(_number, row["value"])
            require((lo, hi) in bins, "VECTOR_REPORTING_RULE")
        indices.append(i)
        if row["status"] == "complete":
            exact.append(part["id"])
        bounds.append(tuple(v*scale + offset if v is not None else None for v in (lo, hi)))
        open_ends.append(excluded)
    require(indices, "VECTOR_EMPTY_PROJECTION")
    return indices, bounds, exact, scales, open_ends


def _face_solution(matrix, rhs, budget):
    """Solve a nonsingular active-face Gram system. Dependent faces have independent subsets."""
    a = [[*row, b] for row, b in zip(matrix, rhs, strict=True)]
    for j in range(len(a)):
        budget.tick(len(a) ** 2)
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return None
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [budget.fraction(x / scale) for x in a[j]]
        for i in range(len(a)):
            if i != j and a[i][j]:
                multiple = a[i][j]
                a[i] = [budget.fraction(x - multiple*y) for x, y in zip(a[i], a[j], strict=True)]
    return [row[-1] for row in a]


def _inside(point, box, excluded=None):
    for i, (v, (lo, hi)) in enumerate(zip(point, box, strict=True)):
        if lo is not None and (v < lo or (excluded is not None and excluded[i][0] and v == lo)):
            return False
        if hi is not None and (v > hi or (excluded is not None and excluded[i][1] and v == hi)):
            return False
    return True


def _faces(box, covariance, rank, budget):
    """Yield the minimum-energy supported point on each feasible affine box face.

    With independent fixed coordinates I, that point is C[:,I] C[I,I]^-1 b.
    Minimizing on the whole closed box recovers a closest point on some face.
    Every vertex occurs with rank(C) independent facets active. All operations
    use finite endpoints, including for boxes that have a recession cone.
    """
    for count in range(rank + 1):
        for fixed in combinations(range(len(box)), count):
            gram = [[covariance[i][j] for j in fixed] for i in fixed]
            endpoints = [tuple(v for v in dict.fromkeys(box[i]) if v is not None) for i in fixed]
            for ends in product(*endpoints):
                budget.tick()
                weights = _face_solution(gram, ends, budget)
                if weights is None:
                    continue
                point = [budget.fraction(sum((row[j]*w for j, w in zip(fixed, weights)), Fraction())) for row in covariance]
                if _inside(point, box):
                    energy = budget.fraction(sum((x*y for x, y in zip(ends, weights)), Fraction()))
                    yield count, energy, point


def _off_support_possible(box, lower, pivots):
    # Each zero pivot requires a linear form to vanish. On a product box it
    # varies whenever a varying coordinate has a nonzero coefficient.
    inverse_ldl = []
    for i, pivot in enumerate(pivots):
        row = [Fraction(i == j) - sum(lower[i][k]*inverse_ldl[k][j] for k in range(i)) for j in range(len(box))]
        inverse_ldl.append(row)
        if pivot == 0:
            if any(c and lo != hi for c, (lo, hi) in zip(row, box)):
                return True
            if sum(c*lo for c, (lo, _) in zip(row, box) if c):
                return True
    return False


def _box_extrema(box, excluded, covariance, rank, budget):
    """Find the exact closed extrema, attainment on strict faces, and any supported escape ray."""
    minimum = maximum = None
    maximum_attained = False
    interior_sides = set()
    ray = None
    strict = {(i, side) for i, ends in enumerate(excluded) for side, flag in enumerate(ends) if flag}
    for count, energy, point in _faces(box, covariance, rank, budget):
        if minimum is None or energy < minimum[0]:
            minimum = energy, point
        if count == rank:
            if maximum is None or energy > maximum[0]:
                maximum, maximum_attained = (energy, point), False
            if energy == maximum[0] and _inside(point, box, excluded):
                maximum, maximum_attained = (energy, point), True
            interior_sides.update((i,s) for i,s in strict if point[i] != box[i][s])
    if minimum is not None and any(None in bounds for bounds in box):
        # Every reported coordinate has at least one finite endpoint, hence the
        # recession cone is pointed. Intersect it with [-1,1]^n. Any nonzero
        # recession direction has a nonzero vertex in this compact polytope.
        zero, one = Fraction(0), Fraction(1)
        cone = [(-one if lo is None else zero, one if hi is None else zero) for lo, hi in box]
        for count, _, direction in _faces(cone, covariance, rank, budget):
            if count == rank and any(direction):
                if ray is None:
                    ray = direction
                # A finite lower endpoint permits positive recession, and a
                # finite upper endpoint permits negative recession.
                interior_sides.update((i,s) for i,s in strict if direction[i])
                if interior_sides == strict:
                    break
    # Linear slack for every strict bound is nonnegative. The closed feasible
    # polyhedron is generated by its vertices and recession rays. A strictly
    # feasible point exists iff each strict bound can be slack somewhere:
    # averaging these finitely many witnesses makes all the slacks positive.
    feasible = minimum is not None and interior_sides == strict
    if not feasible:
        return None, None, None, False, False
    return minimum, maximum, ray, _inside(minimum[1], box, excluded), maximum_attained


def _partial_comparison(obs, plan, parts, budget, pred, pred_scale, calibration, matrix, risk, *, detection=False):
    indices, readings, exact, scales, excluded = _reporting_box(obs, plan, parts, budget, allow_detection=detection)
    predicted, full_covariance = _calibrated_prediction(pred, scales, pred_scale, calibration, matrix)
    projected = [[full_covariance[i][j] for j in indices] for i in indices]
    lower, pivots = covariance_ldlt(projected)
    rank = sum(p > 0 for p in pivots)
    box = [tuple(v - predicted[i] if v is not None else None for v in interval) for i, interval in zip(indices, readings)]
    minimum, maximum, ray, min_attained, max_attained = _box_extrema(
        box, excluded, [[rational(v) for v in row] for row in projected], rank, budget)
    off_support = _off_support_possible(box, lower, pivots)
    threshold = rank/risk if rank else None
    possibly_within = minimum is not None and (threshold is None or minimum[0] < threshold)
    outside_on_support = (ray is not None or
                          (maximum is not None and threshold is not None and
                           (maximum[0] > threshold or (maximum[0] == threshold and max_attained))))
    possibly_outside = off_support or outside_on_support
    if not possibly_within:
        status = "OUTSIDE_ADOPTED_REGION"
    elif not possibly_outside and exact:
        status = "WITHIN_ADOPTED_REGION"
    else:
        status = "OPEN"
    def witness(extreme):
        if extreme is None:
            return None
        return {"energy": format_q(extreme[0]), "reference_residual": [format_q(v) for v in extreme[1]]}
    result = {"status": status, "projected_channels": [parts[i]["id"] for i in indices], "exact_channels": exact,
            "reference_residual_intervals": [[format_q(v) if v is not None else None for v in bounds] for bounds in box],
            "reference_residual_covariance": projected, "residual_covariance_rank": rank,
            "minimum_energy_on_support": witness(minimum), "maximum_energy_on_support": witness(maximum),
            "off_support_completion_possible": off_support, "within_region_completion_possible": possibly_within,
            "outside_region_completion_possible": possibly_outside, "definite_rejection": not possibly_within,
            "rejection_threshold_inclusive": format_q(threshold) if threshold is not None else None,
            "covered_probability_lower_bound_under_adopted_law": format_q(1-risk),
            "false_definite_rejection_probability_upper_bound": format_q(risk),
            "conditional_risk_scope": "underlying preselected projection under the adopted joint law and truthful containment; unconditional over reported censor outcomes",
            "open_reason": ("ALL_PROJECTED_READINGS_CENSORED" if not exact else "BOTH_WITHIN_AND_OUTSIDE_COMPLETIONS")
                           if status == "OPEN" else None}
    if detection:
        # An unattained extremum belongs to the closure, not to the reading.
        result.pop("minimum_energy_on_support")
        result.pop("maximum_energy_on_support")
        result.update(reference_residual_open_ends=[list(pair) for pair in excluded],
                      feasible_completion_on_support=minimum is not None,
                      within_region_on_support_possible=possibly_within,
                      outside_region_on_support_possible=outside_on_support,
                      energy_infimum_on_support=witness(minimum), infimum_attained=min_attained,
                      energy_supremum_on_support=witness(maximum) if ray is None else None,
                      supremum_unbounded=ray is not None, supremum_attained=max_attained and ray is None,
                      supported_recession_direction=None if ray is None else [format_q(v) for v in ray],
                      extremal_coordinates_scope="closure of the supported observation set")
    return result


def _operator_rows(operator, parts):
    """Interpret coefficient dimensions and bias in the registered reference coordinates."""
    rows = operator["rows"]
    n = len(parts)
    require(type(rows) is list and len(rows) == n, "VECTOR_OPERATOR_ROWS")
    calibration = []
    for i, (component, row) in enumerate(zip(parts, rows, strict=True)):
        if operator["format"] == CALIBRATION:
            _fields(row, ("id", "gain", "bias"), "VECTOR_OPERATOR_ROWS")
            gains = [Fraction(0)] * n
            gains[i], bias = _number(row["gain"]), _number(row["bias"])
        else:
            _fields(row, ("id", "gains", "bias"), "VECTOR_OPERATOR_ROWS")
            incoming = row["gains"]
            require(type(incoming) is list and len(incoming) == n, "VECTOR_OPERATOR_ROWS")
            output = component["observed_unit"]["type"]["dimension"]
            gains = []
            for term, source in zip(incoming, parts, strict=True):
                _fields(term, ("input", "dimension", "value"), "VECTOR_OPERATOR_GAIN")
                inp = source["predicted_unit"]["type"]["dimension"]
                expected = [o - j for o, j in zip(output, inp, strict=True)]
                require(term["input"] == source["id"] and _same(term["dimension"], expected),
                        "VECTOR_OPERATOR_GAIN")
                gain = _number(term["value"])
                require(not gain or _same(component["support"], source["support"]), "VECTOR_OPERATOR_SUPPORT")
                gains.append(gain)
            _fields(row["bias"], ("dimension", "value"), "VECTOR_OPERATOR_BIAS")
            require(_same(row["bias"]["dimension"], output), "VECTOR_OPERATOR_BIAS")
            bias = _number(row["bias"]["value"])
        require(row["id"] == component["id"], "VECTOR_OPERATOR_ROWS")
        calibration.append((gains, bias))
    return calibration


def evaluate(observed, predicted, *, protocol, expected_protocol_digest, run, attachments):
    """Compare original bytes against an immutable, independently supplied host target.

    The host supplies the expected protocol digest separately. Preparation, origin,
    data custody and covariance calibration are external premises. Recalling this
    API with identical inputs recomputes the decision; no receipt is trusted.
    """
    _digest(expected_protocol_digest)
    p = decode(protocol, LIMITS)
    require(raw_digest(protocol) == expected_protocol_digest, "VECTOR_PROTOCOL_BINDING")
    detection = type(p) is dict and p.get("format") == DETECTION_PROTOCOL
    partial = detection or (type(p) is dict and p.get("format") == PARTIAL_PROTOCOL)
    fields = {"format", "case", "acquisition", "run_id", "model", "configuration", "operator", "joint_law",
              "observation_digest", "run_digest", "components", "risk", "method"}
    _fields(p, fields | ({"reporting_plan"} if partial else set()))
    require(p["format"] in (PROTOCOL, PARTIAL_PROTOCOL, DETECTION_PROTOCOL) and p["method"] == METHOD, "UNSUPPORTED_VECTOR_METHOD")
    for k in ("case", "acquisition", "run_id"):
        _label(p[k])
    require(p["acquisition"] != p["run_id"], "VECTOR_RUN_SEPARATION")
    for k in ("model", "configuration", "operator", "joint_law", "observation_digest", "run_digest"):
        _digest(p[k])
    risk = _number(p["risk"])
    require(0 < risk < 1, "VECTOR_RISK")
    parts = p["components"]
    require(type(parts) is list and 2 <= len(parts) <= 8, "UNSUPPORTED_VECTOR_DIMENSION")
    budget = Budget(LIMITS)
    for c in parts:
        _fields(c, ("id", "quantity", "support", "observed_unit", "predicted_unit"), "VECTOR_COMPONENT")
        _label(c["id"])
        _label(c["quantity"])
        _support(c["support"])
        require(unit(c["observed_unit"], budget)[0] == unit(c["predicted_unit"], budget)[0], "VECTOR_INCOMPATIBLE_CHART")
    ids = [c["id"] for c in parts]
    require(len(set(ids)) == len(ids), "VECTOR_DUPLICATE_COMPONENT")
    obs, prediction, execution = (decode(raw, LIMITS) for raw in (observed, predicted, run))
    require(raw_digest(observed) == p["observation_digest"], "VECTOR_OBSERVATION_ORIGINAL")
    _fields(obs, ("format", "case", "acquisition", "partition", "origin", "rows"))
    observation_format = {PROTOCOL: OBSERVATIONS, PARTIAL_PROTOCOL: PARTIAL_OBSERVATIONS,
                          DETECTION_PROTOCOL: DETECTION_OBSERVATIONS}[p["format"]]
    require(obs["format"] == observation_format
            and obs["case"] == p["case"] and obs["acquisition"] == p["acquisition"]
            and obs["partition"] == "validation", "VECTOR_OBSERVATION_BINDING")
    require(obs["origin"] in ("synthetic", "reported-measurement"), "VECTOR_OBSERVATION_ORIGIN")
    _fields(prediction, ("format", "case", "run_id", "rows"))
    require(prediction["format"] == PREDICTIONS and prediction["case"] == p["case"]
            and prediction["run_id"] == p["run_id"], "VECTOR_PREDICTION_BINDING")
    _fields(execution, ("format", "case", "run_id", "model", "configuration", "fit_inputs", "prediction_digest"))
    require(raw_digest(run) == p["run_digest"] and execution["format"] == RUN
            and all(execution[k] == p[k] for k in ("case", "run_id", "model", "configuration"))
            and execution["prediction_digest"] == raw_digest(predicted), "VECTOR_RUN_BINDING")
    fit = _fit_inputs(execution["fit_inputs"])
    originals = {raw_digest(v) for v in (observed, predicted, run)}
    require(type(attachments) is dict and len(attachments) <= 100 and all(type(v) is bytes and v for v in attachments.values())
            and sum(len(v) for v in attachments.values()) <= 64_000_000, "VECTOR_ATTACHMENTS")
    for k, v in attachments.items():
        _digest(k)
        require(raw_digest(v) == k, "VECTOR_ATTACHMENT_IDENTITY")
    keys = {p[k] for k in ("model", "configuration", "joint_law", "operator")} | set(fit)
    require({p["operator"], p["joint_law"]} <= set(attachments), "VECTOR_ATTACHMENTS")
    calibration = decode(attachments[p["operator"]], LIMITS)
    _fields(calibration, ("format", "case", "input_coordinates", "output_coordinates", "fit_inputs", "rows"))
    require(calibration["format"] in (CALIBRATION, MATRIX_CALIBRATION) and calibration["case"] == p["case"]
            and calibration["input_coordinates"] == "component-reference" and calibration["output_coordinates"] == "component-reference",
            "UNSUPPORTED_VECTOR_OPERATOR")
    calibration_inputs = _fit_inputs(calibration["fit_inputs"])
    keys.update(calibration_inputs)
    joint, joint_rank, covariance_inputs = _joint_error(decode(attachments[p["joint_law"]], LIMITS), p["case"], ids)
    keys.update(covariance_inputs)
    require(len(originals) == 3 and originals.isdisjoint(keys), "VECTOR_CALIBRATION_VALIDATION_LEAKAGE")
    require(set(attachments) == keys, "VECTOR_ATTACHMENTS")
    coefficients = _operator_rows(calibration, parts)
    if partial:
        pred_ref, pred_scale = _schema(prediction, role="predicted", components=parts, budget=budget)
        diagnostic = _partial_comparison(obs, p["reporting_plan"], parts, budget, pred_ref, pred_scale,
                                         coefficients, joint, risk, detection=detection)
    else:
        obs_ref, obs_scale = _schema(obs, role="observed", components=parts, budget=budget)
        pred_ref, pred_scale = _schema(prediction, role="predicted", components=parts, budget=budget)
        diagnostic = _comparison(obs_ref, pred_ref, obs_scale, pred_scale, coefficients, joint, risk)
    version = p["format"].rsplit("/",1)[1]
    return {"format": f"scicert-vector-measurement-decision/{version}",
            **diagnostic, "method": METHOD,
            "case": p["case"], "components": parts, "run_id": p["run_id"], "acquisition": p["acquisition"],
            "reported_observation_origin": obs["origin"],
            "protocol_digest": expected_protocol_digest, "run_digest": raw_digest(run), "predicted_digest": raw_digest(predicted),
            "observed_digest": raw_digest(observed), "operator_digest": p["operator"], "joint_law_digest": p["joint_law"],
            "model_digest": p["model"], "configuration_digest": p["configuration"], "fit_inputs": fit,
            "operator_calibration_inputs": calibration_inputs, "moment_estimation_inputs": covariance_inputs,
            "declared_risk": p["risk"], "joint_covariance_rank": joint_rank, "conditional_law_assumptions": list(ASSUMPTIONS),
            "acquisition_independence_established": False, "prospective_threshold_adoption_established": False,
            "external_run_execution_verified": False,
            "calibration_or_moments_empirically_established": False, "deterministic_error_bound_established": False,
            "scientific_qualification_established": False, "native_verification_established": False}
