"""Full-domain polynomial reduction errors propagated into historical inference.

Each original historical model supplies a nominal parameterized field and
affine response operators for every observation and target. The host selects
both sources, the inverse problem and error ceilings. Differences of the
composed response polynomials are enclosed in a tensor Bernstein basis over
the entire nuisance support. The high-fidelity label designates a reference
polynomial. Its correspondence to physical reality remains an assumption.
"""
from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import comb

from ..core.budget import Budget
from ..core.codec import canonical, raw_digest
from ..core.errors import require
from . import continuous_history as history

REQUEST = "scicert-verified-history-reduction-request/1"
RESULT = "scicert-verified-history-reduction-result/1"
METHOD = "exact-rational-tensor-bernstein-dyadic-convex-hull/v1"
_ZERO = Fraction(0)


def _nominal_source(model):
    # Numeric errors on either input would be unverified assumptions about
    # the reference quantity. The only permitted numerical envelope is the
    # one derived from the two original nominal response polynomials.
    for row in model["histories"].values():
        components = (row["latent"], row["target"], *row["outputs"].values())
        require(all(c["approximation_error"] == "0/1" for c in components),
                "REDUCTION_ASSERTED_NUMERICAL_ERROR")


def _cover_support(low, high, axis_names):
    for axis in axis_names:
        prior = low["axes"][axis]
        reference = high["axes"][axis]
        require(prior["unit"] == reference["unit"], "REDUCTION_AXIS_UNIT")
        require(history._q(reference["lower"]) <= history._q(prior["lower"]) and
                history._q(prior["upper"]) <= history._q(reference["upper"]), "REDUCTION_PRIOR_COVERAGE")


def _ceilings(raw, names, channels):
    history._fields(raw, names, "REDUCTION_ERROR_LIMITS")
    parsed = {}
    for name, row in raw.items():
        history._fields(row, ("target", "channels"), "REDUCTION_ERROR_LIMITS")
        history._fields(row["channels"], channels, "REDUCTION_ERROR_LIMITS")
        target = history._q(row["target"])
        outputs = {key: history._q(value) for key, value in row["channels"].items()}
        require(min(target, *outputs.values()) >= 0, "REDUCTION_ERROR_LIMITS")
        parsed[name] = target, outputs
    return parsed


def _difference(high, low):
    result = {}
    for power in high.keys() | low.keys():
        value = history._bound(high.get(power, _ZERO) - low.get(power, _ZERO))
        if value:
            result[power] = value
    return result


def _bernstein(terms, axes, budget):
    """Convert p(x) exactly to a tensor control net on the requested box.

    On coordinate x=a+(b-a)s each monomial s^k has degree-d Bernstein
    coefficient C(i,k)/C(d,k) at index i. Tensor products give the
    multivariate coefficients, preserving the signed polynomial identity.
    """
    degrees = [max((p[j] for p in terms), default=0) for j in range(len(axes))]
    tables = []
    for (left, right), degree in zip(axes, degrees):
        coeffs = {}
        for p in range(degree + 1):
            for i in range(degree + 1):
                value = sum((comb(p, k) * left ** (p - k) * (right - left) ** k
                             * Fraction(comb(i, k), comb(degree, k)) for k in range(min(p, i) + 1)), _ZERO)
                coeffs[p, i] = history._bound(value)
        tables.append(coeffs)
    net = {}
    for index in product(*(range(d + 1) for d in degrees)):
        budget.tick()
        value = _ZERO
        for powers, c in terms.items():
            entry = c
            for j, p in enumerate(powers):
                entry = history._bound(entry * tables[j][p, index[j]])
            value = history._bound(value + entry)
        net[index] = value
    return net, degrees


def _bisect_net(net, degrees, axis):
    # de Casteljau at one half gives exact child coefficients; in particular
    # each end control value equals p at its corresponding child corner.
    left, right = {}, {}
    degree = degrees[axis]
    others = [range(d + 1) if j != axis else range(1) for j, d in enumerate(degrees)]
    for start in product(*others):
        prefix, suffix = start[:axis], start[axis + 1:]
        line = [net[prefix + (k,) + suffix] for k in range(degree + 1)]
        for level in range(degree + 1):
            left[prefix + (level,) + suffix] = line[0]
            right[prefix + (degree - level,) + suffix] = line[-1]
            line = [history._bound((a + b) / 2) for a, b in zip(line, line[1:])]
    return left, right


def _enclose(terms, axes, max_depth, limit, budget):
    net, degrees = _bernstein(terms, axes, budget)
    corners = list(product(*[(0, 1) for _ in axes]))
    low = high = None
    witness, witness_point = _ZERO, tuple(lo for lo, _ in axes)
    leaves = 0
    pending = [(0, axes, net)]
    while pending:
        depth, box, net = pending.pop()
        budget.tick()
        lo, hi = min(net.values()), max(net.values())
        # An affine dependence in each coordinate attains its extrema at
        # corners; a constant control net is also exact without subdivision.
        exact = all(d <= 1 for d in degrees) or lo == hi
        if depth < max_depth and not exact:
            children = [(box, net)]
            for axis in range(len(axes)):
                next_children = []
                for domain, values in children:
                    left, right = _bisect_net(values, degrees, axis)
                    a, b = domain[axis]
                    mid = history._bound((a + b) / 2)
                    for extent, child in [((a, mid), left), ((mid, b), right)]:
                        subbox = domain[:axis] + [extent] + domain[axis + 1:]
                        next_children.append((subbox, child))
                children = next_children
            pending.extend((depth + 1, cell, child_net) for cell, child_net in reversed(children))
            continue
        leaves += 1
        low = lo if low is None else min(low, lo)
        high = hi if high is None else max(high, hi)
        for corner in corners:
            point = tuple(extent[side] for extent, side in zip(box, corner))
            value = net[tuple(d * side for d, side in zip(degrees, corner))]
            if abs(value) > abs(witness):
                witness, witness_point = value, point
    upper = max(abs(low), abs(high))
    # An excessive enclosure is inconclusive until an actual parameter
    # value exhibits a discrepancy outside the requested limit.
    status = "BOUNDED" if upper <= limit else "REJECTED" if abs(witness) > limit else "OPEN"
    return upper, {"status": status, "signed_high_minus_low": history._wire((low, high)),
                   "uniform_abs_upper": history._text_q(upper), "requested_max_abs_error": history._text_q(limit),
                   "witness": {"coordinates": [history._text_q(x) for x in witness_point],
                               "signed_high_minus_low": history._text_q(witness)},
                   "covering_boxes": leaves}


def _certify_response(low, high, axes, depth, limit, budget):
    upper, report = _enclose(_difference(high.terms, low.terms), axes, depth, limit, budget)
    structural = max(high.structural, low.structural)
    report["structural_discrepancy"] = {"high": history._text_q(high.structural),
                                        "low": history._text_q(low.structural),
                                        "propagated": history._text_q(structural)}
    return replace(low, approximation=upper, structural=structural), report


def evaluate_verified_history_reduction(low_model: bytes, *, high_model: bytes, observations: bytes,
                                       inference_request: bytes, request: bytes, budget: Budget | None = None) -> dict:
    """Enclose the requested source-model difference and propagate it into the inverse.

    Supply the two original continuous-history model files, original observation
    file, and an independently selected continuous-history request for the low
    model. The outer request binds all four original files, exact per-response
    error ceilings and maximum subdivision depth. A strictly positive exact
    excess at a witness rejects the ceiling. An unresolved ceiling leaves the
    inverse open. The ordinary inference criteria and assumptions remain in force.
    """
    budget = Budget() if budget is None else budget
    require(isinstance(budget, Budget), "CONTINUOUS_HISTORY_BUDGET")
    token = history._budget.set(budget)
    try:
        return _evaluate(low_model, high_model, observations, inference_request, request, budget)
    finally:
        history._budget.reset(token)


def _evaluate(low_model, high_model, observations, inference_request, request, budget):
    budget.tick()
    options = history._read(request)
    sources = {"low_model": low_model, "high_model": high_model, "observations": observations,
               "inference_request": inference_request}
    history._fields(options, ("format", *sources, "max_depth", "max_abs_error"), "REDUCTION_REQUEST")
    require(options["format"] == REQUEST, "UNSUPPORTED_HISTORY_REDUCTION")
    for key, raw in sources.items():
        require(type(raw) is bytes and len(raw) <= min(1_000_000, budget.limits.bytes), "REDUCTION_SOURCE_BYTES")
        require(options[key] == raw_digest(raw), "REDUCTION_SOURCE_BINDING", key)
    low_parsed = history._parse(low_model, observations, inference_request)
    inverse_options, axes, low_histories, channels, *_ = low_parsed
    # Validate the reference using precisely the same requested axes, units,
    # histories, channels, target, and observations as the low source.
    high_request = canonical({**inverse_options, "model": raw_digest(high_model)}, budget.limits)
    high_parsed = history._parse(high_model, observations, high_request)
    low, high = history._read(low_model), history._read(high_model)
    _cover_support(low, high, inverse_options["axes"])
    _nominal_source(low)
    _nominal_source(high)
    limits = _ceilings(options["max_abs_error"], low_histories, channels)
    depth = options["max_depth"]
    count = len(low_histories) * (len(channels) + 1)
    require(type(depth) is int and 0 <= depth <= 12 and count * 2 ** (len(axes) * depth) <= 65_536, "RESOURCE_LIMIT")
    bounds, propagated, statuses = {}, {}, set()
    for name, (target, outputs) in low_histories.items():
        reference_target, reference_outputs = high_parsed[2][name]
        checked, target_report = _certify_response(target, reference_target, axes, depth, limits[name][0], budget)
        statuses.add(target_report["status"])
        channel_reports, derived_outputs = {}, {}
        for channel, output in outputs.items():
            derived_outputs[channel], report = _certify_response(output, reference_outputs[channel], axes, depth,
                                                                 limits[name][1][channel], budget)
            channel_reports[channel] = report
            statuses.add(report["status"])
        propagated[name] = (checked, derived_outputs)
        bounds[name] = {"target": target_report, "channels": channel_reports}
    result = {"format": RESULT, "request": raw_digest(request), **{k: options[k] for k in sources},
              "method": METHOD, "axis_order": inverse_options["axes"], "domain": low["axes"],
              "max_depth": depth, "bounds": bounds, "inverse": None,
              "conditional_on_submitted_reference_polynomial": True, "native_verification_established": False,
              "causal_identification_established": False, "empirical_coverage_established": False,
              "training_reward_eligible": False}
    if "REJECTED" in statuses:
        return {**result, "status": "REJECTED", "reason": "REDUCTION_ERROR_LIMIT_EXCEEDED_AT_WITNESS"}
    if "OPEN" in statuses:
        return {**result, "status": "OPEN", "reason": "REDUCTION_ERROR_LIMIT_UNRESOLVED"}
    # Replace nominal responses in the already validated inverse problem. Do
    # not serialize a new candidate or accept a caller-provided error report.
    parsed = (*low_parsed[:2], propagated, *low_parsed[3:])
    inverse = history._evaluate_parsed(low_model, inference_request, observations, budget, parsed)
    # The nested report names both sources because the bare low request alone
    # cannot reproduce (or earn) inference with a verified reduction envelope.
    inverse["verified_reduction"] = {"request": raw_digest(request), "high_model": options["high_model"],
                                     "low_model": options["low_model"], "method": METHOD}
    result.update(inverse=inverse, status=inverse["status"], reason=inverse["reason"])
    return result
