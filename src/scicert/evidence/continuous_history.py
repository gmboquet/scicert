"""Model-conditional outer enclosures for a continuous, shared historical nuisance.

Each hypothesis supplies a scalar forward field polynomial on a one- or
two-dimensional nuisance box. An output is another polynomial on that box
plus a linear response to the common field. The residual envelope retains
separate forward approximation and structural discrepancy bounds. The
observation law is a normalized triangular density. All observations share
one latent integration point and have conditionally independent errors under
the requested law. Declared withheld responses are excluded from that law and
receive posterior prediction moments on the same cells. An optional ordering
query bounds strict precedence of two responses. No likelihood, predictive,
temporal-order, or uncertainty claim is earned outside the declared profile.
"""
from contextvars import ContextVar
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.closed_intervals import union
from ..numerics.rational import conditional_probability_band, format_q, rational

MODEL = "scicert-continuous-history-model/1"
OBSERVATIONS = "scicert-continuous-history-observations/1"
REQUEST = "scicert-continuous-history-request/1"
RESULT = "scicert-continuous-history-result/1"
EXACT_REQUEST = "scicert-continuous-history-request/2"
EXACT_RESULT = "scicert-continuous-history-result/2"
EXACT_METHOD = "exact-piecewise-affine-triangular-integration/v1"
BOUNDED_REQUEST = "scicert-continuous-history-request/3"
BOUNDED_RESULT = "scicert-continuous-history-result/3"
BOUNDED_METHOD = "integrated-affine-triangular-likelihood-envelopes/v1"
LAW = "independent-triangular-errors-conditional-on-history-and-shared-nuisance/v1"
Q = Fraction
ZERO = (Q(0), Q(0))
_budget = ContextVar("continuous_history_budget")


def _fields(obj, expected, code):
    require(type(obj) is dict and set(obj) == set(expected), code)
    return obj


def _read(raw):
    require(type(raw) is bytes and len(raw) <= 1_000_000, "CONTINUOUS_HISTORY_BYTES")
    return decode(raw, _budget.get().limits)


def _q(value):
    return rational(value, min(128, _budget.get().limits.input_integer_bits))


def _bound(value):
    budget = _budget.get()
    bits = max(abs(value.numerator).bit_length(), value.denominator.bit_length())
    budget.arithmetic_peak_bits = max(budget.arithmetic_peak_bits, bits)
    require(bits <= min(8192, budget.limits.arithmetic_bits), "ARITHMETIC_LIMIT")
    return value


def _text_q(value):
    _bound(value)
    try:
        text = format_q(value)
    except ValueError as exc:
        raise VerificationError("ARITHMETIC_LIMIT") from exc
    require(len(text) <= _budget.get().limits.string_chars, "STRING_LIMIT")
    return text


def _expand(interval, radius):
    return _bound(interval[0] - radius), _bound(interval[1] + radius)


def _add(a, b):
    return _bound(a[0] + b[0]), _bound(a[1] + b[1])


def _mul(a, b):
    p = [x * y for x in a for y in b]
    return _bound(min(p)), _bound(max(p))


def _scale(a, v):
    return _mul(a, (v, v))


def _hull(a, b):
    return b if a is None else (min(a[0], b[0]), max(a[1], b[1]))


def _wire(a):
    return None if a is None else [_text_q(a[0]), _text_q(a[1])]


def _unit(value):
    require(type(value) is str and 0 < len(value) <= 64, "CONTINUOUS_HISTORY_UNIT")
    return value


def _names(values, maximum):
    return (type(values) is list and 1 <= len(values) <= maximum and
            all(type(i) is str and 0 < len(i) <= 96 for i in values) and len(set(values)) == len(values))


def _terms(raw, dimensions):
    require(type(raw) is list and 1 <= len(raw) <= 24, "CONTINUOUS_HISTORY_POLYNOMIAL")
    terms = {}
    for term in raw:
        _fields(term, ("powers", "coefficient"), "CONTINUOUS_HISTORY_POLYNOMIAL")
        exponents = term["powers"]
        require(type(exponents) is list and len(exponents) == dimensions and all(
            type(p) is int and 0 <= p <= 6 for p in exponents) and sum(exponents) <= 6,
            "CONTINUOUS_HISTORY_POLYNOMIAL")
        key = tuple(exponents)
        require(key not in terms, "CONTINUOUS_HISTORY_REPEATED_TERM")
        terms[key] = _q(term["coefficient"])
    return terms


def _error_bounds(row):
    approximation = _q(row["approximation_error"])
    structural = _q(row["structural_discrepancy"])
    require(min(approximation, structural) >= 0, "CONTINUOUS_HISTORY_ERROR")
    return approximation, structural


def _powers(cell):
    powers = []
    for lo, hi in cell:
        axis = [(Q(1), Q(1))]
        for p in range(1, 7):
            endpoints = (lo ** p, hi ** p)
            minimum = Q(0) if p % 2 == 0 and lo <= 0 <= hi else min(endpoints)
            axis.append((minimum, max(endpoints)))
        powers.append(axis)
    return powers


@dataclass(frozen=True)
class Response:
    terms: dict
    approximation: Fraction
    structural: Fraction

    def enclose(self, powers):
        result = ZERO
        for term, coefficient in self.terms.items():
            value = (coefficient, coefficient)
            for index, p in enumerate(term):
                value = _mul(value, powers[index][p])
            result = _add(result, value)
        return _expand(result, self.approximation + self.structural)

    def error_bounds(self):
        return {"approximation_error": _text_q(self.approximation),
                "structural_discrepancy": _text_q(self.structural)}


def _response(spec, latent, axes, unit):
    _fields(spec, ("unit", "terms", "latent_gain", "approximation_error", "structural_discrepancy"),
            "CONTINUOUS_HISTORY_RESPONSE")
    require(spec["unit"] == unit, "CONTINUOUS_HISTORY_UNIT")
    terms, gain = _terms(spec["terms"], axes), _q(spec["latent_gain"])
    # Combine exact coefficients first: the same latent nuisance can cancel
    # the direct term even when both are highly variable over a box.
    for powers, coefficient in latent.terms.items():
        terms[powers] = terms.get(powers, Q(0)) + gain * coefficient
    approx, structural = _error_bounds(spec)
    return Response(terms, _bound(approx + abs(gain) * latent.approximation),
                    _bound(structural + abs(gain) * latent.structural))


def _triangular(output, measured, bandwidth):
    lo, hi = output
    far = max(abs(measured - lo), abs(measured - hi))
    near = max(Q(0), lo - measured, measured - hi)
    return max(Q(0), bandwidth - far) / bandwidth ** 2, max(Q(0), bandwidth - near) / bandwidth ** 2


def _parse(model, observations, request):
    m, o, r = map(_read, (model, observations, request))
    request_fields = {"format", "model", "observations", "axes", "histories", "target", "target_unit",
                      "channels", "likelihood", "event", "history_priors", "max_depth", "posterior_tolerance"}
    require(type(r) is dict and type(r.get("format")) is str, "CONTINUOUS_HISTORY_REQUEST")
    version = r["format"]
    if version in (EXACT_REQUEST, BOUNDED_REQUEST):
        request_fields.remove("max_depth")
        request_fields.add("integration_method")
        method = EXACT_METHOD if version == EXACT_REQUEST else BOUNDED_METHOD
        require(r.get("integration_method") == method, "UNSUPPORTED_HISTORY_INTEGRATION")
    optional_fields = {"temporal_order", "withheld_channels"}
    require(type(r) is dict and request_fields <= set(r) <= request_fields | optional_fields,
            "CONTINUOUS_HISTORY_REQUEST")
    require(version in (REQUEST, EXACT_REQUEST, BOUNDED_REQUEST) and r["model"] == raw_digest(model) and
            r["observations"] == raw_digest(observations), "CONTINUOUS_HISTORY_SOURCE_BINDING")
    _fields(m, ("format", "axes", "axis_order", "target", "target_unit", "histories", "nuisance_prior"),
            "CONTINUOUS_HISTORY_MODEL")
    _fields(o, ("format", "channels"), "CONTINUOUS_HISTORY_OBSERVATIONS")
    require(m["format"] == MODEL and o["format"] == OBSERVATIONS and r["likelihood"] == LAW and
            m["nuisance_prior"] == "uniform-product-on-declared-box/v1", "UNSUPPORTED_CONTINUOUS_HISTORY_LAW")
    names = r["histories"]
    require(_names(names, 8) and _names(r["axes"], 2) and _names(r["channels"], 8)
            and type(r["target"]) is str and r["target"] and r["target"] == m["target"]
            and _unit(r["target_unit"]) == m["target_unit"], "CONTINUOUS_HISTORY_TARGET")
    require(type(m["histories"]) is dict and set(m["histories"]) == set(names)
            and type(m["axes"]) is dict and set(m["axes"]) == set(r["axes"])
            and m["axis_order"] == r["axes"], "CONTINUOUS_HISTORY_INVENTORY")
    axes = []
    for name in r["axes"]:
        axis = _fields(m["axes"][name], ("unit", "lower", "upper"), "CONTINUOUS_HISTORY_AXIS")
        _unit(axis["unit"])
        lo, hi = _q(axis["lower"]), _q(axis["upper"])
        require(lo < hi, "CONTINUOUS_HISTORY_AXIS")
        axes.append((lo, hi))
    require(type(o["channels"]) is dict and set(o["channels"]) == set(r["channels"]),
            "CONTINUOUS_HISTORY_OBSERVATION_INVENTORY")
    withheld = r.get("withheld_channels", [])
    require(("withheld_channels" not in r or _names(withheld, 8)) and
            set(withheld) <= set(r["channels"]), "CONTINUOUS_HISTORY_WITHHELD_CHANNELS")
    channels, missing = {}, []
    for name in r["channels"]:
        row = _fields(o["channels"][name], ("unit", "value", "bandwidth"), "CONTINUOUS_HISTORY_OBSERVATION")
        unit, width = _unit(row["unit"]), _q(row["bandwidth"])
        require(width > 0, "CONTINUOUS_HISTORY_BANDWIDTH")
        if name not in withheld and row["value"] is None:
            missing.append(name)
        channels[name] = (unit, None if row["value"] is None else _q(row["value"]), width)
    ordering = None
    if "temporal_order" in r:
        ordering = r["temporal_order"]
        _fields(ordering, ("first", "second", "unit"), "CONTINUOUS_HISTORY_TEMPORAL_ORDER")
        first, second = ordering["first"], ordering["second"]
        require(type(first) is str and type(second) is str and
                first in channels and second in channels and first != second and
                channels[first][0] == channels[second][0] == _unit(ordering["unit"]),
                "CONTINUOUS_HISTORY_TEMPORAL_ORDER")
        ordering = first, second
    histories = {}
    for name in names:
        h = _fields(m["histories"][name], ("latent", "target", "outputs"), "CONTINUOUS_HISTORY_HYPOTHESIS")
        field = _fields(h["latent"], ("terms", "approximation_error", "structural_discrepancy"),
                        "CONTINUOUS_HISTORY_LATENT")
        latent = Response(_terms(field["terms"], len(axes)), *_error_bounds(field))
        require(type(h["outputs"]) is dict and set(h["outputs"]) == set(channels), "CONTINUOUS_HISTORY_OUTPUTS")
        histories[name] = (_response(h["target"], latent, len(axes), r["target_unit"]),
                           {k: _response(h["outputs"][k], latent, len(axes), channel[0])
                            for k, channel in channels.items()})
    event = _fields(r["event"], ("lower", "upper"), "CONTINUOUS_HISTORY_TARGET_EVENT")
    event = _q(event["lower"]), _q(event["upper"])
    require(event[0] <= event[1], "CONTINUOUS_HISTORY_TARGET_EVENT")
    priors = r["history_priors"]
    require(type(priors) is dict and _names(list(priors), 8), "CONTINUOUS_HISTORY_PRIORS")
    result = {}
    for scenario, weights in priors.items():
        require(type(weights) is dict and set(weights) == set(names), "CONTINUOUS_HISTORY_PRIORS")
        values = {h: _q(v) for h, v in weights.items()}
        require(all(x >= 0 for x in values.values()) and sum(values.values()) == 1, "CONTINUOUS_HISTORY_PRIORS")
        result[scenario] = values
    depth = r.get("max_depth", 0)
    require(type(depth) is int and 0 <= depth <= 12 and (2 ** (depth * len(axes))) * len(names) <= 32768,
            "RESOURCE_LIMIT")
    tolerance = _q(r["posterior_tolerance"])
    require(0 <= tolerance <= 1, "CONTINUOUS_HISTORY_TOLERANCE")
    return r, axes, histories, channels, missing, event, result, depth, tolerance, ordering, withheld


def _response_difference(left, right):
    """Enclose left-right without discarding shared latent cancellations."""
    terms = {power: _bound(left.terms.get(power, Q(0)) - right.terms.get(power, Q(0)))
             for power in left.terms.keys() | right.terms.keys()}
    return Response(terms, _bound(left.approximation + right.approximation),
                    _bound(left.structural + right.structural))


def _integrate(axes, histories, channels, event, depth, budget, ordering, withheld):
    n = 2 ** depth
    partition = [[(lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n) for i in range(n)] for lo, hi in axes]
    mass = Q(1, n ** len(axes))
    totals = {name: {"evidence": ZERO, "event": ZERO, "complement": ZERO, "moment": ZERO, "support": None,
                     "order": ZERO, "order_complement": ZERO, "tie_possible": False,
                     "prediction_moments": {k: ZERO for k in withheld},
                     "prediction_supports": {k: None for k in withheld}} for name in histories}
    differences = None if ordering is None else {
        name: _response_difference(outputs[ordering[1]], outputs[ordering[0]])
        for name, (_, outputs) in histories.items()}
    for cell in product(*partition):
        powers = _powers(cell)
        for name, (target, outputs) in histories.items():
            budget.tick()
            likelihood = (Q(1), Q(1))
            for k, (_, observed, width) in channels.items():
                if k not in withheld:
                    likelihood = _mul(likelihood, _triangular(outputs[k].enclose(powers), observed, width))
            if likelihood[1] == 0:
                continue
            target_range = target.enclose(powers)
            value = totals[name]
            value["support"] = _hull(value["support"], target_range)
            weight = _scale(likelihood, mass)
            value["evidence"] = _add(value["evidence"], weight)
            value["moment"] = _add(value["moment"], _mul(weight, target_range))
            for k in withheld:
                prediction = outputs[k].enclose(powers)
                value["prediction_moments"][k] = _add(
                    value["prediction_moments"][k], _mul(weight, prediction))
                value["prediction_supports"][k] = _hull(value["prediction_supports"][k], prediction)
            inside = event[0] <= target_range[0] and target_range[1] <= event[1]
            outside = target_range[1] < event[0] or event[1] < target_range[0]
            if not outside:
                value["event"] = _add(value["event"], weight if inside else (Q(0), weight[1]))
            if not inside:
                value["complement"] = _add(value["complement"], weight if outside else (Q(0), weight[1]))
            if differences is not None:
                # Positive second-minus-first means first strictly precedes second.
                lag = differences[name].enclose(powers)
                value["tie_possible"] |= lag[0] <= 0 <= lag[1]
                before, not_before = lag[0] > 0, lag[1] <= 0
                if not not_before:
                    value["order"] = _add(value["order"], weight if before else (Q(0), weight[1]))
                if not before:
                    value["order_complement"] = _add(
                        value["order_complement"], weight if not_before else (Q(0), weight[1]))
    return totals


def _probability(part, other):
    # x/(x+y) is increasing in x and decreasing in y. Shared occurrences of
    # the numerator are never treated as independent denominator errors.
    lower, upper = conditional_probability_band(part, other)
    return _bound(lower), _bound(upper)


def _posterior_mean(moment, evidence, support):
    if evidence[0] == 0:
        return None
    mean = _mul(moment, (_bound(1 / evidence[1]), _bound(1 / evidence[0])))
    return max(mean[0], support[0]), min(mean[1], support[1])


def _posterior(totals, prior, ordering, withheld):
    weighted = {h: _scale(row["evidence"], prior[h]) for h, row in totals.items()}
    evidence = ZERO
    for weight in weighted.values():
        evidence = _add(evidence, weight)
    report = {"prior": {h: _text_q(w) for h, w in prior.items()}, "normalizer": _wire(evidence),
              "history_probabilities": None, "target_event_probability": None, "target_posterior_mean": None}
    order_fields = {"order": "temporal_order_probability"} if ordering is not None else {}
    if ordering is not None and all("reverse_order" in row for row in totals.values()):
        order_fields.update(reverse_order="reverse_temporal_order_probability", tie="temporal_tie_probability")
    for field in order_fields.values():
        report[field] = None
    if withheld:
        report["withheld_prediction_means"] = None
    if evidence[0] == 0:
        report["status"] = "ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        return report, None
    probabilities = {}
    for h, weight in weighted.items():
        # Both endpoints are sums of the corresponding endpoints of all weights.
        others = _bound(evidence[0] - weight[0]), _bound(evidence[1] - weight[1])
        probabilities[h] = _probability(weight, others)
    event, outside, moment, support = ZERO, ZERO, ZERO, None
    order_masses = {name: (ZERO, ZERO) for name in order_fields}
    prediction_moments = {k: ZERO for k in withheld}
    prediction_supports = {k: None for k in withheld}
    for h, row in totals.items():
        p = prior[h]
        event = _add(event, _scale(row["event"], p))
        outside = _add(outside, _scale(row["complement"], p))
        moment = _add(moment, _scale(row["moment"], p))
        for k in withheld:
            prediction_moments[k] = _add(
                prediction_moments[k], _scale(row["prediction_moments"][k], p))
            if p and row["prediction_supports"][k] is not None:
                prediction_supports[k] = _hull(prediction_supports[k], row["prediction_supports"][k])
        for name, (part, other) in order_masses.items():
            order_masses[name] = (_add(part, _scale(row[name], p)),
                                  _add(other, _scale(row[name + "_complement"], p)))
        if p and row["support"] is not None:
            support = _hull(support, row["support"])
    event_p = _probability(event, outside)
    order_probabilities = {order_fields[k]: _probability(*masses) for k, masses in order_masses.items()}
    mean = _posterior_mean(moment, evidence, support)
    report.update(status="BOUNDED", history_probabilities={h: _wire(x) for h, x in probabilities.items()},
                  target_event_probability=_wire(event_p), target_posterior_mean=_wire(mean))
    if withheld:
        report["withheld_prediction_means"] = {
            k: _wire(_posterior_mean(prediction_moments[k], evidence, prediction_supports[k]))
            for k in withheld}
    report.update({field: _wire(probability) for field, probability in order_probabilities.items()})
    widths = [v[1] - v[0] for v in (*probabilities.values(), event_p, *order_probabilities.values())]
    return report, max(widths)


def _support_components(totals, prior):
    pieces = []
    for name, row in totals.items():
        if prior[name] and row["evidence"][1] > 0 and row["support"] is not None:
            pieces.extend(row.get("support_components", (row["support"],)))
    return [_wire(piece) for piece in union(pieces)]


def _exact_posterior(totals, prior, ordering, withheld):
    """Preserve support gaps within a calibration curve and across histories."""
    report, width = _posterior(totals, prior, ordering, withheld)
    # The exterior breakpoints of a triangular density can have zero density.
    report["target_support_closure"] = _support_components(totals, prior) if width is not None else None
    return report, width


def _bounded_posterior(totals, prior, ordering, withheld):
    report, width = _posterior(totals, prior, ordering, withheld)
    report["target_support_outer_enclosure"] = _support_components(totals, prior) or None
    return report, width


def _evaluate_parsed(model, request, observations, budget, parsed):
    budget.tick()
    r, axes, histories, channels, missing, event, priors, max_depth, tolerance, ordering, withheld = parsed
    exact = r["format"] == EXACT_REQUEST
    bounded = r["format"] == BOUNDED_REQUEST
    version = {REQUEST: RESULT, EXACT_REQUEST: EXACT_RESULT, BOUNDED_REQUEST: BOUNDED_RESULT}[r["format"]]
    result = {"format": version, "model": raw_digest(model), "request": raw_digest(request),
              "observations": raw_digest(observations), "target": r["target"], "target_unit": r["target_unit"],
              "shared_axes": r["axes"], "law": LAW, "target_event": r["event"],
              "nuisance_prior": "uniform-product-on-declared-box/v1",
              "posterior_probability_tolerance": r["posterior_tolerance"],
              "propagated_error_bounds": {
                  h: {"target": target.error_bounds(), "channels": {k: v.error_bounds() for k, v in outputs.items()}}
                  for h, (target, outputs) in histories.items()},
              "conditional_on_submitted_history_family": True, "empirical_coverage_established": False,
              "empirical_prior_or_likelihood_validity_established": False,
              "unique_chronology_established": False, "causal_identification_established": False,
              "training_reward_eligible": False, "native_verification_established": False, "refinement": []}
    if withheld:
        result.update(withheld_channels=withheld, withheld_observations_used_in_likelihood=False)
    if ordering is not None:
        result["temporal_order"] = {
            "first": ordering[0], "second": ordering[1], "unit": r["temporal_order"]["unit"],
            "relation": "first-response-strictly-before-second-response/v1", "direction_established": False}
        if exact or bounded:
            result["temporal_order"]["almost_sure_relation"] = None
    if exact:
        from . import affine_history_integrals
        if missing:
            affine_history_integrals.check_profile(histories)
        result["integration_method"] = EXACT_METHOD
    elif bounded:
        from . import bounded_affine_history_integrals
        if missing:
            bounded_affine_history_integrals.check_profile(histories)
        result.update(integration_method=BOUNDED_METHOD, discrepancy_probability_law_assumed=False)
    if missing:
        return {**result, "status": "OPEN", "reason": "MISSING_OBSERVATIONS", "missing_channels": missing,
                "posteriors": None, "histories": None, "compatible_target_outer_hull": None,
                "possibly_compatible_histories": None, "mechanism_ambiguous": None, "probability_tolerance_met": False}
    for depth in range(max_depth + 1):
        if exact:
            totals, counts = affine_history_integrals.integrate(axes, histories, channels, event, budget, ordering, withheld)
            refinement = {"positive_mass_cells_by_history": counts}
        elif bounded:
            totals, counts = bounded_affine_history_integrals.integrate(
                axes, histories, channels, event, budget, withheld, ordering=ordering)
            refinement = {"positive_envelope_cells_by_history": counts}
        else:
            totals = _integrate(axes, histories, channels, event, depth, budget, ordering, withheld)
            refinement = {"depth": depth, "cells_per_history": 2 ** (depth * len(axes))}
        posteriors, widths = {}, []
        summarize = {REQUEST: _posterior, EXACT_REQUEST: _exact_posterior,
                     BOUNDED_REQUEST: _bounded_posterior}[r["format"]]
        for name, prior in priors.items():
            posteriors[name], width = summarize(totals, prior, ordering, withheld)
            widths.append(width)
        largest = max(widths) if all(w is not None for w in widths) else None
        refinement["max_probability_width"] = None if largest is None else _text_q(largest)
        refinement["max_evidence_width"] = _text_q(max(
            row["evidence"][1] - row["evidence"][0] for row in totals.values()))
        if withheld:
            prediction_widths = [bounds[1] - bounds[0] for p in posteriors.values()
                                 if p["withheld_prediction_means"] is not None
                                 for wire in p["withheld_prediction_means"].values()
                                 for bounds in [tuple(map(Q, wire))]]
            refinement["max_withheld_prediction_mean_width"] = (
                _text_q(max(prediction_widths)) if prediction_widths else None)
        result["refinement"].append(refinement)
        if all(row["evidence"][1] == 0 for row in totals.values()):
            break
    retained = sorted(h for h, row in totals.items() if row["support"] is not None)
    support = None
    for h in retained:
        support = _hull(support, totals[h]["support"])
    history_reports = {}
    for h, row in totals.items():
        report = {"evidence": _wire(row["evidence"]), "event_evidence": _wire(row["event"]),
                  "target_first_moment": _wire(row["moment"]),
                  "compatible_target_outer_hull": _wire(row["support"])}
        if withheld:
            report["withheld_posterior_means"] = {
                k: _wire(_posterior_mean(row["prediction_moments"][k], row["evidence"],
                                         row["prediction_supports"][k])) for k in withheld}
            report["withheld_prediction_outer_hulls"] = {
                k: _wire(row["prediction_supports"][k]) for k in withheld}
        history_reports[h] = report
    result.update(histories=history_reports, possibly_compatible_histories=retained,
                  compatible_target_outer_hull=_wire(support), mechanism_ambiguous=len(retained) > 1,
                  posteriors=posteriors, probability_tolerance_met=largest is not None and largest <= tolerance)
    if ordering is not None and (exact or bounded):
        for field, relation in (("temporal_order_probability", "first-before-second"),
                                ("reverse_temporal_order_probability", "second-before-first"),
                                ("temporal_tie_probability", "equal")):
            if all(p["status"] == "BOUNDED" and p[field] == ["1/1", "1/1"] for p in posteriors.values()):
                result["temporal_order"].update(almost_sure_relation=relation, direction_established=relation != "equal")
                break
    elif ordering is not None and all(p["status"] == "BOUNDED" for p in posteriors.values()):
        forward = all(p["temporal_order_probability"] == ["1/1", "1/1"] for p in posteriors.values())
        reverse = all(p["temporal_order_probability"] == ["0/1", "0/1"] for p in posteriors.values()) and all(
            not totals[h]["tie_possible"] for prior in priors.values() for h, weight in prior.items() if weight)
        result["temporal_order"]["direction_established"] = forward or reverse
    if not retained:
        result.update(status="OPEN", reason="OBSERVATIONS_INCOMPATIBLE_WITH_ALL_HISTORIES")
    elif any(s["status"] != "BOUNDED" for s in posteriors.values()):
        result.update(status="OPEN", reason="NORMALIZER_NOT_PROVEN_POSITIVE_FOR_EVERY_PRIOR")
    elif largest > tolerance:
        result.update(status="OPEN", reason="PROBABILITY_TOLERANCE_NOT_MET")
    else:
        result.update(status="BOUNDED", reason="EXACT_CONDITIONAL_INTEGRALS" if exact else "CONDITIONAL_INTEGRAL_ENCLOSURES")
    budget.tick()
    return result


def evaluate_continuous_history(model: bytes, *, request: bytes, observations: bytes,
                                budget: Budget | None = None) -> dict:
    """Enclose inverse and explicitly withheld predictive quantities.

    The caller supplies an independently selected request binding both original
    inputs. The integrals use uniform nuisance probability mass. Each level
    bisects every axis for a version 1 request. Version 2 selects exact rational
    integration of error-free affine responses under the same triangular law.
    Version 3 integrates upper and lower likelihoods for affine nominal
    responses with bounded approximation and structural errors.
    Withheld observation values never enter likelihoods;
    their responses are integrated with the fitted-channel weights instead.
    The requested tolerance applies to posterior history, event, and any
    requested strict temporal-order probabilities. Ordering uses the difference
    of two responses on the same cell, preserving shared latent cancellation
    and adding their error bounds. Approximation and discrepancy intervals can
    persist at every resolution. Compatible outer hulls need not be sharp or
    connected, and neither predictions nor refinement establish empirical
    prior validity, a unique chronology, or empirical coverage.
    """
    budget = Budget() if budget is None else budget
    require(isinstance(budget, Budget), "CONTINUOUS_HISTORY_BUDGET")
    token = _budget.set(budget)
    try:
        return _evaluate_parsed(model, request, observations, budget, _parse(model, observations, request))
    finally:
        _budget.reset(token)
