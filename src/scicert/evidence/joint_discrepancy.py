"""Sharp affine identification with a shared Lipschitz structural discrepancy.

At each registered scalar regime, physical response equals the nominal response
plus a bounded numerical error and the structural discrepancy. Adjacent
discrepancy differences characterize interpolation by a Lipschitz function.
Readings share an instrument residual and, where declared, a calibration-group offset.
"""
from collections.abc import Mapping
from fractions import Fraction
import re

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type, q
from ..core.store import StoredAttachments
from ..numerics import affine_projection, closed_intervals
from .affine_worlds import _wire_fraction


FORMAT = "scicert-joint-discrepancy-model/1"
REQUEST = "scicert-joint-discrepancy-request/1"
OBSERVATION = "scicert-joint-discrepancy-reading/1"
PROFILE = "joint-lipschitz-discrepancy/v1"
ZERO = Fraction()
ONE = Fraction(1)
MAX_SITES = 16
MAX_INSTRUMENTS = 16
MAX_HISTORIES = 16
MAX_READINGS = 64
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def _fields(value, names, code):
    require(type(value) is dict and set(value) == set(names), code)


def _label(value, code):
    require(type(value) is str and bool(value.strip()) and len(value) <= 128, code)


def _inventory(value, limit, code):
    require(type(value) is dict and 1 <= len(value) <= limit, code)
    for name in value:
        _label(name, code)


def _interval(value, budget, code):
    require(type(value) is list and len(value) == 2, code)
    lo, hi = (q(entry, budget) for entry in value)
    require(lo <= hi, code)
    return lo, hi


def _calibration_groups(raw, instruments, budget):
    code = "DISCREPANCY_CALIBRATION_GROUP"
    require(type(raw) is dict and len(raw) <= MAX_INSTRUMENTS, code)
    bounds, membership = {}, {}
    for name, group in raw.items():
        _label(name, code)
        _fields(group, ("common_bias", "instruments"), code)
        roster = group["instruments"]
        require(type(roster) is list and 1 <= len(roster) <= len(instruments), code)
        bounds["common_calibration_bias", name] = _interval(group["common_bias"], budget, code)
        for instrument in roster:
            require(type(instrument) is str and instrument in instruments and instrument not in membership, code)
            membership[instrument] = name
    return bounds, membership


def _roster(fit, confirmation):
    require(type(fit) is list and fit and type(confirmation) is list
            and len(fit) + len(confirmation) <= MAX_READINGS, "DISCREPANCY_ROSTER")
    roster = fit + confirmation
    require(all(type(key) is str and _DIGEST.fullmatch(key) for key in roster)
            and len(set(roster)) == len(roster), "DISCREPANCY_ROSTER")


def _readings(fit, confirmation, attachments, quantity_type, sites, instruments, budget):
    require(isinstance(attachments, (Mapping, StoredAttachments)), "DISCREPANCY_READINGS_REQUIRED")
    parsed = []
    names = set()
    remaining = budget.limits.bytes
    for role, keys in (("calibration", fit), ("confirmation", confirmation)):
        for key in keys:
            budget.tick()
            raw = (attachments.get_bounded(key, remaining) if isinstance(attachments, StoredAttachments)
                   else attachments.get(key))
            require(type(raw) is bytes, "DISCREPANCY_READING_REQUIRED")
            require(len(raw) <= remaining, "BYTE_LIMIT")
            remaining -= len(raw)
            require(raw_digest(raw) == key, "DISCREPANCY_READING_BINDING")
            row = decode(raw, budget.limits)
            _fields(row, ("format", "id", "site", "instrument", "quantity_type", "interval"),
                    "DISCREPANCY_READING_FIELDS")
            require(row["format"] == OBSERVATION, "DISCREPANCY_READING_FORMAT")
            name, site, instrument = (row[k] for k in ("id", "site", "instrument"))
            _label(name, "DISCREPANCY_READING_ID")
            require(name not in names, "DISCREPANCY_READING_ID")
            require(type(site) is str and site in sites and type(instrument) is str and instrument in instruments,
                    "DISCREPANCY_READING_CONTEXT")
            require(measure_type(row["quantity_type"]) == quantity_type, "DISCREPANCY_QUANTITY_TYPE")
            lo, hi = _interval(row["interval"], budget, "DISCREPANCY_READING_INTERVAL")
            names.add(name)
            parsed.append((role, name, site, instrument, lo, hi))
    return parsed


def _coefficients(variables, terms):
    return tuple(terms.get(variable, ZERO) for variable in variables)


def _add_band(rows, label, coefficients, lower, upper):
    rows[(*label, "upper")] = (coefficients, upper)
    rows[(*label, "lower")] = (tuple(-value for value in coefficients), -lower)


def _shared_rows(sites, bias_bounds, membership, lipschitz, variables, readings, budget):
    structural, calibration, confirmation = {}, {}, {}
    ordered = sorted(sites, key=sites.__getitem__)
    for left, right in zip(ordered, ordered[1:]):
        radius = budget.fraction(lipschitz * budget.fraction(sites[right] - sites[left]))
        vector = _coefficients(variables, {("discrepancy", right): ONE, ("discrepancy", left): -ONE})
        _add_band(structural, ("lipschitz", left, right), vector, -radius, radius)
    for variable, (lo, hi) in sorted(bias_bounds.items()):
        vector = _coefficients(variables, {variable: ONE})
        _add_band(structural, variable, vector, lo, hi)
    for role, name, site, instrument, lo, hi in readings:
        terms = {("physical", site): ONE, ("bias", instrument): ONE}
        if instrument in membership:
            terms["common_calibration_bias", membership[instrument]] = ONE
        vector = _coefficients(variables, terms)
        _add_band(calibration if role == "calibration" else confirmation, (role, name), vector, lo, hi)
    return structural, calibration, confirmation


def _nominal_rows(history, sites, variables, budget):
    _fields(history, ("mechanism", "nominal"), "DISCREPANCY_HISTORY_FIELDS")
    _label(history["mechanism"], "DISCREPANCY_MECHANISM")
    nominal = history["nominal"]
    require(type(nominal) is dict and nominal.keys() == sites.keys(), "DISCREPANCY_SITE_COVERAGE")
    rows = {}
    for site, row in sorted(nominal.items()):
        _fields(row, ("center", "numerical_error"), "DISCREPANCY_NOMINAL_FIELDS")
        center, error = (q(row[k], budget) for k in ("center", "numerical_error"))
        require(error >= 0, "DISCREPANCY_NUMERICAL_ERROR")
        vector = _coefficients(variables, {("physical", site): ONE, ("discrepancy", site): -ONE})
        _add_band(rows, ("numerical", site), vector,
                  budget.fraction(center - error), budget.fraction(center + error))
    return rows


def _weighted_rows(rows, weights, budget):
    return [{"constraint": list(label), "weight": _wire_fraction(weight, budget)}
            for label, weight in zip(rows, weights, strict=True) if weight]


def _projection(rows, variables, target, budget):
    certificate = affine_projection.project_or_exclude(
        tuple(rows.values()), len(variables), ZERO, target, budget=budget,
    )
    if "multipliers" in certificate:
        return None, {"target_interval": None,
                      "contradiction": _weighted_rows(rows, certificate["multipliers"], budget)}
    interval = certificate["lower"][0], certificate["upper"][0]
    witnesses = {}
    for side, (_, point, weights) in certificate.items():
        witnesses[side] = {
            "assignment": [{"role": role, "id": name, "value": _wire_fraction(value, budget)}
                           for (role, name), value in zip(variables, point, strict=True)],
            "dual": _weighted_rows(rows, weights, budget),
        }
    return interval, {"target_interval": [_wire_fraction(value, budget) for value in interval],
                      "endpoint_witnesses": witnesses}


def _phase(histories, mechanism, bounds, budget):
    retained = sorted(bounds)
    components = closed_intervals.union(bounds.values())
    mechanisms = sorted({mechanism[key] for key in retained})
    if not retained:
        identification = "empty-compatible-class"
    elif len(components) == 1 and components[0][0] == components[0][1]:
        identification = "point-model-conditional"
    else:
        identification = "set-model-conditional"
    return {
        "status": identification,
        "retained_histories": retained,
        "compatible_mechanisms": mechanisms,
        "mechanism_resolution": ("abstain" if len(mechanisms) > 1 else
                                 "single-compatible-mechanism" if mechanisms else "empty-compatible-class"),
        "target_set": [[_wire_fraction(lo, budget), _wire_fraction(hi, budget)] for lo, hi in components],
        "histories": histories,
    }


def verify_joint_discrepancy(source, *, request, attachments, budget=None):
    """Condition declared histories jointly and report sharp target sets."""
    budget = budget or Budget()
    require(type(source) is bytes and type(request) is bytes, "DISCREPANCY_ORIGINAL_BYTES")
    model, claim = (decode(raw, budget.limits) for raw in (source, request))
    model_fields = {"format", "regime_type", "quantity_type", "lipschitz", "sites", "instruments", "histories"}
    require(type(model) is dict and model_fields <= model.keys() <= model_fields | {"calibration_groups"},
            "DISCREPANCY_MODEL_FIELDS")
    _fields(claim, ("format", "source_sha256", "target_site", "target_type", "calibration", "confirmation"),
            "DISCREPANCY_REQUEST_FIELDS")
    require(model["format"] == FORMAT and claim["format"] == REQUEST, "DISCREPANCY_FORMAT")
    source_digest = raw_digest(source)
    require(claim["source_sha256"] == source_digest, "DISCREPANCY_MODEL_BINDING")
    measure_type(model["regime_type"])
    quantity_type = measure_type(model["quantity_type"])
    require(measure_type(claim["target_type"]) == quantity_type, "DISCREPANCY_QUANTITY_TYPE")
    lipschitz = q(model["lipschitz"], budget)
    require(lipschitz >= 0, "DISCREPANCY_LIPSCHITZ")
    _inventory(model["sites"], MAX_SITES, "DISCREPANCY_SITES")
    sites = {name: q(raw, budget) for name, raw in model["sites"].items()}
    require(len(set(sites.values())) == len(sites), "DISCREPANCY_DUPLICATE_REGIME")
    selected = claim["target_site"]
    require(type(selected) is str and selected in sites, "DISCREPANCY_TARGET_SITE")
    _inventory(model["instruments"], MAX_INSTRUMENTS, "DISCREPANCY_INSTRUMENTS")
    instruments = {name: _interval(raw, budget, "DISCREPANCY_INSTRUMENT_BIAS")
                   for name, raw in model["instruments"].items()}
    common_bounds, membership = _calibration_groups(model.get("calibration_groups", {}), instruments, budget)
    bias_bounds = {("bias", name): bounds for name, bounds in instruments.items()} | common_bounds
    _inventory(model["histories"], MAX_HISTORIES, "DISCREPANCY_HISTORIES")

    _roster(claim["calibration"], claim["confirmation"])
    readings = _readings(claim["calibration"], claim["confirmation"], attachments,
                         quantity_type, sites, instruments, budget)
    variables = tuple((role, name) for role in ("physical", "discrepancy") for name in sorted(sites))
    variables += tuple(sorted(bias_bounds))
    target = _coefficients(variables, {("physical", selected): ONE})
    structural, calibration, confirmation = _shared_rows(
        sites, bias_bounds, membership, lipschitz, variables, readings, budget,
    )

    before, after, pre_bounds, post_bounds, mechanisms = {}, {}, {}, {}, {}
    for name, history in sorted(model["histories"].items()):
        nominal = _nominal_rows(history, sites, variables, budget)
        mechanisms[name] = history["mechanism"]
        rows = {**structural, **nominal, **calibration}
        pre, before[name] = _projection(rows, variables, target, budget)
        if pre is None:
            after[name] = before[name]
            continue
        pre_bounds[name] = pre
        post, after[name] = (_projection({**rows, **confirmation}, variables, target, budget)
                             if confirmation else (pre, before[name]))
        if post is not None:
            post_bounds[name] = post
    result = {
        "status": "IDENTIFIED_SET_VERIFIED" if post_bounds else "OPEN",
        "source_sha256": source_digest,
        "request_sha256": raw_digest(request),
        "target_site": selected,
        "target_type": model["quantity_type"],
        "regime_type": model["regime_type"],
        "lipschitz_assumption": model["lipschitz"],
        "calibration_readings": claim["calibration"],
        "confirmation_readings": claim["confirmation"],
        "calibration_only": _phase(before, mechanisms, pre_bounds, budget),
        "conditioned_on_confirmation": _phase(after, mechanisms, post_bounds, budget),
        "target_set_scope": "exact-model-conditional-union-of-closed-intervals",
        "discrepancy_and_instrument_bias_jointly_constrained": True,
        "prospective_issuance_established": False,
        "empirical_stability_established": False,
        "causal_authority": "NOT_ESTABLISHED",
        "kernel_checked": False,
        "qualification_status": "NOT_QUALIFIED",
    }
    if "calibration_groups" in model:
        result["calibration_groups"] = model["calibration_groups"]
    return result
