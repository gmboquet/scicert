"""Fit-only conditional regional support from a bounded Lipschitz family."""

from fractions import Fraction as Q
from itertools import combinations
import re

from ..core.budget import Budget
from ..core.codec import decode, digest, raw_digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..core.types import unit_type
from . import affine_feasibility as feasible
from . import affine_projection as project
from .rational import format_q, rational as read


REQUEST = "scicert-regional-inverse-request/1"
RESULT = "scicert-regional-inverse-result/1"
ADOPTION_REPLAY = "scicert-regional-inverse-adoption-replay/1"
FIT_ORIGINAL = "scicert-regional-inverse-fit/1"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_NAME = re.compile(r"[A-Za-z0-9_.-]{1,96}")


def wire(value):
    require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096, "ARITHMETIC_LIMIT",
            "Regional inverse report rational exceeds its wire budget")
    return format_q(value)


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)


def _pin(value):
    require(type(value) is str and _PIN.fullmatch(value) is not None, "REGIONAL_INVERSE_PIN")
    return value


def _name(value):
    require(type(value) is str and _NAME.fullmatch(value) is not None, "REGIONAL_INVERSE_NAME")
    return value


def _list(value, low, high, code):
    require(type(value) is list and low <= len(value) <= high, code)
    return value


def _clock(value):
    require(type(value) is int and 0 <= value < 2**63, "REGIONAL_INVERSE_CLOCK")
    return value


def _band(value):
    lo, hi = map(read, _list(value, 2, 2, "REGIONAL_INVERSE_INTERVAL"))
    require(lo <= hi, "REGIONAL_INVERSE_INTERVAL")
    return lo, hi


def _unique(rows, parser, code):
    roster = {}
    for row in rows:
        name, value = parser(row)
        require(name not in roster, code)
        roster[name] = value
    return roster


def _feature(row):
    _fields(row, ("id", "unit", "scale_si"), "REGIONAL_INVERSE_FEATURE")
    unit_type(row["unit"])
    scale = read(row["scale_si"])
    require(scale > 0, "REGIONAL_INVERSE_FEATURE_SCALE")
    return _name(row["id"]), scale


def _quantity(row):
    _fields(row, ("id", "kind", "unit", "prior_si", "lipschitz_si"), "REGIONAL_INVERSE_QUANTITY")
    unit = unit_type(row["unit"])
    prior, slope = _band(row["prior_si"]), read(row["lipschitz_si"])
    require(row["kind"] in ("parameter", "opening_state") and slope >= 0, "REGIONAL_INVERSE_QUANTITY")
    return _name(row["id"]), (unit, prior, slope)


def _site(row, features, *, donor):
    shared = ("id", "support", "descriptor_original", "features_si")
    _fields(row, shared + (("fit_original",) if donor else ("opening_at_utc_s",)), "REGIONAL_INVERSE_SITE")
    _pin(row["support"])
    _pin(row["descriptor_original"])
    if donor:
        _pin(row["fit_original"])
    values = row["features_si"]
    require(type(values) is dict and values.keys() == features.keys(), "REGIONAL_INVERSE_FEATURE_ROSTER")
    return _name(row["id"]), {name: read(value) for name, value in values.items()}


def _constraint(row, quantities):
    _fields(row, ("id", "unit", "coefficients", "upper_si"), "REGIONAL_INVERSE_CONSTRAINT")
    unit = unit_type(row["unit"])
    coefficients = row["coefficients"]
    require(type(coefficients) is dict and bool(coefficients) and coefficients.keys() <= quantities.keys(),
            "REGIONAL_INVERSE_CONSTRAINT")
    require(all(quantities[key][0] == unit for key in coefficients), "REGIONAL_INVERSE_CONSTRAINT_UNIT")
    terms = {key: read(value) for key, value in coefficients.items()}
    require(any(terms.values()), "REGIONAL_INVERSE_CONSTRAINT")
    return _name(row["id"]), (terms, read(row["upper_si"]))


def _design(request):
    _fields(request, ("format", "subject", "topology_original", "regional_warrant", "fit_cutoff_utc_s",
                      "issue_utc_s", "features", "quantities", "target", "donors", "target_constraints"),
            "REGIONAL_INVERSE_REQUEST")
    require(request["format"] == REQUEST, "REGIONAL_INVERSE_REQUEST")
    for key in ("subject", "topology_original", "regional_warrant"):
        _pin(request[key])
    require(_clock(request["fit_cutoff_utc_s"]) <= _clock(request["issue_utc_s"]), "REGIONAL_INVERSE_CLOCK")
    features = _unique(_list(request["features"], 1, 12, "REGIONAL_INVERSE_FEATURES"), _feature,
                       "REGIONAL_INVERSE_FEATURE_DUPLICATE")
    quantities = _unique(_list(request["quantities"], 1, 16, "REGIONAL_INVERSE_QUANTITIES"), _quantity,
                         "REGIONAL_INVERSE_QUANTITY_DUPLICATE")
    target, target_features = _site(request["target"], features, donor=False)
    require(_clock(request["target"]["opening_at_utc_s"]) == request["issue_utc_s"],
            "REGIONAL_INVERSE_TARGET_OPENING_CLOCK")
    donor_rows = _list(request["donors"], 1, 12, "REGIONAL_INVERSE_DONORS")
    donor_features = _unique(donor_rows, lambda row: _site(row, features, donor=True), "REGIONAL_INVERSE_DUPLICATE_DONOR")
    source_pins = {row["fit_original"] for row in donor_rows}
    require(target not in donor_features and len(source_pins) == len(donor_rows), "REGIONAL_INVERSE_DUPLICATE_DONOR")
    constraints = _unique(_list(request["target_constraints"], 0, 24, "REGIONAL_INVERSE_CONSTRAINTS"),
                          lambda row: _constraint(row, quantities), "REGIONAL_INVERSE_CONSTRAINT_DUPLICATE")
    return features, quantities, target, {target: target_features, **donor_features}, constraints


def _admit(request, request_pin, proof_pin, reopen):
    if proof_pin is None:
        return {"status": "OPEN_REGIONAL_ADOPTION_REPLAY"}
    _pin(proof_pin)
    receipt = None if reopen is None else reopen(proof_pin, request_pin)
    if receipt is None:
        return {"status": "OPEN_REGIONAL_ADOPTION_REPLAY", "proof": proof_pin}
    _fields(receipt, ("format", "proof", "request", "topology_original", "regional_warrant", "checker",
                      "target_component", "target_latest_usable_utc_s", "design_latest_usable_utc_s",
                      "excluded_components", "excluded_lineage", "donors"), "REGIONAL_INVERSE_ADOPTION_REPLAY")
    require(receipt["format"] == ADOPTION_REPLAY and receipt["proof"] == proof_pin
            and receipt["request"] == request_pin and receipt["topology_original"] == request["topology_original"]
            and receipt["regional_warrant"] == request["regional_warrant"], "REGIONAL_INVERSE_ADOPTION_SUBJECT")
    _pin(receipt["checker"])
    excluded = {_pin(value) for value in _list(receipt["excluded_components"], 1, 1024, "REGIONAL_INVERSE_COMPONENTS")}
    require(_pin(receipt["target_component"]) in excluded, "REGIONAL_INVERSE_TARGET_COMPONENT")
    excluded_lineage = {_pin(value) for value in _list(receipt["excluded_lineage"], 0, 1024, "REGIONAL_INVERSE_LINEAGE")}
    donors = receipt["donors"]
    require(type(donors) is dict and donors.keys() == {row["id"] for row in request["donors"]},
            "REGIONAL_INVERSE_ADOPTION_DONORS")
    blocked = {}
    seen_lineage = set()
    for row in request["donors"]:
        donor = donors[row["id"]]
        _fields(donor, ("component", "fit_original", "role", "event_end_utc_s",
                        "latest_usable_utc_s", "lineage"), "REGIONAL_INVERSE_DONOR_REPLAY")
        require(donor["fit_original"] == row["fit_original"], "REGIONAL_INVERSE_FIT_SUBJECT")
        lineage = {_pin(value) for value in _list(donor["lineage"], 1, 512, "REGIONAL_INVERSE_LINEAGE")}
        require({row["fit_original"], row["descriptor_original"]} <= lineage, "REGIONAL_INVERSE_REQUIRED_LINEAGE")
        end, usable = _clock(donor["event_end_utc_s"]), _clock(donor["latest_usable_utc_s"])
        reasons = []
        if donor["role"] not in ("training", "calibration"):
            reasons.append("OUTSIDE_FIT_ONLY_CAPABILITY")
        if _pin(donor["component"]) in excluded or lineage & excluded_lineage:
            reasons.append("CONNECTED_OR_SHARED_HELD_LINEAGE")
        if not end <= usable <= request["fit_cutoff_utc_s"]:
            reasons.append("FIT_SUPPORT_NOT_READY_AT_CUTOFF")
        if reasons:
            blocked[row["id"]] = reasons
        seen_lineage.update(lineage)
    design_ready = _clock(receipt["design_latest_usable_utc_s"]) <= request["fit_cutoff_utc_s"]
    if _clock(receipt["target_latest_usable_utc_s"]) > request["issue_utc_s"]:
        blocked[request["target"]["id"]] = ["TARGET_DESCRIPTOR_NOT_READY_AT_ISSUE"]
    return {"status": "OPEN_REGIONAL_ROSTER" if blocked or not design_ready else "REOPENED_FIT_ONLY_REGIONAL_ROSTER",
            "proof": proof_pin, "checker": receipt["checker"], "blocked": blocked,
            "design_ready_at_fit_cutoff": design_ready,
            "declared_fit_lineage": sorted(seen_lineage), "topology": receipt["topology_original"]}


def _fits(request, quantities, access):
    observed, missing = {}, {}
    for row in request["donors"]:
        name, pin = row["id"], row["fit_original"]
        original = None if access is None else access(pin)
        if original is None:
            missing[name] = list(quantities)
            continue
        require(type(original) is bytes and raw_digest(original) == pin, "REGIONAL_INVERSE_FIT_ORIGINAL")
        document = decode(original)
        _fields(document, ("format", "entity", "support", "bounds"), "REGIONAL_INVERSE_FIT")
        require(document["format"] == FIT_ORIGINAL and document["entity"] == name
                and document["support"] == row["support"], "REGIONAL_INVERSE_FIT_SUBJECT")
        bounds = document["bounds"]
        require(type(bounds) is dict and bounds.keys() <= quantities.keys(), "REGIONAL_INVERSE_FIT_COORDINATES")
        for key, value in bounds.items():
            _fields(value, ("unit", "band_si"), "REGIONAL_INVERSE_FIT_COORDINATE")
            require(unit_type(value["unit"]) == quantities[key][0], "REGIONAL_INVERSE_FIT_UNIT")
            observed[name, key] = _band(value["band_si"])
        absent = [key for key in quantities if key not in bounds]
        if absent:
            missing[name] = absent
    return observed, missing


def _problem(features, quantities, target, sites, constraints, observed, budget):
    keys = [(site, key) for site in sites for key in quantities]
    offsets = {key: i for i, key in enumerate(keys)}
    inequalities, origins = [], []

    def add(terms, upper, kind, **source):
        budget.tick(len(keys))
        row = [Q(0)] * len(keys)
        for key, value in terms.items():
            row[offsets[key]] = budget.fraction(value)
        inequalities.append((tuple(row), budget.fraction(upper)))
        origins.append({"kind": kind, **source})

    for site, name in keys:
        _, (lo, hi), _ = quantities[name]
        add({(site, name): Q(1)}, hi, "physical_prior", site=site, quantity=name, side="upper")
        add({(site, name): Q(-1)}, -lo, "physical_prior", site=site, quantity=name, side="lower")
        if (site, name) in observed:
            lo, hi = observed[site, name]
            add({(site, name): Q(1)}, hi, "fit_band", site=site, quantity=name, side="upper")
            add({(site, name): Q(-1)}, -lo, "fit_band", site=site, quantity=name, side="lower")
    for left, right in combinations(sites, 2):
        distance = sum((budget.fraction(abs(sites[left][key] - sites[right][key]) / scale)
                        for key, scale in features.items()), Q(0))
        for name, (_, _, slope) in quantities.items():
            margin = budget.fraction(slope * distance)
            for first, second in ((left, right), (right, left)):
                add({(first, name): Q(1), (second, name): Q(-1)}, margin, "regional_lipschitz",
                    left=first, right=second, quantity=name, distance=wire(distance))
    for key, (coeff, maximum) in constraints.items():
        add({(target, name): q for name, q in coeff.items()}, maximum, "physical_target_constraint", constraint=key)
    return keys, offsets, inequalities, origins


def _joint_witness(point, keys):
    return [{"entity": site, "quantity": name, "value_si": wire(value)}
            for (site, name), value in zip(keys, point, strict=True)]


def _weights(multipliers, origins):
    return [{"constraint_index": i, "origin": origin, "weight": wire(weight)}
            for i, (weight, origin) in enumerate(zip(multipliers, origins, strict=True)) if weight]


def _solve(problem, target, quantities, budget, result):
    keys, offsets, rows, origins = problem
    dimension = len(keys)
    result["latent_order"] = [{"entity": site, "quantity": name} for site, name in keys]
    result["joint_inequalities"] = [
        {"nonzero_coefficients": [[i, wire(q)] for i, q in enumerate(coefficients) if q],
         "upper_si": wire(bound), "origin": origin}
        for (coefficients, bound), origin in zip(rows, origins, strict=True)
    ]
    evidence = feasible.solve(rows, dimension, budget=budget)
    if "multipliers" in evidence:
        result.update(status="INFEASIBLE_CONDITIONAL_MODEL",
                      infeasibility_witness=_weights(evidence["multipliers"], origins))
        return
    result["feasible_witness"] = _joint_witness(evidence["point"], keys)
    for name, (unit, _, _) in quantities.items():
        objective = [Q(0)] * dimension
        objective[offsets[target, name]] = Q(1)
        interval = project.project(rows, dimension, Q(0), objective, budget=budget)
        endpoints = {edge: {"value_si": wire(value), "witness": _joint_witness(point, keys),
                            "dual": _weights(weights, origins)}
                     for edge, (value, point, weights) in interval.items()}
        result["projections"][name] = {"unit": list(unit), "endpoints": endpoints, "objective_gap_si": "0/1",
                                      "nonunique": interval["lower"][0] < interval["upper"][0]}
    result["status"] = ("OPEN_MISSING_FIT_COORDINATES" if result["missing_fit"] else "CONDITIONAL_FEASIBLE_FAMILY")


def infer(request, *, adoption_pin=None, reopen_adoption=None, open_fit=None, budget=None):
    """Bind provenance before fit reads and solve the exact conditional regional model."""
    features, quantities, target, sites, constraints = _design(request)
    request_pin = digest(request)
    budget = budget or Budget()
    adoption = _admit(request, request_pin, adoption_pin, reopen_adoption)
    result = {"format": RESULT, "request": request_pin, "subject": request["subject"],
              "target": request["target"], "donor_subjects": request["donors"], "adoption": adoption,
              "premise": request["regional_warrant"], "status": adoption["status"], "projections": {},
              "projection_scope": "available_fit_and_declared_prior_under_regional_warrant",
              "held_confirmation_used": False, "marginals_are_independently_selectable": False,
              "field_transfer_established": False}
    if adoption["status"] == "REOPENED_FIT_ONLY_REGIONAL_ROSTER":
        observed, missing = _fits(request, quantities, open_fit)
        result["missing_fit"] = missing
        try:
            problem = _problem(features, quantities, target, sites, constraints, observed, budget)
            _solve(problem, target, quantities, budget, result)
        except VerificationError as error:
            if error.code not in RESOURCE_CODES:
                raise
            result.update(status="OPEN_REGIONAL_SEARCH_BUDGET", diagnostic=error.code)
    return {**result, "identity": digest(result)}
