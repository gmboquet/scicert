"""Attained probability intervals for a selected quantity across convex joint calibration priors."""
from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.closed_intervals import endpoint
from . import calibration_mixture_posterior as mixture, finite_world_measurements as model


_QUANTITIES = {"target_event": ("target_event_probability", ()),
               "calibration": ("calibration_probabilities", ("calibration",)),
               "world": ("world_probabilities", ("world",)),
               "joint": ("joint_probabilities", ("calibration", "world"))}


def read_query(q):
    require(type(q) is dict and q.get("format") == mixture.RANGE_REQUEST, "CALIBRATION_MIXTURE_RANGE_REQUEST")
    query = q.get("probability_range_query")
    require(type(query) is dict and type(query.get("quantity")) is str and query["quantity"] in _QUANTITIES,
            "CALIBRATION_MIXTURE_RANGE_QUERY")
    quantity = query["quantity"]
    keys = _QUANTITIES[quantity][1]
    require(query.keys() == {"quantity", *keys} and all(model._name(query[key]) for key in keys),
            "CALIBRATION_MIXTURE_RANGE_QUERY")
    if keys:
        # The base study will compare these complete joint tables to the original
        # protocol and world roster before integrating any calibration.
        priors = q.get("joint_priors")
        model._inventory(priors, 1)
        for table in priors.values():
            require(type(table) is dict and 2 <= len(table) <= 64, "CALIBRATION_MIXTURE_PRIOR_ROSTER")
            if "calibration" in query:
                require(query["calibration"] in table, "CALIBRATION_MIXTURE_RANGE_ROSTER")
            if "world" in query:
                require(all(type(row) is dict and query["world"] in row for row in table.values()),
                        "CALIBRATION_MIXTURE_RANGE_ROSTER")
    return {"quantity": quantity, **{key: query[key] for key in keys}}


def family_request(q, budget):
    read_query(q)
    return _family_bytes(q, budget)


def _family_bytes(q, budget):
    model._fields(q, ("format", "protocol_digest", "target_id", "steps", "law", "joint_priors", "event",
                      "withheld_channels", "prior_family", "probability_range_query"))
    require(q["prior_family"] == mixture.PRIOR_FAMILY, "CALIBRATION_MIXTURE_PRIOR_FAMILY")
    return canonical({**{k: v for k, v in q.items() if k != "probability_range_query"},
                      "format": mixture.FAMILY_REQUEST}, budget.limits)


def _selected(row, query):
    field, keys = _QUANTITIES[query["quantity"]]
    band = row[field]
    for key in keys:
        band = band[query[key]]
    return band


def _check_roster(query, family):
    for key, roster in (("calibration", "calibrations"), ("world", "worlds")):
        if key in query and (roster in family or "diagnostic" not in family):
            require(type(family.get(roster)) is dict and query[key] in family[roster], "CALIBRATION_MIXTURE_RANGE_ROSTER")


def bracket(outer, positive_generators, budget):
    """Bracket attainable probabilities with pairs of proved-positive generators."""
    if outer is None:
        return "zero-evidence", {"attainable_lower_bound": [], "attainable_upper_bound": [], "exact": True}, None
    outer_lo, outer_hi = map(endpoint, outer)
    lower = upper = None
    for name, band in positive_generators:
        budget.tick()
        lo, hi = band
        a, b = endpoint(lo), endpoint(hi)
        require(outer_lo <= a <= b <= outer_hi, "CALIBRATION_MIXTURE_RANGE_BOUNDS")
        if lower is None or b < lower[0]:
            lower = b, hi, name
        if upper is None or a > upper[0]:
            upper = a, lo, name
    # The two positive generators admit every fitted ratio between their
    # actual probabilities under the same fixed physical likelihood.
    inner, witnesses = [], None
    if lower is not None and lower[0] <= upper[0]:
        inner = [[lower[1], upper[1]]]
        witnesses = {"lower": lower[2], "upper": upper[2]}
    enclosing = [outer]
    exact = inner == enclosing
    status = "exact" if exact else "bounded" if lower is not None else "positivity-unresolved"
    return status, {"attainable_lower_bound": inner, "attainable_upper_bound": enclosing, "exact": exact}, witnesses


def _range(query, family, budget):
    if family["family_status"] == "zero-evidence":
        return bracket(None, (), budget)
    band = _selected(family["conditional_family_bounds"], query)
    generators = ((name, _selected(row, query)) for name, row in sorted(family["family_generators"].items())
                  if row["status"] == "BOUNDED")
    return bracket(band, generators, budget)

def evaluate(value, store, request, q, header, budget, findings, materials):
    query = read_query(q)
    layer = {"format": mixture.RANGE_RESULT, "request_sha256": raw_digest(request), "family_request_sha256": None,
             "family_finding_sha256": None, "probability_range_query": query, "probability_range_witnesses": None,
             "probability_range": {"attainable_lower_bound": [], "attainable_upper_bound": None, "exact": False}}
    family = header
    try:
        raw = _family_bytes(q, budget)
        layer["family_request_sha256"] = raw_digest(raw)
        if materials is not None:
            materials["family_request"] = raw
        family = mixture.evaluate_source(value, store, raw, budget=budget, findings=findings, materials=materials)
        if materials is not None:
            materials["family_finding"] = family
        layer["family_finding_sha256"] = raw_digest(canonical(family, budget.limits))
        require(family["format"] == mixture.FAMILY_RESULT and family["request_sha256"] == layer["family_request_sha256"],
                "CALIBRATION_MIXTURE_RANGE_FAMILY")
        _check_roster(query, family)
        result = {**family, **layer}
        if "diagnostic" in family:
            result["probability_range_status"] = "resource-unresolved" if family["status"] == "RESOURCE_LIMIT" else "positivity-unresolved"
        else:
            status, bracket, witnesses = _range(query, family, budget)
            result.update(probability_range_status=status, probability_range=bracket, probability_range_witnesses=witnesses)
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        status = "resource-unresolved" if error.status == "RESOURCE_LIMIT" else "positivity-unresolved"
        return {**family, **layer, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "probability_range_status": status, "originals": family.get("originals", []),
                "base_request_sha256": family.get("base_request_sha256"), "base_finding_sha256": family.get("base_finding_sha256"),
                "prior_family": mixture.PRIOR_FAMILY, "family_status": "positivity-unresolved", "family_result_kind": "unresolved",
                "family_generators": None, "conditional_family_bounds": None, "family_evidence": None,
                **{"family_" + field: None for field, _ in _QUANTITIES.values()}, "masses": None, "posteriors": None,
                "target_event_probability_over_priors": None, "calibration_probabilities_over_priors": None,
                "joint_probabilities_over_priors": None}
