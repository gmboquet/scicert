"""Compare finite layer families without reading observation roles outside the fit split."""

from fractions import Fraction
from itertools import combinations

from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require

from .compiler import canonical, decode_json, digest, validate_compilation
from .exact_wire import format_rational, parse_rational
from .scientific_access import scientific_asset_reader
from .scientific_archive import _CUSTODY, _CUSTODY_OPEN

FORMAT = "scicert-finite-layered-shape-review/1"
ORIGINAL = "scicert-layered-shape-observation/1"


def _read_bounds(raw, entry):
    require(type(raw) is bytes and len(raw) <= 64 * 1024 and raw_digest(raw) == entry["original"],
            "SCI_RSI_SHAPE_OBSERVATION_ORIGINAL")
    body = decode_json(raw)
    expected = {"format": ORIGINAL, **{key: entry[key] for key in ("operator", "support", "unit", "uncertainty")}}
    require(type(body) is dict and body.keys() == expected.keys() | {"physical_bounds_si"}
            and all(body[key] == value for key, value in expected.items()) and canonical(body) == raw,
            "SCI_RSI_SHAPE_OBSERVATION_SUBJECT")
    encoded = body["physical_bounds_si"]
    require(type(encoded) is list and len(encoded) == 2, "SCI_RSI_SHAPE_OBSERVATION_BOUNDS")
    lo, hi = map(parse_rational, encoded)
    require(lo <= hi and encoded == [format_rational(lo), format_rational(hi)]
            and (entry["operator"]["kind"] == "interface_elevation" or lo >= 0),
            "SCI_RSI_SHAPE_OBSERVATION_BOUNDS")
    return lo, hi


def _gap(left, right):
    return max(left[0] - right[1], right[0] - left[1], Fraction(0))


def _assess(plan, observations):
    require(observations.keys() <= plan["measurements"].keys(), "SCI_RSI_SHAPE_FIT_ROSTER")
    alternatives = {}
    retained = []
    for key, candidate in plan["alternatives"].items():
        rows = {}
        for subject in plan["measurements"]:
            predicted = candidate["predictions_si"][subject]
            measured = observations.get(subject)
            if predicted is None or measured is None:
                status, gap = ("OPEN_ABSENT_INTERFACE" if predicted is None else "OPEN_MISSING_FIT_EVIDENCE"), None
            else:
                gap = format_rational(_gap(tuple(map(parse_rational, predicted)), measured))
                status = "OVERLAP_CONDITIONAL" if gap == "0/1" else "DISJOINT_CONDITIONAL"
            rows[subject] = {"status": status, "separation_si": gap}
        statuses = {row["status"] for row in rows.values()}
        if "DISJOINT_CONDITIONAL" in statuses:
            status = "EXCLUDED_BY_REGISTERED_BOUND"
        else:
            status = "OPEN_FIT_EVIDENCE" if any(value.startswith("OPEN") for value in statuses) else "NOT_EXCLUDED_BY_MARGINAL_BOUNDS"
            retained.append(key)
        alternatives[key] = {**candidate, "fit_status": status, "fit": rows}

    distinctions = []
    for earlier, later in combinations(plan["alternatives"], 2):
        left, right = alternatives[earlier], alternatives[later]
        probes = {}
        for name, observation in plan["discriminators"].items():
            a, b = left["discriminators_si"][name], right["discriminators_si"][name]
            if a is None or b is None:
                probes[name] = {"status": "OPEN_ABSENT_INTERFACE", "separation_after_error_si": None}
                continue
            radius = parse_rational(observation["error_radius_si"])
            margin = _gap(tuple(map(parse_rational, a)), tuple(map(parse_rational, b))) - 2 * radius
            status = "DISTINGUISHES_ON_DECLARED_ERROR" if margin > 0 else "PREDICTED_READINGS_OVERLAP"
            probes[name] = {"status": status, "separation_after_error_si": format_rational(max(margin, Fraction(0)))}
        distinctions.append({"alternatives": [earlier, later], "both_retained": earlier in retained and later in retained,
                             "topology_changed": left["topology"]["identity"] != right["topology"]["identity"],
                             "discriminators": probes})
    return {"alternatives": alternatives, "retained": retained, "comparisons": distinctions}


def execute_layered_shape(source, artifact, *, custody=None, dependencies=()):
    """Rebuild from the study graph and admit only immutable fit originals through custody."""
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    nodes = {row["identity"]: row for row in graph["nodes"]}
    selection = nodes[graph["study"]].get("layered_shape_inference")
    require(type(selection) is dict, "SCI_RSI_SHAPE_NOT_DECLARED")
    plan = nodes[selection["inference"]]["layered_shapes"]
    read_evidence, observations, missing = {}, {}, {}
    status, custody_reason = "OPEN_CUSTODY", None
    versioned = "revision_policy" in nodes[selection["experiment"]].get("archive", {})
    if custody is not None:
        allowed = _CUSTODY | {"vintage_snapshot"} if versioned else _CUSTODY
        require(type(custody) is dict and _CUSTODY <= custody.keys() <= allowed, "SCI_RSI_SHAPE_CUSTODY")
    if custody is not None and versioned and custody.get("vintage_snapshot") is None:
        status, custody_reason = "OPEN_VINTAGE_SNAPSHOT", "vintage_snapshot_missing"
    elif custody is not None:
        try:
            reader = scientific_asset_reader(source, compiled, dependencies=dependencies, phase="predict",
                                             root=selection["experiment"], **custody)
        except VerificationError as error:
            if error.code not in _CUSTODY_OPEN:
                raise
            custody_reason = error.code
        else:
            status = "FIT_BOUNDS_COMPARED"
            for node, entry in plan["measurements"].items():
                if any(term["bounds"] is None for term in entry["uncertainty"]):
                    missing[node] = "SCI_RSI_SHAPE_OPEN_MEASUREMENT_BUDGET"
                    continue
                try:
                    raw, evidence = reader(node)
                except VerificationError as error:
                    if error.code not in _CUSTODY_OPEN:
                        raise
                    missing[node] = error.code
                    continue
                observations[node] = _read_bounds(raw, entry)
                read_evidence[node] = {key: evidence[key] for key in (
                    "selection", "original", "node", "access_head", "phase", "forecast_readiness")}
        if custody_reason is not None or missing:
            status = "OPEN_INPUT_AVAILABILITY"
    comparison = _assess(plan, observations)
    if status == "FIT_BOUNDS_COMPARED" and any(row["fit_status"] == "OPEN_FIT_EVIDENCE"
                                                for row in comparison["alternatives"].values()):
        status = "OPEN_PREDICTION_SUPPORT"
    report = {"format": FORMAT, "compilation": compiled["identity"], "split": selection["split"],
              "experiment": selection["experiment"], "inference": selection["inference"], "status": status,
              "custody_reason": custody_reason, "missing": missing, "fit_reads": read_evidence,
              "fit_supports": plan["measurements"], "prospective_discriminators": plan["discriminators"],
              "validation_established": False, **comparison}
    return {**report, "receipt_sha256": digest(report)}
