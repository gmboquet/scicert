"""Account for joint branch images and sampled attainment with exact supports."""

import re

from ..core.codec import digest
from ..core.errors import require
from ..core.types import unit_type
from .closed_intervals import union
from .rational import format_q, rational


REQUEST = "scicert-uncertainty-worlds/1"
RESULT = "scicert-uncertainty-worlds-result/1"
COVER_REPLAY = "scicert-uncertainty-world-cover-replay/1"
IMAGE_REPLAY = "scicert-uncertainty-world-image-replay/1"
_IMAGE_SUBJECT = "scicert-uncertainty-world-image-subject/1"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_LABEL = re.compile(r"[A-Za-z0-9_.-]{1,96}")


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)


def _pin(value):
    require(type(value) is str and _PIN.fullmatch(value) is not None, "UNCERTAINTY_WORLD_PIN")
    return value


def _label(value):
    require(type(value) is str and _LABEL.fullmatch(value) is not None, "UNCERTAINTY_WORLD_ID")
    return value


def _list(value, low, high, code):
    require(type(value) is list and low <= len(value) <= high, code)
    return value


def _branches(rows):
    roster = {}
    for row in _list(rows, 1, 128, "UNCERTAINTY_WORLD_ROSTER"):
        _fields(row, ("id", "region"), "UNCERTAINTY_WORLD_BRANCH")
        name, region = _label(row["id"]), _pin(row["region"])
        require(name not in roster and region not in roster.values(), "UNCERTAINTY_WORLD_DUPLICATE_BRANCH")
        roster[name] = region
    return roster


def _sample(raw):
    if raw is not None:
        _fields(raw, ("clock", "seconds"), "UNCERTAINTY_WORLD_SAMPLE")
        _pin(raw["clock"])
        rational(raw["seconds"])


def _outputs(rows):
    outputs = {}
    for row in _list(rows, 1, 64, "UNCERTAINTY_WORLD_OUTPUTS"):
        _fields(row, ("id", "unit", "support", "sample"), "UNCERTAINTY_WORLD_OUTPUT")
        name = _label(row["id"])
        require(name not in outputs, "UNCERTAINTY_WORLD_DUPLICATE_OUTPUT")
        unit_type(row["unit"])
        _pin(row["support"])
        _sample(row["sample"])
        outputs[name] = row
    return outputs


def _queries(rows, outputs):
    queries = {}
    for row in _list(rows, 0, 16, "UNCERTAINTY_WORLD_SAMPLE_QUERIES"):
        _fields(row, ("id", "clock", "unit", "samples", "direction", "threshold"), "UNCERTAINTY_WORLD_SAMPLE_QUERY")
        name, clock, unit = _label(row["id"]), _pin(row["clock"]), unit_type(row["unit"])
        require(name not in queries and row["direction"] in ("at_or_above", "at_or_below"),
                "UNCERTAINTY_WORLD_SAMPLE_QUERY")
        samples = []
        for entry in _list(row["samples"], 1, 64, "UNCERTAINTY_WORLD_SAMPLE_LABELS"):
            target = outputs.get(_label(entry))
            require(target is not None and unit_type(target["unit"]) == unit and target["sample"] is not None
                    and target["sample"]["clock"] == clock, "UNCERTAINTY_WORLD_SAMPLE_SUPPORT")
            samples.append(rational(target["sample"]["seconds"]))
        require(all(a < b for a, b in zip(samples, samples[1:])), "UNCERTAINTY_WORLD_SAMPLE_ORDER")
        threshold = row["threshold"]
        require(type(threshold) is dict and (threshold.keys() == {"value_si"} or threshold.keys() == {"output"}),
                "UNCERTAINTY_WORLD_THRESHOLD")
        if "output" in threshold:
            target = outputs.get(_label(threshold["output"]))
            require(target is not None and target["sample"] is None and unit_type(target["unit"]) == unit,
                    "UNCERTAINTY_WORLD_THRESHOLD_SUPPORT")
        else:
            rational(threshold["value_si"])
        queries[name] = row
    return queries


def _request(request):
    _fields(request, ("format", "subject", "roster_original", "branches", "layers", "outputs", "sampled_queries"),
            "UNCERTAINTY_WORLD_REQUEST")
    require(request["format"] == REQUEST, "UNCERTAINTY_WORLD_REQUEST")
    _pin(request["subject"])
    _pin(request["roster_original"])
    branches = _branches(request["branches"])
    layers = [_label(layer) for layer in _list(request["layers"], 1, 8, "UNCERTAINTY_WORLD_LAYERS")]
    require(len(layers) == len(set(layers)), "UNCERTAINTY_WORLD_DUPLICATE_LAYER")
    outputs = _outputs(request["outputs"])
    queries = _queries(request["sampled_queries"], outputs)
    require(len(branches) * len(layers) * len(outputs) <= 32768, "UNCERTAINTY_WORLD_BUDGET")
    return branches, layers, outputs, queries


def _cover(request, request_pin, roster, cover_pin, reopen):
    if cover_pin is None:
        return {"status": "OPEN_NO_COVER_PROOF_PIN"}
    _pin(cover_pin)
    receipt = None if reopen is None else reopen(cover_pin, request_pin, request["roster_original"])
    if receipt is None:
        return {"status": "OPEN_COVER_PROOF_REPLAY", "proof": cover_pin}
    _fields(receipt, ("format", "proof", "request", "roster_original", "branches", "checker"),
            "UNCERTAINTY_WORLD_COVER_REPLAY")
    checker = _pin(receipt["checker"])
    require(receipt["format"] == COVER_REPLAY and receipt["proof"] == cover_pin and receipt["request"] == request_pin
            and receipt["roster_original"] == request["roster_original"]
            and _branches(receipt["branches"]) == roster, "UNCERTAINTY_WORLD_COVER_SUBJECT")
    return {"status": "REOPENED_INDEPENDENT_BRANCH_COVER", "proof": cover_pin, "checker": checker}


def _image_proof(pin, subject, reopen):
    _pin(pin)
    receipt = None if reopen is None else reopen(pin, subject)
    if receipt is None:
        return {"status": "OPEN_IMAGE_PROOF_REPLAY", "proof": pin}
    _fields(receipt, ("format", "proof", "subject", "checker"), "UNCERTAINTY_WORLD_IMAGE_REPLAY")
    checker = _pin(receipt["checker"])
    require(receipt["format"] == IMAGE_REPLAY and receipt["proof"] == pin and receipt["subject"] == subject,
            "UNCERTAINTY_WORLD_IMAGE_PROOF_SUBJECT")
    return {"status": "REOPENED_JOINT_IMAGE_PROOF", "proof": pin, "checker": checker}


def _values(row, outputs):
    require(type(row) is dict and row.keys() <= outputs.keys(), "UNCERTAINTY_WORLD_IMAGE_OUTPUTS")
    bounds = {}
    for output, spec in outputs.items():
        value = row.get(output)
        if value is None:
            bounds[output] = None
            continue
        _fields(value, ("unit", "lower", "upper"), "UNCERTAINTY_WORLD_INTERVAL")
        require(unit_type(value["unit"]) == unit_type(spec["unit"]), "UNCERTAINTY_WORLD_IMAGE_UNIT", output)
        lo, hi = rational(value["lower"]), rational(value["upper"])
        require(lo <= hi, "UNCERTAINTY_WORLD_IMAGE_ORDER", output)
        bounds[output] = lo, hi
    return bounds


def _rows(rows, branches, layers, outputs):
    table = {}
    for row in _list(rows, 0, len(branches) * len(layers), "UNCERTAINTY_WORLD_IMAGES"):
        _fields(row, ("branch", "layer", "values", "proof"), "UNCERTAINTY_WORLD_IMAGE")
        branch, layer = _label(row["branch"]), _label(row["layer"])
        key = layer, branch
        require(branch in branches and layer in layers and key not in table, "UNCERTAINTY_WORLD_IMAGE_KEY")
        if row["proof"] is not None:
            _pin(row["proof"])
        table[key] = _values(row["values"], outputs), row["proof"]
    return table


def _wire_band(band):
    return None if band is None else list(map(format_q, band))


def _image(request_pin, branch, region, layer, bounds, proof, reopen):
    body = {"format": _IMAGE_SUBJECT, "request": request_pin, "branch": branch,
            "region": region, "layer": layer, "bounds_si": {key: _wire_band(v) for key, v in bounds.items()}}
    subject = digest(body)
    missing = [output for output, band in bounds.items() if band is None]
    if missing:
        verification = {"status": "OPEN_MISSING_IMAGE_COORDINATES", "proof": proof}
    elif proof is None:
        verification = {"status": "DESCRIPTIVE_SCENARIO_IMAGE", "proof": None}
    else:
        verification = _image_proof(proof, subject, reopen)
    return {**body, "identity": subject, "verification": verification, "missing_outputs": missing}


def _marginal(images, outputs, verified):
    result = {}
    for key, spec in outputs.items():
        bounds = [(branch, row[key]) for branch, row in images.items() if row[key] is not None]
        components = [_wire_band(band) for band in union(band for _, band in bounds)]
        hull = None if not components else [components[0][0], components[-1][1]]
        result[key] = {"unit": spec["unit"], "support": spec["support"], "sample": spec["sample"],
                       "known_branches": [branch for branch, _ in bounds],
                       "missing_branches": [branch for branch, row in images.items() if row[key] is None],
                       "descriptive_union_si": components, "descriptive_hull_si": hull,
                       "covered_outer_union_si": components if verified else None,
                       "covered_outer_hull_si": hull if verified else None}
    return result


def project_first_samples(samples, limit, direction):
    """Project first attainment and nonattainment from one branch of SI bands.

    Samples are ordered pairs of a label and an exact interval or an open cell.
    One constant threshold lies in the supplied interval. The result is an
    outer set. Correlations beyond that threshold do not yield witnesses here.
    """
    require(direction in ("at_or_above", "at_or_below") and samples, "UNCERTAINTY_WORLD_SAMPLE_QUERY")
    if limit is None:
        return {"status": "OPEN_MISSING_SAMPLE_OR_THRESHOLD", "possible_first": [name for name, _ in samples],
                "nonattainment_possible": True}
    require(len(limit) == 2 and limit[0] <= limit[1], "UNCERTAINTY_WORLD_THRESHOLD_ORDER")
    sign = 1 if direction == "at_or_above" else -1
    threshold_lo, threshold_hi = sorted(sign * value for value in limit)
    possible, previous_lower = [], None
    missing = False
    for name, band in samples:
        if band is None:
            missing = True
            lo, latest = None, threshold_hi
        else:
            require(len(band) == 2 and band[0] <= band[1], "UNCERTAINTY_WORLD_IMAGE_ORDER")
            lo, hi = sorted(sign * value for value in band)
            latest = min(hi, threshold_hi)
        # One threshold must satisfy all earlier strict misses and this inclusive hit.
        if latest >= threshold_lo and (previous_lower is None or latest > previous_lower):
            possible.append(name)
        if lo is not None:
            previous_lower = lo if previous_lower is None else max(previous_lower, lo)
    return {"status": "OPEN_MISSING_SAMPLE_OR_THRESHOLD" if missing else "OUTER_SAMPLE_IMAGE",
            "possible_first": possible,
            "nonattainment_possible": previous_lower is None or threshold_hi > previous_lower}


def _first_sample(query, bounds):
    samples = [(name, bounds[name]) for name in query["samples"]]
    threshold = query["threshold"]
    limit = bounds[threshold["output"]] if "output" in threshold else (rational(threshold["value_si"]),) * 2
    return project_first_samples(samples, limit, query["direction"])


def _sampled(query, outputs, images, verified):
    rows = {branch: _first_sample(query, bounds) for branch, bounds in images.items()}
    labels = {step for row in rows.values() for step in row["possible_first"]}
    possible = [name for name in query["samples"] if name in labels]
    possible_times = [outputs[name]["sample"]["seconds"] for name in possible]
    nonattainment = any(row["nonattainment_possible"] for row in rows.values())
    return {"query": query, "status": "COVERED_OUTER_SAMPLED_ATTAINMENT" if verified else "OPEN_SAMPLED_COVER",
            "branches": rows, "roster_possible_first_output_labels": possible,
            "roster_possible_first_times_s": possible_times, "roster_nonattainment_possible": nonattainment,
            "covered_possible_first_output_labels": possible if verified else None,
            "covered_possible_first_times_s": possible_times if verified else None,
            "covered_nonattainment_possible": nonattainment if verified else None,
            "continuous_crossing_or_recrossing": "OPEN_BETWEEN_SAMPLE_LABELS",
            "box_compatibility_establishes_a_joint_witness": False}



def compose(request, rows, *, cover_pin=None, reopen_cover=None, reopen_image=None):
    """Retain dependent rows and compute marginal outer summaries.

    The caller supplies trusted proof-replay hooks. A cover replay must
    independently reconstruct the roster from its selected original.
    An image replay attests the joint image for one exact branch, layer
    and vector. Neither hook can replace the other.
    """
    branches, layers, outputs, queries = _request(request)
    request_pin = digest(request)
    rows = _rows(rows, branches, layers, outputs)
    coverage = _cover(request, request_pin, branches, cover_pin, reopen_cover)
    prefix_verified = coverage["status"] == "REOPENED_INDEPENDENT_BRANCH_COVER"
    result, last_known = {}, {}
    for layer in layers:
        by_branch, normalized = {}, {}
        for branch, region in branches.items():
            bounds, proof = rows.get((layer, branch), ({output: None for output in outputs}, None))
            for output, band in bounds.items():
                if band is None:
                    continue
                previous = last_known.get((branch, output))
                require(previous is None or band[0] <= previous[0] <= previous[1] <= band[1],
                        "UNCERTAINTY_WORLD_NON_NESTED_LAYER", f"{layer}:{branch}:{output}")
                last_known[branch, output] = band
            normalized[branch] = bounds
            by_branch[branch] = _image(request_pin, branch, region, layer, bounds, proof, reopen_image)
        images_verified = all(image["verification"]["status"] == "REOPENED_JOINT_IMAGE_PROOF"
                              for image in by_branch.values())
        prefix_verified = prefix_verified and images_verified
        result[layer] = {"status": "COVERED_JOINT_OUTER_IMAGE" if prefix_verified else "OPEN_JOINT_COVER",
                         "branch_images": by_branch,
                         "marginals": _marginal(normalized, outputs, prefix_verified),
                         "sampled": {key: _sampled(query, outputs, normalized, prefix_verified)
                                     for key, query in queries.items()}}
    body = {"format": RESULT, "request": request_pin, "subject": request["subject"], "coverage": coverage,
            "roster_original": request["roster_original"],
            "layer_order": layers, "branch_order": list(branches), "layers": result,
            "representation": "union_of_same_branch_joint_outer_images",
            "marginals_establish_joint_combinations": False, "field_qualification_established": False}
    return {**body, "identity": digest(body)}
