"""Derive interval means from the already signed conserved-outlet rollout."""

from fractions import Fraction as Q

from scicert.core.budget import Budget
from scicert.core.codec import decode, digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.numerics import affine_projection, compartment_proof
from scicert.numerics.compartment_continuous_error import _error_at
from scicert.numerics.rational import format_q

from .scientific_compartment_projection import CONTINUOUS, check_projection

FORMAT = "scicert-checked-compartment-window-means/1"
_ZERO = Q(0)


def _outlet(rollout, original_label, columns):
    # The primary projection already checked that this objective is on the exact
    # named exterior outlet. Use its coordinate names to identify that same rate.
    terms = rollout["readouts"][str(original_label)]["objective"]
    names = {columns[index]["name"] for index, _ in terms}
    require(len(names) == 1, "COMPARTMENT_WINDOW_OUTLET")
    outlet, = names
    segments = []
    for ordinal, slab in enumerate(rollout["slabs"]):
        index = slab["flux_coordinates"][outlet]
        require(type(index) is int and 0 <= index < len(columns)
                and columns[index] == {"kind": "transfer_rate", "name": outlet, "slab": ordinal},
                "COMPARTMENT_WINDOW_OUTLET")
        segments.append((*slab["support"], index))
    return outlet, segments


def _radius(comparison, segments, overlaps, work):
    radius = _ZERO
    slabs = comparison["slabs"]
    require(len(slabs) == len(segments), "COMPARTMENT_WINDOW_CONTINUOUS_SUPPORT")
    for ordinal, a, b, weight in overlaps:
        start, end, index = segments[ordinal]
        row = slabs[ordinal]
        require(row["support"] == [start, end] and row["flux_column"] == index,
                "COMPARTMENT_WINDOW_CONTINUOUS_SUPPORT")
        keys = ("outlet_rate_upper", "error_at_opening", "generator_l1", "mass_upper", "uniform_amount", "amount_only")
        slab = {"support": [start, end],
                **{key: compartment_proof.wire_rational(row[key], work) for key in keys}}
        require(all(slab[key] >= 0 for key in keys), "COMPARTMENT_WINDOW_CONTINUOUS_ERROR")
        averaged_offset = Q(a + b, 2) - start
        radius = work.fraction(radius + weight * slab["outlet_rate_upper"] * _error_at(slab, averaged_offset, work))
    return radius


def _sparse(values):
    return [[index, format_q(value)] for index, value in enumerate(values) if value]


def _mean_system(system, inequalities, terms, work):
    width = len(system["columns"])
    objective = tuple(terms.get(index, _ZERO) for index in range(width))
    extrema = affine_projection.project(inequalities, width, _ZERO, objective, budget=work)
    certificate = {"columns": width, "rows": len(inequalities), "objective": _sparse(objective), "offset": "0/1",
                   "endpoints": {side: {"value": format_q(value), "point": _sparse(point), "dual": _sparse(dual)}
                                 for side, (value, point, dual) in extrema.items()}}
    checked = compartment_proof.check_projection(system, certificate, budget=work)
    return extrema["lower"][0], extrema["upper"][0], checked["subject"], certificate


def check_window_means(source, artifact, policy, original, *, windows, expected_projection, budget=None, **authority):
    """Verify the original forecast first and derive integral means on its admitted outlet.

    Extensions use the same full LP. The already checked continuous comparison
    supplies the conditional error for the same rate on each intersected slab.
    A separate observation correspondence is needed to compare derived means
    with an external measurement series.
    """
    require(type(windows) in (list, tuple) and 1 <= len(windows) <= 64
            and all(type(row) is tuple and len(row) == 2 and type(row[0]) is type(row[1]) is int
                    and 0 <= row[0] < row[1] < 2**63 for row in windows)
            and list(windows) == sorted(set(windows)), "COMPARTMENT_WINDOW_ROSTER")
    work = budget or Budget()
    checked = check_projection(source, artifact, policy, original, budget=work, **authority)
    require(checked["identity"] == expected_projection, "COMPARTMENT_WINDOW_ORIGINAL_PROJECTION")
    normal = decode(original)
    rollout = normal["rollout"]
    system = rollout["proof_system"]
    columns = system["columns"]
    comparison = None
    if checked["semantics"] == CONTINUOUS:
        comparison = normal["continuous_comparison"]
        require(comparison["identity"] == checked["continuous_comparison"]
                and comparison["rollout"] == checked["rollout"], "COMPARTMENT_WINDOW_CONTINUOUS_BINDING")
    outlet, segments = _outlet(rollout, checked["readouts"][0]["label_utc_s"], columns)
    if comparison is not None:
        require(comparison["outlet"] == outlet, "COMPARTMENT_WINDOW_CONTINUOUS_BINDING")
    require((len(columns) * 2 + 1) * (len(system["inequalities"]) + 1) <= work.limits.nodes,
            "RESOURCE_LIMIT", "Compartment window affine dictionary size")
    _, _, inequalities = compartment_proof._prefix(system, len(columns), len(system["inequalities"]), work)

    rows = []
    for left, right in windows:
        row = {"support_utc_s": [left, right]}
        overlaps = []
        for ordinal, (start, end, _) in enumerate(segments):
            a, b = max(left, start), min(right, end)
            if a < b:
                overlaps.append((ordinal, a, b, Q(b - a, right - left)))
        if sum(b - a for _, a, b, _ in overlaps) != right - left:
            rows.append({**row, "status": "OPEN_COMPARTMENT_WINDOW_COVERAGE", "bounds_si": None})
            continue
        try:
            terms = {segments[ordinal][2]: weight for ordinal, _, _, weight in overlaps}
            lo, hi, lp, certificate = _mean_system(system, inequalities, terms, work)
            require(0 <= lo <= hi, "COMPARTMENT_WINDOW_OUTLET_BAND")
            radius = _ZERO if comparison is None else _radius(comparison, segments, overlaps, work)
            rows.append({**row, "status": "CONDITIONAL_WINDOW_MEAN", "lp_objective": lp, "certificate": certificate,
                         "sample_held_bounds_si": [format_q(lo), format_q(hi)], "numerical_radius_si": format_q(radius),
                         "bounds_si": [format_q(max(_ZERO, lo - radius)), format_q(hi + radius)]})
        except VerificationError as error:
            if error.code not in RESOURCE_CODES | {"RATIONAL_LIMIT", "AFFINE_PROJECTION_NO_FINITE_OPTIMUM"}:
                raise
            rows.append({**row, "status": error.code, "bounds_si": None})
    body = {"format": FORMAT, "projection": checked["identity"], "normal_receipt": checked["native_receipt"],
            "rollout": checked["rollout"], "observable": checked["observable"], "outlet": outlet,
            "semantics": checked["semantics"], "continuous_comparison": checked["continuous_comparison"],
            "windows": rows, "validation_established": False}
    return {**body, "identity": digest(body)}
