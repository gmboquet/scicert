"""Independent arithmetic checks on published compartment LP certificates."""

from fractions import Fraction as Q

from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import require
from . import affine_feasibility, affine_projection, conservative_compartment_relaxation as compartments
from .rational import format_q, rational

FORMAT = "scicert-compartment-affine-proof-check/1"
_PROJECTION = "scicert-compartment-affine-prefix-objective/1"
_CONTRADICTION = "scicert-compartment-affine-input-infeasibility/1"
_ZERO = Q(0)
_PROJECTION_FIELDS = {"columns", "rows", "objective", "offset", "endpoints"}
_OPEN = {"OPEN_COMPARTMENT_INPUT", "OPEN_COMPARTMENT_OUTGOING_FRACTION",
         "OPEN_COMPARTMENT_INTERIOR_DOMAIN", "OPEN_COMPARTMENT_BUDGET"}
_SLAB_COMPLETE = "COMPARTMENT_SLAB_OUTER_IMAGE"


def _pin(value):
    return (type(value) is str and len(value) == 71 and value.startswith("sha256:")
            and all(ch in "0123456789abcdef" for ch in value[7:]))


def wire_rational(value, budget):
    return budget.fraction(rational(value, max_bits=budget.limits.arithmetic_bits))


def sparse_vector(entries, size, budget, *, code="COMPARTMENT_PROOF_SPARSE"):
    """Decode the canonical strictly increasing list of nonzero rational entries."""
    require(type(entries) is list and len(entries) <= size, code)
    values, previous = {}, -1
    for row in entries:
        require(type(row) is list and len(row) == 2 and type(row[0]) is int
                and previous < row[0] < size, code)
        previous = row[0]
        q = wire_rational(row[1], budget)
        require(q != 0, code)
        values[previous] = q
    budget.tick(size)
    return tuple(values.get(i, _ZERO) for i in range(size))


def _system(proof):
    require(type(proof) is dict and proof.keys() == {"columns", "inequalities"}
            and type(proof["columns"]) is list and type(proof["inequalities"]) is list,
            "COMPARTMENT_PROOF_SYSTEM")
    return proof["columns"], proof["inequalities"]


def _prefix(proof, width, count, budget):
    columns, rows = _system(proof)
    require(type(width) is type(count) is int and 0 <= width <= len(columns) and 0 <= count <= len(rows),
            "COMPARTMENT_PROOF_PREFIX")
    require((width + 1) * (count + 1) <= budget.limits.nodes,
            "RESOURCE_LIMIT", "Compartment proof prefix size")
    budget.tick(width + count)
    selected = rows[:count]
    decoded = []
    for row in selected:
        require(type(row) is dict and row.keys() == {"terms", "upper", "origin"}
                and type(row["origin"]) is dict, "COMPARTMENT_PROOF_ROW")
        decoded.append((sparse_vector(row["terms"], width, budget), wire_rational(row["upper"], budget)))
    return columns[:width], selected, decoded


def _point_objective(columns, objective, offset, match):
    indices = [i for i, column in enumerate(columns) if column == match]
    require(len(indices) == 1 and objective == [[indices[0], "1/1"]] and offset == "0/1",
            "COMPARTMENT_PROOF_POINT_OBJECTIVE")


def _projection(proof, record, budget, *, width_count=None, point=None, zero=False, expected_subject=None):
    require(type(record) is dict and _PROJECTION_FIELDS <= record.keys(), "COMPARTMENT_PROOF_PROJECTION")
    width, count = record["columns"], record["rows"]
    if width_count is not None:
        require((width, count) == width_count, "COMPARTMENT_PROOF_PREFIX")
    columns, selected, rows = _prefix(proof, width, count, budget)
    if point is not None:
        _point_objective(columns, record["objective"], record["offset"], point)
    objective = sparse_vector(record["objective"], width, budget)
    offset = wire_rational(record["offset"], budget)
    evidence = record["endpoints"]
    require(type(evidence) is dict and evidence.keys() == {"lower", "upper"}, "COMPARTMENT_PROOF_ENDPOINTS")
    decoded = {}
    for name, endpoint in evidence.items():
        require(type(endpoint) is dict and endpoint.keys() == {"value", "point", "dual"},
                "COMPARTMENT_PROOF_ENDPOINTS")
        decoded[name] = (wire_rational(endpoint["value"], budget),
                         sparse_vector(endpoint["point"], width, budget),
                         sparse_vector(endpoint["dual"], count, budget))
    subject = digest({"format": _PROJECTION, "columns": columns, "inequalities": selected,
                      "objective": record["objective"], "offset": record["offset"]})
    if expected_subject is not None:
        require(_pin(expected_subject) and expected_subject == subject, "COMPARTMENT_PROOF_SUBJECT")
    affine_projection.check(rows, width, offset, objective, decoded, budget=budget)
    lower, upper = decoded["lower"][0], decoded["upper"][0]
    require(lower <= upper and (not zero or lower == upper == 0), "COMPARTMENT_PROOF_RANGE")
    return {"subject": subject, "columns": width, "rows": count, "bounds": [format_q(lower), format_q(upper)]}


def check_projection(proof_system, projection, *, expected_subject=None, budget=None):
    """Check affine extrema over exactly the serialized prefix and objective."""
    return _projection(proof_system, projection, budget or Budget(), expected_subject=expected_subject)


def _contradiction(proof, report, budget):
    columns, original = _system(proof)
    width, count = len(columns), len(original)
    columns, selected, rows = _prefix(proof, width, count, budget)
    subject = report["input_subject"]
    require(all(column == {"kind": "latent", "index": j} for j, column in enumerate(columns))
            and all(row["origin"] == {"kind": "input_family", "subject": subject, "row": i}
                    for i, row in enumerate(selected)), "COMPARTMENT_PROOF_BASE_ONLY")
    weights = sparse_vector(report.get("contradiction"), count, budget)
    affine_feasibility.check(rows, width, {"multipliers": weights}, budget=budget)
    return digest({"format": _CONTRADICTION, "input_subject": subject, "columns": columns, "inequalities": selected})


def _mapping_rows(record, name):
    rows = record.get(name, [])
    require(type(rows) is list and all(type(row) is dict for row in rows), "COMPARTMENT_PROOF_ROSTER")
    return rows


def _state(record):
    state = record.get("state")
    require(type(state) is str and bool(state), "COMPARTMENT_PROOF_ROSTER")
    return state


def _range(value):
    return type(value) is list and len(value) == 2 and all(type(t) is int for t in value) and 0 <= value[0] < value[1]


def _uniform_interior(item, state, ordinal, slab_status, append, budget):
    require(item.keys() == {"state", "timing", "opening", "closing", "bounds", "cap"}
            and item["timing"] == "uniform_in_slab/1", "COMPARTMENT_PROOF_INTERIOR")
    opening_point = ({"kind": "opening_stock", "state": state} if ordinal == 0
                     else {"kind": "closing_stock", "state": state, "slab": ordinal - 1})
    closing_point = {"kind": "closing_stock", "state": state, "slab": ordinal}
    prefix = ["slabs", ordinal, "interior", state]
    opening = append([*prefix, "opening"], item["opening"], point=opening_point)
    closing = append([*prefix, "closing"], item["closing"], point=closing_point,
                     width_count=(opening["columns"], opening["rows"]))
    start_lo, start_hi = (wire_rational(value, budget) for value in opening["bounds"])
    end_lo, end_hi = (wire_rational(value, budget) for value in closing["bounds"])
    low, high = min(start_lo, end_lo), max(start_hi, end_hi)
    cap = item["cap"]
    require(item["bounds"] == [format_q(low), format_q(high)] and type(cap) is list and len(cap) == 2,
            "COMPARTMENT_PROOF_INTERIOR")
    cap_lo, cap_hi = (wire_rational(value, budget) for value in cap)
    require(0 <= cap_lo <= cap_hi and
            (slab_status != _SLAB_COMPLETE or cap_lo <= low <= high <= cap_hi),
            "COMPARTMENT_PROOF_INTERIOR")


def _check_amount_links(columns, rows, amount_indices, slabs, status, budget):
    links = [row for row in rows if type(row) is dict and type(row.get("origin")) is dict
             and row["origin"].get("kind") == "external_amount_family"]
    if not links:
        require(status != compartments.COMPLETE or not amount_indices, "COMPARTMENT_PROOF_AMOUNT_LINK")
        return
    pairs, assigned = {}, {}
    complete = sum(slab.get("status") == _SLAB_COMPLETE for slab in slabs)
    for row in links:
        origin = row["origin"]
        state, ordinal, side = _state(origin), origin.get("slab"), origin.get("side")
        require(type(ordinal) is int and 0 <= ordinal <= len(slabs) and side in ("lower", "upper")
                and (ordinal < len(slabs) or status == "OPEN_COMPARTMENT_BUDGET"),
                "COMPARTMENT_PROOF_AMOUNT_LINK")
        match = {"kind": "external_amount", "state": state, "slab": ordinal}
        aggregate = [i for i, column in enumerate(columns) if column == match]
        require(len(aggregate) == 1 and wire_rational(row["upper"], budget) == 0,
                "COMPARTMENT_PROOF_AMOUNT_LINK")
        terms = sparse_vector(row["terms"], len(columns), budget)
        sign = Q(1 if side == "upper" else -1)
        require(terms[aggregate[0]] == sign, "COMPARTMENT_PROOF_AMOUNT_LINK")
        operands = {i: q for i, q in enumerate(terms) if q and i != aggregate[0]}
        require(operands and operands.keys() <= amount_indices and all(q == -sign for q in operands.values()),
                "COMPARTMENT_PROOF_AMOUNT_LINK")
        pair = pairs.setdefault((ordinal, state), {})
        require(side not in pair, "COMPARTMENT_PROOF_AMOUNT_LINK")
        pair[side] = set(operands)
    for (ordinal, _), pair in pairs.items():
        if len(pair) == 1:
            require(status == "OPEN_COMPARTMENT_BUDGET" and ordinal == complete, "COMPARTMENT_PROOF_AMOUNT_LINK")
            continue
        require(pair["lower"] == pair["upper"], "COMPARTMENT_PROOF_AMOUNT_LINK")
        used = assigned.setdefault(ordinal, set())
        require(used.isdisjoint(pair["upper"]), "COMPARTMENT_PROOF_AMOUNT_LINK")
        used.update(pair["upper"])
    if status == compartments.COMPLETE:
        require(set().union(*assigned.values()) == amount_indices, "COMPARTMENT_PROOF_AMOUNT_LINK")


def check_rollout(rollout, *, expected_identity, budget=None):
    """Check every published certificate on one externally pinned rollout.

    The reported input, domain, and coverage statuses remain conditional
    declarations of the rollout producer, outside this arithmetic check.
    """
    budget = budget or Budget()
    require(type(rollout) is dict and rollout.get("format") == compartments.FORMAT
            and _pin(expected_identity) and rollout.get("identity") == expected_identity
            and rollout["identity"] == digest({k: v for k, v in rollout.items() if k != "identity"})
            and _pin(rollout.get("input_subject")), "COMPARTMENT_PROOF_ROLLOUT")
    proof = rollout.get("proof_system")
    columns, original = _system(proof)
    status = rollout.get("status")
    require(type(status) is str and status in _OPEN | {compartments.COMPLETE, "EMPTY_DECLARED_INPUT_FAMILY"},
            "COMPARTMENT_PROOF_STATUS")
    support, covered = rollout.get("support"), rollout.get("covered_until")
    require(_range(support) and type(covered) is int and support[0] <= covered <= support[1],
            "COMPARTMENT_PROOF_COVERAGE")
    slabs = _mapping_rows(rollout, "slabs")
    readouts = rollout.get("readouts")
    require(type(readouts) is dict, "COMPARTMENT_PROOF_ROSTER")
    projections = []
    contradiction = None
    def append(path, record, **options):
        checked = {"path": path, **_projection(proof, record, budget, **options)}
        projections.append(checked)
        return checked

    if status == "EMPTY_DECLARED_INPUT_FAMILY":
        require(not slabs and not readouts and covered == support[0]
                and all(key not in rollout for key in ("opening", "rate_bounds", "amount_bounds")),
                "COMPARTMENT_PROOF_BASE_ONLY")
        contradiction = _contradiction(proof, rollout, budget)
    else:
        require("contradiction" not in rollout, "COMPARTMENT_PROOF_STATUS")
        if status == compartments.COMPLETE:
            require(bool(slabs) and covered == support[1] and bool(rollout.get("opening"))
                    and "rate_bounds" in rollout, "COMPARTMENT_PROOF_COVERAGE")
        else:
            require(not readouts, "COMPARTMENT_PROOF_COVERAGE")
        for item in _mapping_rows(rollout, "opening"):
            state = _state(item)
            append(["opening", state], item, point={"kind": "opening_stock", "state": state})
        for item in _mapping_rows(rollout, "rate_bounds"):
            index = item.get("index")
            require(type(index) is int and 0 <= index < len(columns), "COMPARTMENT_PROOF_ROSTER")
            append(["rate_bounds", index], item, point={"kind": "latent", "index": index})
        rate_indices = {row.get("index") for row in _mapping_rows(rollout, "rate_bounds")}
        amount_indices = set()
        for item in _mapping_rows(rollout, "amount_bounds"):
            index = item.get("index")
            require(type(index) is int and 0 <= index < len(columns)
                    and index not in rate_indices and index not in amount_indices, "COMPARTMENT_PROOF_AMOUNT_COORDINATE")
            amount_indices.add(index)
            checked = append(["amount_bounds", index], item, point={"kind": "latent", "index": index})
            require(status != compartments.COMPLETE or wire_rational(checked["bounds"][0], budget) >= 0,
                    "COMPARTMENT_PROOF_AMOUNT_COORDINATE")
        _check_amount_links(columns, original, amount_indices, slabs, status, budget)
        cursor = support[0]
        for ordinal, slab in enumerate(slabs):
            interval, slab_status = slab.get("support"), slab.get("status")
            require(_range(interval) and interval[0] == cursor and interval[1] <= support[1],
                    "COMPARTMENT_PROOF_COVERAGE")
            for item in _mapping_rows(slab, "outgoing_fraction"):
                append(["slabs", ordinal, "outgoing_fraction", _state(item)], item)
            uniform = slab.get("uniform_supply_stocks", [])
            require(type(uniform) is list and all(type(state) is str and state for state in uniform)
                    and uniform == sorted(set(uniform))
                    and set(uniform) <= {row["state"] for row in _mapping_rows(rollout, "opening")},
                    "COMPARTMENT_PROOF_INTERIOR")
            for item in _mapping_rows(slab, "interior"):
                state = _state(item)
                if "timing" in item:
                    require(state in uniform, "COMPARTMENT_PROOF_INTERIOR")
                    _uniform_interior(item, state, ordinal, slab_status, append, budget)
                else:
                    require(state not in uniform, "COMPARTMENT_PROOF_INTERIOR")
                    for name in ("earliest_lower", "latest_upper"):
                        append(["slabs", ordinal, "interior", state, name], item.get(name))
            if slab_status == _SLAB_COMPLETE:
                cursor = interval[1]
                require(bool(_mapping_rows(slab, "closing")), "COMPARTMENT_PROOF_ROSTER")
                for item in _mapping_rows(slab, "closing"):
                    state = _state(item)
                    append(["slabs", ordinal, "closing", state], item,
                           point={"kind": "closing_stock", "state": state, "slab": ordinal})
                append(["slabs", ordinal, "mass_residual"], slab.get("mass_residual"), zero=True)
            else:
                require(status in _OPEN and slab_status == status and ordinal == len(slabs) - 1
                        and "closing" not in slab and "mass_residual" not in slab, "COMPARTMENT_PROOF_COVERAGE")
        require(cursor == covered, "COMPARTMENT_PROOF_COVERAGE")
        for name, item in sorted(readouts.items()):
            append(["readouts", name], item, width_count=(len(columns), len(original)))
    body = {"format": FORMAT, "rollout": expected_identity, "rollout_status": status,
            "scope": "EXACT_PUBLISHED_AFFINE_ROWS_ONLY", "projections": projections, "contradiction": contradiction}
    return {**body, "identity": digest(body)}
