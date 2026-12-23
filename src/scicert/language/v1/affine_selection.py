"""Plan successive grids for a bounded, same-dimension affine investigation.

The choice is conditional on an invariant applicability region. Nothing here
executes an ODE, acquires a reading or establishes the proposed physical band.
"""
from fractions import Fraction as Q

from . import affine_operator, affine_stability
from .compiler import digest
from .exact_wire import format_rational as wire
from .investigation_forms import insist
from .investigation_requirements import _amount
from .types import compatible

FORMAT = "scicert-affine-method-selection/1"
SCHEMES = ("euler", "backward_euler")
MAX_LEVELS = 16
MAX_SOLVES = 32
MAX_TARGETS = 64
MAX_STEPS = 1_000_000


def _check_bound(value, node):
    insist(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096,
           "LIMIT", "Shorten the exact bound or method tolerance", node)
    return value


def bounds(member, payload, fields, typed, args):
    supplied = fields.keys() & {"lower", "upper"}
    if not supplied:
        return None
    insist(len(supplied) == 2 and fields["role"] not in {"score", "confirm"}, "BOUNDS",
           "Declare both physical endpoints on a prediction input. Never supply held ranges.", member)
    for key in ("lower", "upper"):
        insist(compatible(typed[key], payload), "UNIT", "Use the original's units for its range", args[key])
    lo, hi = (_amount(args[k]) for k in ("lower", "upper"))
    insist(lo <= hi, "BOUNDS", "Order the lower and upper endpoints", args["upper"])
    return [wire(lo), wire(hi)]


def request(member, fields, args):
    opts = fields.keys() & {"horizon", "work"}
    if not opts and fields["time"] != "automatic":
        return None
    insist(len(opts) == 2, "METHOD", "Supply horizon and work for bounded method selection", member)
    insist(2 <= fields["levels"] <= MAX_LEVELS, "METHOD", "Use 2 to 16 nested grids", args["levels"])
    value = args["tolerance"]
    tol = (Q(value["text"]) if value.kind == "number" else
           Q(value["left"]["text"]) / Q(value["right"]["text"]))
    _check_bound(tol, value)
    for key in ("horizon", "step"):
        _check_bound(Q(fields[key]), args[key])
    return {"time": fields["time"], "space": fields["space"], "levels": fields["levels"],
            "work": fields["work"], "horizon_s": wire(Q(fields["horizon"])),
            "step_s": wire(Q(fields["step"])), "relative_tolerance": wire(tol)}


def _outside(code, detail, node):
    raise affine_operator.Unsupported(code, detail, node["name"])


def _ancestors(rows, row):
    parents, queue = set(), [row]
    while queue:
        child = queue.pop()
        for link in child["dependencies"]:
            name = link["name"]
            if name not in parents:
                parents.add(name)
                queue.append(rows[name])
    return parents


def _targets(rows, solve, system, horizon):
    """Require an explicit numerical route from a summary through a decision allocation."""
    summaries = {r["name"]: r for r in rows.values() if r["operation"] == "summary"
                 and r["fields"]["solution"] == solve["name"]}
    if not summaries:
        _outside("NO_SUMMARY", "Bind a state or flux summary to the requested decision.", solve)
    # This proof controls direct scalar answers. A nonlinear projection, a
    # threshold crossing or another solve needs a separate sensitivity bound.
    targets = {}
    for row in rows.values():
        if row["operation"] != "answer" or solve["name"] not in _ancestors(rows, row):
            continue
        expr = row["fields"]["value"]
        summary = summaries.get(expr["fields"]["name"]) if expr.get("kind") == "name" else None
        if summary is None or summary["fields"]["mode"] not in {"mean", "instant"}:
            _outside("UNSUPPORTED_DECISION_MAP", "Use a direct point or mean with an affine observation map.", row)
        if summary["fields"]["window"] == "horizon" or Q(summary["fields"]["window"]) != horizon:
            _outside("DIFFERENT_WINDOW", "Use the method horizon for the decision window.", summary)
        coefficients, _ = system.observable(summary)
        gain = sum((max(abs(lo), abs(hi)) for lo, hi in coefficients), Q())
        if gain == 0:
            _outside("ZERO_SENSITIVITY", "The proposed observation cannot distinguish state changes.", summary)
        targets[row["name"]] = (summary, gain)
    if not targets:
        _outside("MISSING_DECISION", "Supply a supported summary and an answer for the solved states.", solve)
    covered, result = set(), []
    for row in rows.values():
        if row["operation"] != "allocation":
            continue
        plan = row["requirements"]
        parts = {rows[part]["fields"]["binding"] for part in row["fields"]["components"]}
        selected = sorted(targets.keys() & parts)
        if not selected:
            continue
        if plan["status"] != "COVERED":
            _outside("OPEN_DECISION_MARGIN", "The proposed band does not separate the decision after reserve.", row)
        for binding in selected:
            target = rows[binding]["fields"]["target"]
            summary, gain = targets[binding]
            for key, condition in sorted(plan["conditions"].items()):
                bound = condition.get("component_limits", {}).get(target)
                if not bound:
                    continue
                allocated = Q(bound["allocated"])
                # The numerical contribution must fit its own proposed band
                # and the remaining decision slack, without borrowing reserve.
                free = Q(bound["maximum"]) - allocated
                if min(free, allocated) <= 0:
                    _outside("NO_NUMERICAL_MARGIN", "Allocate positive error and leave positive decision slack.", row)
                result.append({"allocation": row["name"], "allocation_identity": row["identity"],
                               "predicate": key, "answer": binding, "observable": summary["name"],
                               "dimension": summary["dimension"], "mode": summary["fields"]["mode"],
                               "operator_gain": wire(gain), "proposed_error_si": wire(allocated),
                               "slack_si": wire(free), "tolerance_si": wire(min(free, allocated)),
                               "strict": bound["exclusive"]})
                if len(result) > MAX_TARGETS:
                    _outside("TARGET_LIMIT", "At most 64 numerical targets can share one solve.", row)
                covered.add(binding)
    if targets.keys() != covered:
        _outside("MISSING_ALLOCATION", "Bind every affected answer to an ordered decision and allowance.", solve)
    return result


def _interval(value):
    return list(map(wire, value))


def _plan(rows, solve, method, body):
    opts = method["selection_request"]
    horizon, step = Q(opts["horizon_s"]), Q(opts["step_s"])
    if opts["space"] != "lumped":
        _outside("SPATIAL_EVIDENCE_REQUIRED", "Supply a mesh-specific stability argument.", method)
    if solve["fields"]["iterations"] != 1:
        _outside("ITERATION_POLICY", "Direct affine methods take one simultaneous update per step.", solve)
    for key in solve["fields"]["boundaries"]:
        if rows[key]["fields"]["family"] != "ledger":
            _outside("BOUNDARY_OPERATOR", "A prescribed face value or flux needs a spatial discretization.", rows[key])
    if (horizon / step).denominator != 1:
        _outside("UNALIGNED_STEP", "Choose a base step that divides the horizon exactly.", method)
    system = affine_operator.derive(rows, solve)
    targets = _targets(rows, solve, system, horizon)
    scale = max(max(abs(x), abs(y)) for x, y in system.opening)
    if scale <= 0:
        _outside("ZERO_RELATIVE_SCALE", "A zero opening needs an absolute state-error scale.", solve)
    tolerance = scale * Q(opts["relative_tolerance"])
    body.update(state_tolerance_si=wire(tolerance), scale_si=wire(scale), targets=targets,
                operator={"states": list(system.states), "dimension": list(system.dimension),
                          "matrix_per_s": [[_interval(pair) for pair in r] for r in system.matrix],
                          "bias_si_per_s": [_interval(pair) for pair in system.bias],
                          "opening_si": [_interval(pair) for pair in system.opening]})
    # A change in the requested method must not rename the physical system.
    # Bind every driving original and decision margin, excluding update identity.
    body["meaning"] = digest({
        "operator": body["operator"], "horizon": opts["horizon_s"],
        "equations": [rows[k]["identity"] for k in system.equations],
        "boundaries": [rows[k]["identity"] for k in solve["fields"]["boundaries"]],
        "guards": [rows[k]["identity"] for k in solve["fields"]["guards"]],
        "targets": [{k: v for k, v in target.items() if k != "allocation_identity"} for target in targets],
        "observables": [rows[t["observable"]]["fields"] for t in targets],
        "claims": [rows[t["allocation"]]["requirements"]["target"] for t in targets],
    })
    best, choice = None, None
    previous = {}
    for level in range(opts["levels"]):
        h = step / 2**level
        steps = int(horizon / h)
        for priority, scheme in enumerate(SCHEMES):
            reasons = []
            row = {"level": level, "step_s": wire(h), "steps": steps, "scheme": scheme,
                   "exclusions": reasons, "work": 0, "targets": []}
            body["candidates"].append(row)
            if opts["time"] not in ("automatic", scheme):
                reasons.append("OUTSIDE_OVERRIDE")
                continue
            if steps > MAX_STEPS:
                reasons.append("STEP_LIMIT")
                continue
            trial = affine_stability.estimate(system, scheme, h, horizon)
            row["assumptions"] = trial["assumptions"]
            row.update(stability=trial["stability"], grid_work=trial["work"])
            reasons.extend(trial["exclusions"])
            coarser = previous.get(scheme)
            previous[scheme] = row
            if reasons:
                continue
            row["endpoint_error_si"] = wire(trial["endpoint_error"])
            row["mean_error_si"] = wire(trial["mean_error"])
            if trial["endpoint_error"] > tolerance:
                reasons.append("STATE_TOLERANCE")
            for i, target in enumerate(targets):
                error = trial["mean_error"] if target["mode"] == "mean" else trial["endpoint_error"]
                projected = Q(target["operator_gain"]) * error
                allowed = Q(target["tolerance_si"])
                within = projected < allowed if target["strict"] else projected <= allowed
                row["targets"].append({"index": i, "error_si": wire(projected), "within": within})
                if not within and "DECISION_TOLERANCE" not in reasons:
                    reasons.append("DECISION_TOLERANCE")
            if coarser is None or "endpoint_error_si" not in coarser:
                reasons.append("NEEDS_STABLE_COARSER_GRID")
                continue
            row["work"] = trial["work"] + coarser["grid_work"]
            row["coarser_step_s"] = coarser["step_s"]
            if row["work"] > opts["work"]:
                reasons.append("WORK_LIMIT")
            if not reasons:
                score = row["work"], trial["endpoint_error"], priority, level
                if best is None or score < best:
                    best, choice = score, row
    if choice:
        body["assumptions"].extend(choice["assumptions"])
        binding = {"system": solve["identity"], "meaning": body["meaning"], "selected": choice}
        body["choice"] = {**choice, "identity": digest(binding)}
    else:
        body["diagnostic"] = {"code": "NO_ADMISSIBLE_GRID", "node": method["name"],
                              "detail": "Inspect stability and error exclusions on each grid before "
                                        "increasing levels, changing the method or revising the work limit."}


def select(rows, solve):
    method = rows[solve["fields"]["method"]]
    opts = method["selection_request"]
    body = {
        "format": FORMAT, "solve": solve["name"], "system": solve["identity"],
        "method": method["identity"], "requested": opts,
        "mode": "automatic" if opts["time"] == "automatic" else "manual",
        "assumptions": [
            "Obtain independently admissible originals inside every declared input range.",
            "Establish that all guards and boundary ledgers hold on the trajectory.",
            "The proposed answer enclosure must still be justified for the actual physical system.",
        ],
        "refinement": ["Compute two successive stable grids using the same originals.",
                       "Check actual work and exact update residuals at both levels.",
                       "Compare aligned summaries against both error bounds and decision slack."],
        "work_unit": "dense arithmetic operation per single realization",
        "candidates": [], "choice": None, "diagnostic": None,
        "held_observations_used": False, "execution_authorized": False, "convergence_established": False,
    }
    try:
        _plan(rows, solve, method, body)
    except affine_operator.Unsupported as error:
        body["diagnostic"] = {"code": error.code, "detail": error.detail, "node": error.node}
    body["status"] = "CONDITIONAL_CHOICE" if body["choice"] else "BLOCKED_METHOD"
    body["candidate_count"] = len(body["candidates"])
    return {**body, "identity": digest(body)}


def select_all(graph):
    """Bind a choice after lowering the decision, without adding a cycle to the physics."""
    rows = graph.rows
    solves = sorted(name for name, r in rows.items() if r["operation"] == "solve"
                    and "selection_request" in rows[r["fields"]["method"]])
    insist(len(solves) <= MAX_SOLVES, "LIMIT", "At most 32 method selections per investigation", graph.block)
    if solves:
        # Bound repeated dependency walks before considering the numerical grids.
        answers = sum(r["operation"] == "answer" for r in rows.values())
        edges = sum(1 + len(r["dependencies"]) for r in rows.values())
        insist(len(solves) * max(1, answers) * edges <= 1_000_000, "LIMIT",
               "Reduce the number of decision maps sharing solver searches", graph.block)
    return [select(rows, rows[name]) for name in solves]


def describe(selection):
    prefix = selection["solve"] + "  " + selection["mode"] + "  " + selection["status"]
    if issue := selection["diagnostic"]:
        return f"{prefix}  {issue['node']}  {issue['code']}  {issue['detail']}"
    choice = selection["choice"]
    return (f"{prefix}  {choice['scheme']} at {choice['step_s']} s  "
            f"work for two grids {choice['work']}  endpoint bound {choice['endpoint_error_si']} SI")
