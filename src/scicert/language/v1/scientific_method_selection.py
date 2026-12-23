"""Dispatch information for conditional scalar and coupled solver choices."""
from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_support import budget, label
from .scientific_temporal_events import projections
from .scientific_temporal_scalar import scalar_plan

_SOLVERS = ("forward_euler", "newton", "picard")


def coverage():
    """List manual and automatic routes separately from execution authority."""
    from .affine_selection import MAX_LEVELS, MAX_SOLVES, SCHEMES
    return {
        "scalar_inventory": {
            "automatic": list(_SOLVERS), "manual": ["forward_euler", "backward_euler"],
            "override": "pin", "scope": "One smooth autonomous scalar inventory with a numerical request.",
            "limits": "Shared finite trial and nonlinear-iteration budget capped at 512.",
            "excludes": ["extra equations", "mesh operators", "unbounded arithmetic"],
        },
        "coupled_split": {
            "automatic": [], "manual": ["ordered_split"], "override": "scheme",
            "scope": "An explicitly ordered split over registered participant slabs.",
            "limits": "Work, time alignment, transfer and splitting residuals remain obligations.",
            "excludes": ["automatic ordering", "unqualified joint solution"],
        },
        "investigation": {
            "automatic": list(SCHEMES), "manual": list(SCHEMES),
            "override": "time", "scope": "One to eight coupled affine balances with uniform SI state dimensions.",
            "limits": f"At most {MAX_LEVELS} grids and {MAX_SOLVES} selections. Supply horizon and work.",
            "excludes": ["nonlinear state dependence", "changing operators", "unbound input ranges",
                         "unresolved margin", "spatial discretization"],
            "manual_without_horizon": "Retain the requested update and its open stability obligations.",
        },
        "execution_authorized": False,
    }


def _attempt(template, model, law, request, span, solver, h, tolerance, iterations, available):
    scheme = "forward_euler" if solver == "forward_euler" else "backward_euler"
    options = {"scheme": scheme, "state_error": tolerance, "halvings": 0}
    time = {**template, "scheme": scheme, "maximum_step_s": wire(h),
            "halvings": 0, "state_error_si": wire(tolerance), "budget": available}
    if scheme == "backward_euler":
        options["nonlinear"] = {"solver": solver, "limit": iterations, "residual": Q(0), "algebraic_error": Q(0)}
        time["nonlinear"] = {"solver": solver, "limit": iterations,
                             "residual_si": "0/1", "algebraic_error_si": "0/1"}
    update = digest({k: v for k, v in time.items() if k not in {"events", "samples_s", "all_labels_s", "at"}})
    plan = scalar_plan(model, law, request, span, h, options, available, update)
    outputs = projections(plan, time["all_labels_s"], time["events"])
    time.update(update_identity=update, plan=plan, projection=outputs)
    return {**time, "identity": digest(time)}


def _reasons(time, tolerance):
    plan, outputs = time["plan"], time["projection"]
    if plan["status"] != "CONDITIONAL_COMPLETE_GRID":
        reasons = [plan["status"]]
        if plan["attempts"]:
            last = plan["attempts"][-1]["status"]
            if last != "CONDITIONAL_STEP" and last not in reasons:
                reasons.append(last)
        return reasons
    reasons = ["sample_error@" + item["time_s"] for item in outputs["samples"]
               if read(item["radius_si"]) > tolerance]
    reasons.extend(item["status"] + "@" + item["id"] for item in outputs["events"]
                   if item["status"] not in {"CONDITIONAL_TIME_BRACKET",
                                             "CONDITIONAL_NO_ATTAINMENT_ON_REQUESTED_SUPPORT"})
    return reasons


def choose(raw, template, row, law, request, span, step, options, mesh):
    """Use a shared finite budget for all attempts, including unsuccessful ones."""
    tolerance = options["state_error"]
    pin = label(raw["pin"]) if "pin" in raw else "auto"
    arithmetic = label(raw["precision"]) if "precision" in raw else "exact_rational"
    iterations = budget(raw["iterations"], positive=True, maximum=32) if "iterations" in raw else 8
    model = row["model"]
    scope = {"system": template["model"], "law": template["law"], "state": template["state"],
             "clock": template["clock"], "samples_s": template["samples_s"],
             "events": [{k: v for k, v in e.items() if k != "at"} for e in template["events"]],
             "tolerance_si": wire(tolerance)}
    excluded = []
    if mesh.kind != "array" or mesh["items"]:
        excluded.append("OPEN_SPATIAL_DISCRETIZATION")
    if arithmetic != "exact_rational":
        excluded.append("OPEN_ARITHMETIC_ENCLOSURE")
    if pin not in ("auto", *_SOLVERS):
        excluded.append("UNKNOWN_SOLVER_PIN")
    if (sum(p["role"] == "state" for p in model["ports"]) != 1 or
            any(m["kind"] in {"equation", "constraint"} for m in row["model_members"])):
        excluded.append("OPEN_ADDITIONAL_EQUATIONS")
    if request["numerical_request"] is None:
        excluded.append("OPEN_SYMBOLIC_REQUEST")

    candidates, best, selected = [], None, None
    remaining = min(template["budget"], 512)
    initial = remaining
    for level in range(options["halvings"] + 1):
        h = step / (2**level)
        for priority, solver in enumerate(_SOLVERS):
            reasons = list(excluded)
            if pin != "auto" and solver != pin:
                reasons.append("OUTSIDE_PIN")
            if not reasons and not remaining:
                reasons.append("SEARCH_BUDGET_EXHAUSTED")
            record = {"solver": solver, "level": level, "maximum_step_s": wire(h),
                      "work": 0, "exclusions": reasons}
            candidates.append(record)
            if reasons:
                continue
            time = _attempt(template, model, law, request, span, solver, h, tolerance, iterations, remaining)
            plan = time["plan"]
            remaining -= plan["work"]
            slopes = plan.get("slope_s_inverse")
            projected = time["projection"]
            radii = [read(sample["radius_si"]) for sample in projected["samples"]]
            end = [read(plan["attempts"][i]["end_error_si"]) for i in plan["accepted"]]
            largest = max(radii + end, default=None)
            record.update(method=time["identity"], work=plan["work"], grid=plan["status"],
                          stiffness_indicator=None if slopes is None else wire(h*max(abs(read(x)) for x in slopes)),
                          trial_chain=digest(plan["attempts"]), accepted=len(end),
                          peak_error_si=None if largest is None else wire(largest),
                          events=[{"id": event["id"], "status": event["status"]}
                                  for event in projected["events"]])
            reasons.extend(_reasons(time, tolerance))
            if plan["status"] == "OPEN_STEP_BUDGET" or "REJECT_ITERATION_BUDGET" in reasons:
                reasons.append("SEARCH_BUDGET_EXHAUSTED" if not remaining else "CANDIDATE_TRIAL_CAP")
            if not reasons:
                score = (plan["work"], largest, level, priority)
                if best is None or score < best:
                    best, selected = score, time
    body = {"format": "scicert-storage-selection/1", "meaning": digest(scope), "request": request["identity"],
            "quantity": scope, "mesh": "single_inventory" if mesh.kind == "array" and not mesh["items"] else "unsupported",
            "equation_family": "autonomous_scalar_inventory", "precision": arithmetic, "pin": pin,
            "iteration_limit": iterations, "initial_budget": initial, "spent": initial - remaining,
            "work_unit": "one_trial_or_one_nonlinear_iteration", "candidates": candidates,
            "order": ["work", "peak_requested_or_endpoint_error", "level", "solver_order"],
            "choice": None if selected is None else selected["identity"],
            "status": "BLOCKED_METHOD" if selected is None else "CONDITIONAL_CHOICE",
            "search_complete": not any(
                {"SEARCH_BUDGET_EXHAUSTED", "CANDIDATE_TRIAL_CAP"} & set(candidate["exclusions"])
                for candidate in candidates),
            "held_observations_used": False, "execution_authorized": False}
    return {"selection": {**body, "identity": digest(body)}, "time": selected}


def bind_claims(prediction, rows, properties, claims):
    """Propagate an unqualified method only to claims depending on this prediction."""
    from .modules import _expression_path

    experiment = rows[prediction]["experiment"]
    selection = experiment.get("method_selection")
    if selection is None:
        return None
    targets = {rows[prediction]["identity"], experiment["system"], experiment["method"]}
    by_id = {row["identity"]: row for row in rows.values() if "identity" in row}
    affected = []
    for claim in claims:
        spec = properties[claim]
        prerequisites = [spec["target"], *spec["requires"]["items"]]
        pending = [rows[_expression_path(ref)[0]] for ref in prerequisites]
        seen = set()
        while pending:
            node = pending.pop()
            if node["identity"] in targets:
                affected.append(rows[claim]["name"])
                break
            if node["identity"] not in seen:
                seen.add(node["identity"])
                for parent in node["dependencies"]:
                    if parent["identity"] in by_id:
                        pending.append(by_id[parent["identity"]])
    return {"selection": selection["identity"], "status": selection["status"], "claims": affected,
            "blocked": affected if selection["choice"] is None else []}
