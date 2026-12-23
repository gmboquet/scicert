"""Explain a blocked affine selection from its compiled candidates and dependency graph."""
from fractions import Fraction as Q

from .affine_selection import MAX_STEPS
from .diagnostic_report import finding, interval, unit


def _site(row, field=None):
    span = row["source_map"]["arguments"].get(field, row["span"])
    return {"source_sha256": row["source_sha256"], "span": span}


def _affected(rows, solve):
    """Follow the graph's topological order, excluding unrelated decision predicates."""
    affected = {solve}
    claims = []
    for row in rows.values():
        if not any(edge["name"] in affected for edge in row["dependencies"]):
            continue
        affected.add(row["name"])
        if row["operation"] == "requirement":
            for key, condition in row["requirements"]["conditions"].items():
                answers = sorted(affected.intersection(condition["assignments"]))
                if answers:
                    claims.append({"predicate": key, "answers": answers, "goal": row["name"],
                                   "identity": row["identity"], "target": row["requirements"]["target"]})
    return claims


def _detail(rows, selection, claims, emit):
    problem = selection["diagnostic"]
    code, name = problem["code"], problem["node"]
    row = rows.get(name, rows[selection["solve"]])
    field = {"law": "value", "balance": "rate", "boundary": "family", "source": "asset",
             "summary": "value", "answer": "value"}.get(row["operation"])
    field = {"UNALIGNED_STEP": "step", "DIFFERENT_WINDOW": "window", "ITERATION_POLICY": "iterations",
             "SPATIAL_EVIDENCE_REQUIRED": "space"}.get(code, field)
    units = unit(row["dimension"])
    if field == "rate" and row["field_types"]["rate"]["name"] == "Quantity":
        units = unit(row["field_types"]["rate"]["arguments"][0])
    options = dict(quantity=name, units=units)
    action = problem["detail"]
    alternatives = ["The governing law may require a separate numerical argument.",
                    "An equivalent supported formulation may preserve the physical assumptions."]
    if code == "NONLINEAR":
        alternatives = ["The nonlinear dependence may be necessary over the full state range.",
                        "An affine approximation may suffice on a smaller verified range."]
        action = ("Bound the nonlinear remainder over the reachable states and compare it with the decision "
                  "margin, or supply an independently justified nonlinear enclosure.")
    elif code == "MISSING_RANGE":
        alternatives = ["The coefficient may be constant but poorly measured.",
                        "The coefficient may vary over the forecast horizon."]
        action = f"Obtain timed measurements for {name} and justify lower and upper bounds over the full horizon."
    elif code in {"DIFFERENT_WINDOW", "UNALIGNED_STEP"}:
        expected = selection["requested"]["horizon_s"]
        actual = row["fields"][field]
        options.update(quantity="observation window" if field == "window" else "base step", units="s",
                       required=interval(expected, expected) if field == "window" else None,
                       observed=interval(actual, actual) if actual != "horizon" else None)
        alternatives = ["The observation support may be correct and the grid misaligned.",
                        "The requested solve horizon may refer to a different physical interval."]
    elif code == "OPEN_DECISION_MARGIN":
        for key, item in sorted(row["requirements"]["conditions"].items()):
            if item["status"] == "COVERED" or "margin" not in item:
                continue
            typ = item["units"]
            options.update(quantity=f"{key} decision margin",
                           units=unit(typ["arguments"][0]) if typ["name"] == "Quantity" else "1",
                           required=interval(item["required_margin"], None, strict=item["strict"]),
                           observed=interval(*item["margin"]), evidence={"margin_predicate": key})
            break
        alternatives = ["A wide proposed allowance may span the reserve.",
                        "The proposed center may already be on the wrong side of the decision."]
        action = "Measure the uncertain inputs and rederive the allowance and margin while preserving the reserve."
    elif code == "NO_NUMERICAL_MARGIN":
        targets = {rows[a]["fields"]["target"] for claim in claims if claim["goal"] == row["fields"]["goal"]
                   for a in claim["answers"]}
        for key, condition in sorted(row["requirements"]["conditions"].items()):
            limits = condition.get("component_limits", {})
            for target in sorted(targets.intersection(limits)):
                bound = limits[target]
                allocated = Q(bound["allocated"])
                slack = min(allocated, Q(bound["maximum"]) - allocated)
                if slack <= 0:
                    typ = condition["units"]
                    return emit(code, row, "components", f"{name} leaves no numerical allowance for {target}.",
                                quantity=f"{key} available numerical margin",
                                units=unit(typ["arguments"][0]) if typ["name"] == "Quantity" else "1",
                                required=interval(Q(0), None, strict=True), observed=interval(slack, slack),
                                evidence={"margin_predicate": key, "target_name": target, "component_limit": bound},
                                alternatives=["The allocated tolerance may be zero.",
                                              "The proposed band may use all remaining decision slack."],
                                next_step="Independently justify a positive allowance below the available margin.")
    elif code in {"BOUNDARY_OPERATOR", "SPATIAL_EVIDENCE_REQUIRED"}:
        alternatives = ["Local gradients may control the decision.",
                        "A lumped balance may suffice if spatial variation is independently bounded."]
        action = "Compare face fluxes across mesh refinements and justify the spatial error against the decision margin."
    elif code == "ZERO_RELATIVE_SCALE":
        solve = rows[selection["solve"]]
        stock = rows[solve["fields"]["equations"][0]]["fields"]["field"]
        options.update(quantity="opening scale", units=unit(rows[stock]["dimension"]),
                       required=interval(Q(0), None, strict=True), observed=interval(Q(0), Q(0)))
    message = f"{name} blocks {selection['solve']}. " + problem["detail"].rstrip(".") + "."
    return emit(code, row, field, message, alternatives=alternatives, next_step=action, **options)


def _trials(selection, method, emit):
    """Prefer a feasible correction over a routine exclusion on the first coarse grid."""
    requested = selection["requested"]
    trials = [t for t in selection["candidates"] if "OUTSIDE_OVERRIDE" not in t["exclusions"]]
    pairs = [t for t in trials if "coarser_step_s" in t]
    accurate = [t for t in pairs if t["exclusions"] == ["WORK_LIMIT"]]
    if accurate:
        trial = min(accurate, key=lambda t: t["work"])
    elif pairs:
        # Both bounds decrease with step for a fixed affine operator. Never
        # combine the cost of one pair with the accuracy of a different pair.
        trial = min(pairs, key=lambda t: (Q(t["step_s"]), t["work"]))
    else:
        evaluated = [t for t in trials if "stability" in t]
        trial = evaluated[-1] if evaluated else trials[0]
        if "NEEDS_STABLE_COARSER_GRID" in trial["exclusions"] and any("STEP_LIMIT" in t["exclusions"] for t in trials):
            trial = next(t for t in trials if "STEP_LIMIT" in t["exclusions"])
    evidence = {"candidate": {k: trial[k] for k in ("scheme", "level", "step_s", "steps", "work",
                             "coarser_step_s", "stability", "exclusions") if k in trial}}
    label = f"{selection['solve']} with {trial['scheme']} at {trial['step_s']} s"
    reasons = trial["exclusions"]
    if "endpoint_error_si" in trial:
        grid = "the finest stable pair" if pairs else "the available stable grid"
        if "STATE_TOLERANCE" in reasons:
            yield emit("STATE_TOLERANCE", method, "tolerance",
                       f"{label} cannot certify the requested state accuracy on {grid}.",
                       quantity="endpoint error bound", units=unit(selection["operator"]["dimension"]),
                       required=interval(Q(0), selection["state_tolerance_si"]),
                       observed=interval(Q(0), trial["endpoint_error_si"]), evidence=evidence,
                       alternatives=["The grid may be too coarse.", "The coefficient ranges may overstate the defect."],
                       next_step="Refine both grids and compare endpoint bounds at the same horizon and input ranges.")
        for item in trial["targets"]:
            if item["within"]:
                continue
            target = selection["targets"][item["index"]]
            yield emit("DECISION_TOLERANCE", method, "levels",
                       f"{label} does not certify the {target['mode']} for {target['predicate']} within its allowance.",
                       quantity=target["observable"] + " projected error bound", units=unit(target["dimension"]),
                       required=interval(Q(0), target["tolerance_si"], strict=target["strict"]),
                       observed=interval(Q(0), item["error_si"]), evidence={**evidence, "target": target},
                       target=target,
                       alternatives=["The state approximation may be too coarse.",
                                     "The observation map may amplify state errors beyond the remaining margin."],
                       next_step="Compare aligned outputs on finer grids and bound the observation gain independently.")
        if "WORK_LIMIT" in reasons:
            qualifier = "The least costly accurate pair" if accurate else "This refinement pair"
            yield emit("WORK_LIMIT", method, "work", f"{qualifier} for {label} exceeds the work limit.",
                       quantity="two-grid work", units=selection["work_unit"],
                       required=interval(Q(0), Q(requested["work"])), observed=interval(Q(trial["work"]), Q(trial["work"])),
                       evidence=evidence, alternatives=["The permitted work may be insufficient.",
                                                       "A different justified method may require less work."],
                       next_step=(f"Budget at least {trial['work']} work units for this pair and verify actual cost."
                                  if accurate else "Resolve the error exclusions before budgeting a new pair."))
        if pairs:
            return
    stability = trial.get("stability", {})
    if "OPEN_CONTINUOUS_STABILITY" in reasons:
        value = stability["logarithmic_norm_upper_per_s"]
        yield emit("OPEN_CONTINUOUS_STABILITY", method, "time",
                   f"{label} lacks a nonexpansive bound for the continuous equations.",
                   quantity="logarithmic norm upper bound", units="s^-1",
                   required=interval(None, Q(0)), observed=interval(value, value), evidence=evidence,
                   alternatives=["Physical growth may amplify errors.", "Joint rate constraints may tighten the bound."],
                   next_step="Check the signed rate ranges or derive a growth bound before changing the step.")
    elif "OPEN_EULER_STABILITY" in reasons:
        value = stability["step_norm_upper"]
        yield emit("OPEN_EULER_STABILITY", method, "step", f"{label} lacks a nonexpansive Euler update bound.",
                   quantity="update norm upper bound", units="1",
                   required=interval(Q(0), Q(1)), observed=interval(value, value), evidence=evidence,
                   alternatives=["The time step may be too long.", "A direct implicit update may be appropriate."],
                   next_step="Reduce the step until two successive grids satisfy the norm limit, or explicitly request "
                             "backward Euler and verify the linear solve residual.")
    elif "STEP_LIMIT" in reasons:
        value = Q(trial["steps"])
        yield emit("STEP_LIMIT", method, "step", f"{label} needs too many steps.", quantity="steps", units="steps",
                   required=interval(Q(1), Q(MAX_STEPS)), observed=interval(value, value), evidence=evidence,
                   alternatives=["The horizon may cover more time than intended.", "The step may be too small."],
                   next_step="Check the time units and select a dividing step within the grid limit.")
    elif "NEEDS_STABLE_COARSER_GRID" in reasons:
        yield emit("NEEDS_STABLE_COARSER_GRID", method, "levels", f"{label} has no stable predecessor.",
                   quantity="consecutive stable grids", units="grids",
                   required=interval(Q(2), None), observed=interval(Q(1), Q(1)), evidence=evidence,
                   alternatives=["An earlier grid failed stability.", "A finer companion grid is still needed."],
                   next_step="Request another refinement and recheck the error and work for both grids.")
    else:
        yield emit(reasons[0], method, "step", f"{label} has no certified stable pair.",
                   quantity="integration step", units="s", observed=interval(trial["step_s"], trial["step_s"]),
                   evidence=evidence, alternatives=["The operator bounds or grid may exceed the supported limits."],
                   next_step="Check the exact coefficient sizes, grid and recorded stability exclusions.")


def findings(graph):
    """Describe blocked requests without choosing a method or inspecting scientific data."""
    rows = {row["name"]: row for row in graph["nodes"]}
    result = []
    for selection in graph.get("method_selections", ()):
        if selection["status"] != "BLOCKED_METHOD":
            continue
        solve = rows[selection["solve"]]
        method = rows[solve["fields"]["method"]]
        claims = _affected(rows, solve["name"])

        def emit(code, row, field, message, *, target=None, evidence=None, **details):
            focused = claims
            related = [_site(solve, "method")]
            if target:
                allocation = rows[target["allocation"]]
                focused = [c for c in claims if c["goal"] == allocation["fields"]["goal"]
                           and c["predicate"] == target["predicate"]]
                related.extend([_site(allocation), _site(rows[target["observable"]])])
            if component := row["source_map"].get("component"):
                related.append({"span": component["span"], "source_sha256": component["source_sha256"]})
            if focused:
                goal = rows[focused[0]["goal"]]
                related.append({"source_sha256": goal["source_sha256"],
                                "span": goal["source_map"]["conditions"][focused[0]["predicate"]]})
            paired = {"selection": selection["identity"], "mode": selection["mode"], "solve": selection["solve"],
                      "system": selection["system"], "method": selection["method"], "requested": selection["requested"],
                      "claim_identities": focused, **(evidence or {})}
            return finding("METHOD_" + code, "solver", message, **_site(row, field),
                           claims=sorted({c["predicate"] for c in focused}), related=related,
                           evidence=paired, **details)

        if selection["diagnostic"]["code"] == "NO_ADMISSIBLE_GRID":
            result.extend(_trials(selection, method, emit))
        else:
            result.append(_detail(rows, selection, claims, emit))
    return result
