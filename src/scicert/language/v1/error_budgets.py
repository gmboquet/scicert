"""Conditional error composition for an authored investigation.

The arithmetic accounts for stated assumptions, including across assignments.
It does not turn a proposed center into an observed or simulated quantity.
"""
from __future__ import annotations

from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire
from .investigation_forms import insist
from .runtime import propagate_error

FORMAT = "scicert-decision-uncertainty/1"
REQUIRED = ("discretization", "timing", "measurement", "parameter", "initial_state",
            "approximation", "structural")
COVERED = "CONDITIONAL_COVERAGE"
OUTSIDE = "CONDITIONAL_EXCLUSION"
OPEN = "INCONCLUSIVE"
CONFLICT = "CONFLICTING_REFERENCE"
NUMERICAL = frozenset({"discretization", "iteration", "roundoff"})


def _term(name, cause, factor, effect, dimension):
    return {"name": name, "cause": cause, "factor": factor,
            "effect": Q(effect) if effect is not None else None, "dimension": tuple(dimension)}


def _method(rows, binding, design, selections):
    value = rows[binding]["fields"]["value"]
    if value.get("kind") != "name":
        return None
    observable = rows.get(value["fields"]["name"])
    if not observable or observable["operation"] != "summary":
        return None
    solve = observable["fields"]["solution"]
    selected = next((s for s in selections if s["solve"] == solve), None)
    if not selected:
        return None
    result = {"selection": selected["identity"], "solve": solve,
              "fine": None, "coarse": None, "status": selected["status"]}
    chosen = selected["choice"]
    if not chosen:
        return result
    index = next((i for i, t in enumerate(selected["targets"])
                  if t["answer"] == binding and t["allocation"] == design), None)
    if index is None:
        return result
    prior = next(c for c in selected["candidates"]
                 if c["scheme"] == chosen["scheme"] and c["level"] == chosen["level"] - 1)
    for label, candidate in (("coarse", prior), ("fine", chosen)):
        result[label] = {"step_s": candidate["step_s"], "error_si": candidate["targets"][index]["error_si"]}
    return result


def _terms(row, contracts, method, level):
    key, dim = row["name"], row["dimension"]
    terms = [_term(t["name"], t["cause"], t["factor"], t["effect_si"], dim)
             for t in contracts if t["binding"] == key]
    if method:
        value = method[level]["error_si"] if method[level] else None
        terms.append(_term("grid." + key, "discretization", "grid." + key, value, dim))
    declared = {term["cause"] for term in terms}
    for cause in REQUIRED:
        if cause not in declared:
            missing = f"missing.{key}.{cause}"
            terms.append(_term(missing, cause, missing, None, dim))
    return terms


def _reference(bands, arithmetic):
    """Compare to the mathematical reference before adding physical discrepancies."""
    outcomes = []
    common = None
    for band in bands:
        lo, hi = map(Q, band["bounds_si"])
        common = (lo, hi) if common is None else (max(common[0], lo), min(common[1], hi))
        status, gap = "UNRESOLVED", None
        if arithmetic is not None:
            a, b = map(Q, arithmetic)
            gap = max(a - hi, lo - b, Q(0))
            status = "DISJOINT" if gap else "OVERLAP"
        outcomes.append({**band, "comparison": status, "gap_si": None if gap is None else wire(gap)})
    conflict = (common is not None and common[0] > common[1]) or any(
        b["comparison"] == "DISJOINT" for b in outcomes)
    return {"bands": outcomes, "mathematical_enclosure_si": arithmetic,
            "status": CONFLICT if conflict else "NOT_SUPPLIED" if not bands else
            "UNRESOLVED" if arithmetic is None else "OVERLAP", "independence_established": False}


def _decision(bounds, reserve, strict):
    if bounds is None:
        return OPEN
    lo, hi = map(Q, bounds)
    if lo > reserve or lo == reserve and not strict:
        return COVERED
    if hi < reserve or hi == reserve and strict:
        return OUTSIDE
    return OPEN


def _conditions(design, assignments, site):
    """Use the exact signed sensitivities of the existing affine predicates."""
    conditions = {}
    for key, spec in design["conditions"].items():
        if "margin" not in spec:
            conditions[key] = {"status": OPEN, "reason": spec.get("missing", "unknown_decision_map")}
            continue
        # The center is recovered from the symmetric allocation. Its proposed
        # radii never enter the recomputation with independently specified effects.
        center = sum(map(Q, spec["margin"]), Q()) / 2
        effects = []
        dimension = tuple(spec["units"]["arguments"][0]) if spec["units"]["name"] == "Quantity" else (0,) * 7
        for target, limits in spec["component_limits"].items():
            shift, terms = assignments[target]
            slope = Q(limits["slope"])
            center += shift * slope
            for t in terms:
                effect = t["effect"]
                effects.append({**t, "effect": None if effect is None else slope * effect})
        insist(len(effects) <= 256, "LIMIT", "Split the predicate into smaller error budgets", site)
        report = propagate_error(center, effects, dimension)
        reserve = Q(spec["required_margin"])
        threshold = _decision(report["bounds_si"], Q(0), spec["strict"])
        protected = _decision(report["bounds_si"], reserve, spec["strict"])
        conditions[key] = {
            "status": threshold if threshold == protected else OPEN,
            "threshold_status": threshold, "reserve_status": protected,
            "margin": report, "required_margin_si": wire(reserve), "strict": spec["strict"],
            "units": spec["units"], "proposal": spec["status"],
        }
    alternatives = []
    for path in design["alternatives"]:
        statuses = {conditions[k]["status"] for k in path["requires"]}
        verdict = OUTSIDE if OUTSIDE in statuses else OPEN if OPEN in statuses else COVERED
        alternatives.append({"requires": path["requires"], "status": verdict})
    flags = {a["status"] for a in alternatives}
    status = COVERED if COVERED in flags else OPEN if OPEN in flags or not flags else OUTSIDE
    return {"conditions": conditions, "alternatives": alternatives, "status": status}


def _stage(rows, budget, contracts, bands, methods, level, site, centers):
    design = rows[budget["design"]]
    assigned, errors = {}, {}
    for part in design["fields"]["components"]:
        allowance = rows[part]
        req = allowance["requirements"]
        key = allowance["fields"]["binding"]
        dimension = tuple(rows[key]["dimension"])
        proposed = Q(req["center"])
        center = proposed if centers is None else centers[key]
        terms = _terms(rows[key], contracts, methods.get(key), level)
        total = propagate_error(center, terms, dimension)
        numerical = propagate_error(center, [t for t in terms if t["cause"] in NUMERICAL], dimension)
        reference = _reference([b for b in bands if b["binding"] == key], numerical["bounds_si"])
        # Both the center displacement and the full error radius consume the band.
        allocated = Q(req["errors"]["local:" + key])
        residual = None if total["radius_si"] is None else allocated - abs(center - proposed) - Q(total["radius_si"])
        errors[key] = {"enclosure": total, "numerical": numerical, "reference": reference,
                       "proposed_center_si": wire(proposed), "allocated_si": wire(allocated),
                       "remaining_si": None if residual is None else wire(residual),
                       "within_allocation": None if residual is None else residual >= 0,
                       "dimension": list(dimension)}
        assigned[req["unknown"]] = (center - proposed, terms)
    decision = _conditions(design["requirements"], assigned, site)
    if any(e["reference"]["status"] == CONFLICT for e in errors.values()):
        decision["status"] = CONFLICT
    return {**decision, "answers": errors}


def calculate(rows, name, selections, site, *, centers=None):
    """Use proposed centers or both sets of freshly computed SI means/points."""
    node = rows[name]
    budget = node["error_contract"]
    parts = rows[budget["design"]]["fields"]["components"]
    keys = [rows[p]["fields"]["binding"] for p in parts]
    terms, bands = ([rows[k]["error_contract"] for k in budget[group]]
                    for group in ("terms", "references"))
    methods = {key: m for key in keys if (m := _method(rows, key, budget["design"], selections))}
    for t in terms:
        insist(t["binding"] not in methods or t["cause"] != "discretization", "ERROR_BUDGET",
               "The selected solver supplies discretization. Remove the duplicate grid term.", site)
    stages = {}
    for level in ("fine", "coarse") if methods else ("fine",):
        realized = None
        if centers is not None:
            realized = centers.get(level)
            insist(type(realized) is dict and set(realized) == set(keys), "ERROR_BUDGET",
                   "Provide every answer on each required grid", site)
        stages[level] = _stage(rows, budget, terms, bands, methods, level, site, realized)
    fine = stages["fine"]
    coarse = stages.get("coarse")
    status = fine["status"]
    if coarse:
        if CONFLICT in {status, coarse["status"]}:
            status = CONFLICT
        elif {status, coarse["status"]} == {COVERED, OUTSIDE}:
            status = OPEN
    report = {
        "format": FORMAT, "name": name, "identity_of_declaration": node["identity"],
        "design": budget["design"], "terms": terms, "references": bands, "probe": budget["probe"],
        "center_source": "proposed" if centers is None else "computed",
        "methods": methods, "status": status, "fine": fine, "coarse": coarse,
        "assumptions": [
            "Verify each effect on the stated physical support including any nonlinear remainder.",
            "Shared labels denote one signed perturbation across all assignments. Verify joint bounds.",
            "Verify the same originals, operator, horizon, guards and ledger on each grid.",
            "Iteration and roundoff require separate effects unless updates and solves are exact.",
            "Establish reference accuracy and independence for the same mathematical problem.",
            "Establish the center and compare actual displacement with the proposed allowance.",
        ],
        "execution_authorized": False, "physical_validity": False, "established": False,
    }
    return {**report, "identity": digest(report)}


def lower_all(graph, selections):
    rows = graph.rows
    keys = sorted(k for k, node in rows.items() if node["operation"] == "error_budget")
    insist(len(keys) <= 32, "LIMIT", "Use at most 32 error budgets per investigation", graph.block)
    work = 0
    results = []
    for k in keys:
        contract = rows[k]["error_contract"]
        plan = rows[contract["design"]]
        count = len(contract["terms"]) + len(REQUIRED) * len(plan["fields"]["components"])
        work += count * (1 + len(plan["requirements"]["conditions"]))
        insist(work <= 16384, "LIMIT", "Reduce the number of repeated error projections", graph.members[k])
        results.append(calculate(rows, k, selections, graph.members[k]))
    return results


def describe(report):
    yield f'{report["name"]}  {report["status"]}  ({report["center_source"]} centers, SI units)'
    for level in ("coarse", "fine"):
        stage = report[level]
        if stage is None:
            continue
        for key, answer in stage["answers"].items():
            error = answer["enclosure"]
            extent = " .. ".join(error["bounds_si"] or ()) or "unknown"
            causes = ", ".join(f'{k}={c["radius_si"] or "unknown"}' for k, c in error["by_cause"].items())
            yield f'  {level} {key} {extent}  reference {answer["reference"]["status"]}  {causes}'
        for condition in stage["conditions"].values():
            bounds = condition.get("margin", {}).get("bounds_si")
            yield f'  {level} margin {" .. ".join(bounds) if bounds else "unknown"}  {condition["status"]}'
    yield "  Next observation  " + report["probe"]
