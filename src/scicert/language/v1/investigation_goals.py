"""Joint risk budgets over alternatives derived from the original decision."""
from __future__ import annotations

from fractions import Fraction

from scicert.core.errors import require
from .compiler import digest
from .investigation_forms import insist
from .investigation_requirements import _amount


def _probability(node):
    value = _amount(node)
    insist(0 <= value <= 1, "RISK", "use a literal probability in [0, 1]", node)
    return value


def _restrict(limits, name, budget, condition):
    """Intersect the one-coordinate bounds for all occurrences of a shared leaf."""
    looser = limits.get(name)
    if looser is None or Fraction(looser["maximum"]) > Fraction(budget["maximum"]):
        limits[name] = {**budget, "binding_conditions": [condition]}
    elif Fraction(looser["maximum"]) == Fraction(budget["maximum"]):
        looser["binding_conditions"].append(condition)
        looser["exclusive"] |= budget["exclusive"]


def _route(path, plan, allocation, parts, hazards, risk):
    needed, bounds = set(), {}
    for condition in path["requires"]:
        needed.update(plan["conditions"][condition]["assignments"])
        for target, budget in allocation["conditions"][condition].get("component_limits", {}).items():
            _restrict(bounds, target, budget, condition)
    missing = sorted(needed - parts.keys())
    # Each hazard bounds one union, even when its members occur in several
    # conditions. Distinct hazards use the union bound without independence.
    joint = {hazards[parts[k]][0]: hazards[parts[k]][1] for k in needed if k in parts}
    total = sum(joint.values(), Fraction(0))
    # Keep the raw sum for diagnosis. At risk one, the probability
    # ceiling alone suffices, even when the union bound exceeds one.
    upper = min(Fraction(1), total)
    limits = {name: "1" if risk == 1 else str(risk - (total - cost)) for name, cost in joint.items()}
    if path["status"] == "IMPOSSIBLE":
        status = "IMPOSSIBLE"
    elif missing or path["status"] != "COVERED":
        status = "OPEN"
    elif upper > risk:
        status = "OVER_BUDGET"
    else:
        status = "CONDITIONALLY_FEASIBLE"
    return {"all": path["requires"], "missing": missing, "status": status,
            "tolerance_limits": bounds, "hazards": sorted(joint), "risk_limits": limits,
            "risk_sum": str(total) if not missing else None,
            **({"risk_upper_bound": str(upper)} if not missing and total > 1 else {}),
            "risk_slack": str(risk - upper) if not missing else None}


def compile_budget(g, name, fields):
    args = g.args[name]
    if g.ops[name] == "hazard":
        return {"joint_upper_bound": str(_probability(args["bound"])), "established": False}, {}
    goal = g.rows[fields["goal"]]
    plan = goal["requirements"]
    risk = _probability(args["risk"])
    hazards, designs, feasible, used = {}, {}, set(), set()
    locations, leaves = {}, {}
    for hazard in fields["hazards"]:
        record = g.rows[hazard]
        bound = Fraction(record["requirements"]["joint_upper_bound"])
        for component in record["fields"]["components"]:
            insist(component not in hazards, "RISK", f"multiple risk assignments for {component}", args["hazards"])
            hazards[component] = hazard, bound

    for key in fields["designs"]:
        design = g.rows[key]
        insist(design["fields"]["goal"] == fields["goal"], "REQUIREMENT",
               f"{key} uses another goal", args["designs"])
        allocation = design["requirements"]
        parts = {}
        for component in design["fields"]["components"]:
            insist(component in hazards, "RISK", f"declare a failure bound for {component}", args["hazards"])
            part = g.rows[component]
            binding = part["fields"]["binding"]
            parts[binding] = component
            used.add(component)
            if component not in leaves:
                row = g.rows[binding]
                conditions = [k for k, info in plan["conditions"].items() if binding in info["assignments"]]
                leaves[component] = {
                    "observable": row["fields"]["value"], "answer": binding, "value_inputs": row["dependencies"],
                    "unknown": row["fields"]["target"], "allocation": part["requirements"],
                    "hazard": hazards[component][0], "conditions": conditions,
                    "parents": [fields["goal"], name], "designs": [],
                }
                locations[component] = {"allowance": part["span"], "observable": row["span"],
                                        "limits": {k: goal["source_map"]["conditions"][k] for k in conditions}}
            leaves[component]["designs"].append(key)
        routes = [_route(path, plan, allocation, parts, hazards, risk) for path in allocation["alternatives"]]
        statuses = {r["status"] for r in routes}
        status = next(s for s in ("CONDITIONALLY_FEASIBLE", "OPEN", "OVER_BUDGET", "IMPOSSIBLE") if s in statuses)
        if status == "CONDITIONALLY_FEASIBLE":
            # A renamed copy of the same allocation is not another solution.
            feasible.add(digest({"allowances": {b: leaves[p]["allocation"] for b, p in parts.items()},
                                 "reserve": design["fields"].get("reserve")}))
        designs[key] = {"any": routes, "status": status}

    insist(used == hazards.keys(), "RISK", "a risk component is outside the selected designs", args["hazards"])
    if len(feasible) > 1:
        outcome = "NON_UNIQUE"
    elif feasible:
        outcome = "ONE_COVERED_DESIGN"
    elif all(d["status"] == "IMPOSSIBLE" for d in designs.values()):
        outcome = "INFEASIBLE"
    elif any(d["status"] == "OPEN" for d in designs.values()):
        outcome = "OPEN"
    else:
        outcome = "OVER_BUDGET"
    policy = {"goal": goal["identity"], "target": plan["target"], "population": fields["population"],
              "risk": str(risk), "method": "joint_events_union_bound/1"}
    return {"policy": policy, "policy_identity": digest(policy), "leaves": leaves,
            "designs": designs, "status": outcome, "distinct_covered_designs": len(feasible),
            "adoption": "REQUIRED", "established": False}, locations


def adoption_request(source, name, *, population, dependencies=()):
    """Bind a full denominator selected independently of the component search."""
    statement, _ = _adoption(source, name, population, dependencies)
    return statement


def _adoption(source, name, population, dependencies):
    from scicert.core.codec import decode, raw_digest
    from .assurance import _is_digest
    from .scheduler import schedule_investigation

    compiled = schedule_investigation(source, dependencies=dependencies)
    graph = compiled["graph"]
    row = next((n for n in graph["nodes"] if n["name"] == name and n["sort"] == "Ultimate"), None)
    require(row is not None, "GOAL_TARGET")
    policy = row["requirements"]["policy"]
    require(type(population) is bytes, "GOAL_POPULATION")
    roster = decode(population)
    require(type(roster) is dict and roster.keys() == {"format", "population", "members"}
            and roster["format"] == "scicert-opportunities/1" and roster["population"] == policy["population"],
            "GOAL_POPULATION")
    members = roster["members"]
    require(type(members) is list and members and all(map(_is_digest, members))
            and members == sorted(set(members)), "GOAL_DENOMINATOR")
    return {"format": "scicert-ultimate-adoption/1", "source": graph["source_sha256"],
            "compilation": compiled["compilation"], "graph": graph["identity"], "ultimate": row["identity"],
            "policy": row["requirements"]["policy_identity"], "target": policy["target"],
            "roster": raw_digest(population), "denominator": len(members)}, members


def review_adoption(source, name, *, population, registered, authorization, attachments, trust,
                    reviewer, proposer, now, max_age, dependencies=()):
    """Review the whole policy and roster. Route selection and field skill remain open."""
    from scicert.core.codec import canonical, raw_digest
    from scicert.evidence.attestations import verify_attestation
    from scicert.policy.trust_snapshot import TrustSnapshot

    statement, members = _adoption(source, name, population, dependencies)
    subject = raw_digest(canonical(statement))
    require(type(registered) is str and registered == subject, "GOAL_REGISTRATION_CHANGED")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "GOAL_STALE_TRUST")
    issuers = trust.issuers
    require(reviewer in issuers and proposer in issuers and type(authorization) is dict
            and authorization.get("signer_id") == reviewer
            and issuers[reviewer]["public_key"] != issuers[proposer]["public_key"], "GOAL_INDEPENDENT_REVIEW")
    withdrawn = trust.withdrawn | trust.advisories
    # Removing an opportunity changes the denominator and needs new registration.
    require(withdrawn.isdisjoint(statement.values()) and withdrawn.isdisjoint(members), "GOAL_WITHDRAWN")
    body = verify_attestation(authorization, attachments, issuers, subject=subject, purpose="risk-allocation",
                              evaluation_time=now, max_age=max_age, withdrawn=withdrawn)
    require(canonical(body) == canonical(statement), "GOAL_ADOPTION")
    return {"request": statement, "registration": subject, "reviewer": reviewer, "trust": trust.identity(),
            "signature": authorization["signature"]["sha256"], "issued_at": authorization["issued_at"],
            "reviewed_at": now, "adoption": "REVIEWED", "component_bounds_established": False,
            "operational_skill_established": False}
