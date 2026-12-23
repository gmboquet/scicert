"""A paired scientific change and one complete decision route, fixed before any reads."""
from .investigation_forms import insist
from .simulation_contract import MAX_WORK


def instrument(graph, name, fields):
    args = graph.args[name]
    target = graph.rows[fields["site"]]
    before = graph.rows[target["fields"]["sensor"]]
    after = graph.rows[fields["sensor"]]
    assessment = graph.rows[fields["comparison"]]
    insist(target["name"] in assessment["fields"]["observations"] and "component" not in target,
           "REVISION", "Choose a directly declared measurement in the assessment", args["site"])
    insist(all(before["fields"].get(k) == after["fields"].get(k) for k in ("readings", "support", "at"))
           and before["type"] == after["type"], "SUPPORT",
           "Keep the same original, units, instrument location and time support", args["sensor"])
    insist("calibration_si" in after and "discrepancy" in after, "REVISION",
           "State the raw response domain and error model of the competing instrument", args["sensor"])
    insist(fields["expect"] != fields["contrary"], "REVISION", "State a contrary outcome", args["contrary"])
    graph.proposals += fields["rounds"] * fields["slots"]
    insist(graph.proposals <= graph.question["budgets"].get("proposals", 0),
           "LIMIT", "Reserve both law and instrument proposals within the question budget", args["slots"])


def lower(graph, row):
    fields, rows = row["fields"], graph.rows
    args = graph.args[row["name"]]
    policy, design, change, run = (rows[fields[k]] for k in ("policy", "design", "change", "run"))
    assessment = rows[change["fields"]["comparison"]]
    goal = run["fields"]["goal"]
    insist(policy["fields"]["goal"] == assessment["fields"]["goal"] == design["fields"]["goal"] == goal
           and design["name"] in policy["fields"]["designs"], "REVISION",
           "Use the adopted decision and a complete design for this solve and comparison", args["design"])
    routes = policy["requirements"]["designs"][design["name"]]["any"]
    insist(fields["route"] <= len(routes), "REVISION", "Number the conjunctions from one", args["route"])
    selection = routes[fields["route"] - 1]
    insist(selection["status"] == "CONDITIONALLY_FEASIBLE", "RISK",
           "Cover every member of the preselected conjunction inside the joint risk limit", args["route"])
    insist(fields["work"] <= MAX_WORK and fields["memory"] <= 16_000_000,
           "LIMIT", "Use up to 20 million operations and 16 million retained bytes per arm", args["work"])
    observed = assessment["fields"]["observations"]
    insist(set(observed) == set(run["fields"].get("projections", ())), "REVISION",
           "Project exactly the held comparisons in the paired issue", args["run"])
    for name in observed:
        match = rows[name]
        sensor = rows[match["fields"]["sensor"]]
        insist("calibration_si" in sensor and "discrepancy" in sensor, "REVISION",
               "Declare both the instrument domain and error radius before pairing", graph.members[sensor["name"]])
    if "inference" in assessment["fields"]:
        fit = rows[assessment["fields"]["inference"]]
        insist("inversion" in fit and set(observed) == set(fit["inversion"]["held"]), "EFFECT",
               "Keep the fitted measurements and reserved assessment on distinct supports or originals", args["run"])
    if change["operation"] == "revise":
        target = rows[change["fields"]["site"]]
        insist(target["operation"] == "law" and "component" not in target
               and target["name"] in run["simulation"]["members"], "REVISION",
               "Use a local law that enters the issued calculation", args["change"])
    role = graph._role(observed[0])
    row["contract_only"] = ["change"]
    row["cycle"] = {"assessment": assessment["name"], "mode": run["fields"]["mode"],
                    "stage": "validate" if role == "score" else "confirm",
                    "conditions": selection["all"], "risk": selection, "authorized_reads": [],
                    "selected_before_outcomes": False, "preselection_required": True,
                    "proposal_budget": graph.question["budgets"]["proposals"],
                    "publication": "paired_counterfactuals", "feedback": "none"}
