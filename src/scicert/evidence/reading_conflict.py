"""Classify a registered subset of readings on the same physical history."""
from dataclasses import dataclass

from ..core.errors import require
from ..numerics import calibrated_history_projection as projection
from . import coupled_history_attainment as attainment, finite_world_measurements as model, forward_worlds

QUERY = "COUPLED_HISTORY_READING_CONFLICT"


def read_query(request):
    """Read the optional subset question on a field-neutral coupled-set request."""
    require(type(request) is dict, QUERY)
    if "reading_conflict" not in request:
        return None
    from .coupled_history import SET_BOUNDS_REQUEST

    query = request["reading_conflict"]
    require(request.get("format") == SET_BOUNDS_REQUEST and type(query) is dict
            and query.keys() == {"world", "readings"} and model._name(query["world"]), QUERY)
    names = query["readings"]
    require(type(names) is list and 1 <= len(names) <= 64 and all(map(model._name, names))
            and len(set(names)) == len(names), QUERY)
    return {"world": query["world"], "readings": sorted(names)}


@dataclass
class PriorCase:
    rows: dict
    feasibility: dict | None
    probes: dict | None
    safe: dict
    witness_fields: dict


def prior_case(rows, feasibility, probes, responses, names, budget, *, witness_fields=None):
    """Each case has one shared nuisance prior. A missing probe table denotes a certified empty prior."""
    budget.tick()
    safe = {} if probes is None else {
        name: (responses[name], attainment.safe_bands(probes[name]["preimage"], responses[name], budget))
        for name in names
    }
    return PriorCase(rows, feasibility, probes, safe, witness_fields or {})


def _outcome(names, cases, axes, responses, budget, remaining_nodes, tree_limit_message):
    for case in cases:
        budget.tick()
        if case.probes is None:
            continue
        witness = projection.subset_witness(tuple(case.rows.values()), len(axes), case.safe, names, budget)
        if witness is not None:
            bands, point = witness
            item = {**case.witness_fields, "bands": bands, "point": forward_worlds._point(axes, point, budget)}
            return {"status": "attained", "witness": item}, None, remaining_nodes

    # Only a proof that every outer branch in every case is empty excludes the subset.
    original_budget = remaining_nodes
    trees = [] if remaining_nodes is not None else None
    selected_responses = {name: responses[name] for name in names}
    for case in cases:
        budget.tick()
        if case.probes is None:
            if trees is not None:
                trees.append((case.rows, case.feasibility, None))
            continue
        channels = {name: case.probes[name] for name in names}
        nominal = {name: probe["nominal_bands"] for name, probe in channels.items()}
        exclusions = []
        for selected, labels, certificate in projection.project_branches(
                case.rows, len(axes), None, selected_responses, nominal, budget):
            if "point" in certificate:
                return {"status": "unresolved"}, None, original_budget
            if trees is not None:
                multipliers = certificate["multipliers"]
                remaining_nodes -= len(selected) + len(labels) + len(multipliers) + 1
                require(remaining_nodes >= 0, "RESOURCE_LIMIT", tree_limit_message)
                exclusions.append({"bands": selected, "row_labels": labels, "multipliers": multipliers})
        if trees is not None:
            trees.append((case.rows, case.feasibility, {"channels": channels, "branches": [], "exclusions": exclusions}))
    return {"status": "excluded"}, trees, remaining_nodes


def evaluate(query, axes, responses, cases, budget, *, retain_certificates,
             tree_limit_message="Coupled reading exclusion certificates"):
    names = query["readings"]
    remaining_nodes = budget.limits.nodes if retain_certificates else None
    cited, cited_trees, remaining_nodes = _outcome(names, cases, axes, responses, budget, remaining_nodes,
                                                  tree_limit_message)
    deletions, deletion_trees = {}, {}
    if cited["status"] == "excluded":
        for name in names:
            remaining = [other for other in names if other != name]
            review, trees, remaining_nodes = _outcome(remaining, cases, axes, responses, budget, remaining_nodes,
                                                     tree_limit_message)
            deletions[name], deletion_trees[name] = review, trees

    deletion_states = {review["status"] for review in deletions.values()}
    status = "unresolved"
    if cited["status"] == "attained":
        status = "compatible"
    elif "excluded" in deletion_states:
        status = "nonminimal-conflict"
    elif deletion_states == {"attained"}:
        status = "minimal-conflict"
    return ({**query, "status": status, "cited": cited, "deletions": deletions},
            {"cited": cited_trees, "deletions": deletion_trees})


class SelectedProjections(attainment.AttainmentProjections):
    """Evaluate one adopted subset while its world's original projection is in memory."""

    def __init__(self, axes, zero_defect, budget, raw_projections, query, ref):
        super().__init__(axes, zero_defect, budget, raw_projections)
        require(query["world"] in ref["worlds"] and set(query["readings"]) <= ref["channels"].keys(), QUERY)
        self.query = query
        self.pin = ref["worlds"][query["world"]]["dynamics"]

    def __setitem__(self, pin, material):
        if pin == self.pin:
            self._review(material)
        super().__setitem__(pin, material)

    def _review(self, material):
        prior, _, channels, raw, _, _ = material
        responses = {name: channels[name][0] for name in self.query["readings"]}
        case = prior_case(prior, None, raw["channels"], responses, self.query["readings"], self.budget)
        self.review, certs = evaluate(self.query, self.axes, responses, (case,), self.budget,
                                      retain_certificates=self.raw_projections is not None)
        if self.raw_projections is not None:
            # A generic physical world has one feasible prior. Its certificate
            # is the subset projection on that prior; no case index is needed.
            def single(trees):
                return trees[0][2] if trees is not None else None

            raw["reading_conflict"] = {"cited": single(certs["cited"]),
                                       "deletions": {k: single(v) for k, v in certs["deletions"].items()}}

    def publish(self, finding):
        super().publish(finding)
        finding["reading_conflict"] = self.review
