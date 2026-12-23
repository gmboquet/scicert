"""Prospective scientific populations, grouping and prior-exposure declarations."""

from itertools import combinations

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.errors import require

from .ast import export
from .compiler import digest
from .modules import _expression_path
from .scientific_support import _factor, budget, elements, fields, label, need


FORMAT = "scicert-scientific-split-design/1"
_ROLES = {
    "historical": {"training", "calibration", "development"},
    "development": {"training", "calibration", "development"},
    "selection": {"selection"},
    "confirmation": {"validation", "confirmation"},
    "transfer": {"validation", "confirmation"},
    "operational": {"validation", "confirmation"},
}
_PURPOSE = {
    "historical": "historical_demonstration",
    "development": "model_development",
    "selection": "model_selection",
    "confirmation": "independent_replication",
    "transfer": "independent_transfer",
    "operational": "operational_readiness",
}
_HELD = {"confirmation", "transfer", "operational"}
_MAX_BLOCKS = 512


def _pin(node):
    value = label(node)
    need(is_pin(value), "SPLIT_ORIGINAL", "name an exact original or registered grouping identity", node)
    return value


def _pins(node):
    entries = elements(node)
    pins = [_pin(item) for item in entries]
    need(len(pins) <= 128 and len(set(pins)) == len(pins), "SPLIT_ROSTER", "use a bounded, distinct roster", node)
    return sorted(pins)


def _population(node):
    names = {"id", "role", "owner", "eligibility", "measurement", "uncertainty", "power",
             "missingness", "stopping", "multiplicity", "independence"}
    row = fields(node, names)
    role = label(row["role"])
    need(role in _ROLES, "SPLIT_ROLE", "select an explicit scientific population role", row["role"])
    missingness = label(row["missingness"])
    need(missingness in {"keep_open", "penalize"}, "SPLIT_POLICY",
         "missing primary outcomes must remain in the eligible denominator", row["missingness"])
    power = fields(row["power"], {"minimum_clusters", "target", "basis"})
    minimum = budget(power["minimum_clusters"], positive=True)
    target = _factor(power["target"])
    need(0 < target <= 1, "SPLIT_POLICY", "predeclare the prospective power target", power["target"])
    risk = fields(row["stopping"], {"mode", "limit"}, {"risk_plan"})
    mode = label(risk["mode"])
    stop = budget(risk["limit"], positive=True)
    need(mode in {"fixed", "sequential"} and (mode == "sequential") == ("risk_plan" in risk)
         and stop >= minimum, "SPLIT_POLICY",
         "stopping must cover the planned power requirement and name any sequential risk plan", row["stopping"])
    return label(row["id"]), {
        "role": role, "purpose": _PURPOSE[role], "owner": label(row["owner"]),
        "eligibility": _pin(row["eligibility"]), "measurement": _pin(row["measurement"]),
        "uncertainty": _pin(row["uncertainty"]), "missingness": missingness,
        "stopping": {"mode": mode, "limit": stop, "risk_plan": _pin(risk["risk_plan"]) if "risk_plan" in risk else None},
        "multiplicity": _pin(row["multiplicity"]), "independence": _pin(row["independence"]),
        "power": {"minimum_clusters": minimum, "target": str(target), "basis": _pin(power["basis"])},
        "at": export(node.span),
    }


def _block(node, rows, properties, populations):
    names = {"id", "population", "datasets", "catchments", "storms", "instruments", "time_scope", "utc",
             "prior_exposures", "eligibility"}
    row = fields(node, names, {"exclusion"})
    population = label(row["population"])
    need(population in populations, "SPLIT_POPULATION", "select one declared population", row["population"])
    eligibility = label(row["eligibility"])
    need(eligibility in {"include", "exclude"} and ("exclusion" in row) == (eligibility == "exclude"),
         "SPLIT_POLICY", "predeclare the reason original for each exclusion", row["eligibility"])
    clock = elements(row["utc"])
    need(len(clock) == 2, "SPLIT_TIME", "declare a two-endpoint half-open UTC interval", row["utc"])
    start, end = (budget(endpoint) for endpoint in clock)
    need(start < end, "SPLIT_TIME", "a scientific group requires positive time support", row["utc"])
    datasets, lineage = [], set()
    role = populations[population]["role"]
    for name in elements(row["datasets"]):
        path = _expression_path(name)
        source = rows.get(path[0], {}) if path and len(path) == 1 else {}
        need(source.get("category") == "dataset" and "source_contract" in source
             and source["data_role"] in _ROLES[role], "SPLIT_ROLE",
             "bind a versioned dataset with the declared population role", name)
        partition = properties[path[0]]["partition"]
        need(partition.kind == "string" and partition["value"] == population, "SPLIT_POPULATION",
             "the dataset partition must name the same population as its block", name)
        need(source["identity"] not in datasets, "SPLIT_ROSTER", "bind each dataset once per block", name)
        material = Source.from_wire(source["source_contract"])
        if material.kind == "observation":
            need(material.event is not None and start <= material.event.earliest <= material.event.latest < end,
                 "SPLIT_TIME", "the entire declared observation event window must fit its block", name)
        datasets.append(source["identity"])
        lineage.update(material.lineage)
    need(bool(datasets) and len(datasets) <= 128, "SPLIT_ROSTER", "a block must bind its exact dataset originals", row["datasets"])
    return label(row["id"]), {
        "population": population, "datasets": sorted(datasets), "lineage": sorted(lineage),
        "catchments": _pins(row["catchments"]), "storms": _pins(row["storms"]),
        "instruments": _pins(row["instruments"]), "time_scope": _pin(row["time_scope"]), "utc": [start, end],
        "prior_exposures": _pins(row["prior_exposures"]), "eligibility": eligibility,
        "exclusion": _pin(row["exclusion"]) if "exclusion" in row else None, "at": export(node.span),
    }


def _components(blocks, connections, populations, node):
    # Domain labels carry their namespaces. Original lineage and previous
    # exposure remain byte identities regardless of the candidate's labels.
    keys = {}
    adjacency = {name: set() for name in blocks}
    for name, block in blocks.items():
        for domain in ("catchments", "storms", "instruments", "lineage"):
            for identity in block[domain]:
                key = (domain, identity)
                if key in keys:
                    adjacency[name].add(keys[key])
                    adjacency[keys[key]].add(name)
                else:
                    keys[key] = name
    edges = elements(connections)
    need(len(edges) <= 2048, "SPLIT_GROUP", "too many declared catchment connections", connections)
    catchment_graph = {identity: set() for domain, identity in keys if domain == "catchments"}
    for edge in edges:
        value = fields(edge, {"left", "right"})
        left, right = (_pin(value[key]) for key in ("left", "right"))
        need(left != right and right not in catchment_graph.get(left, ()), "SPLIT_GROUP",
             "each physical connection has two distinct endpoints and appears once", edge)
        catchment_graph.setdefault(left, set()).add(right)
        catchment_graph.setdefault(right, set()).add(left)
    connected_catchments = {name: set() for name in blocks}
    unseen = set(catchment_graph)
    while unseen:
        pending, labels = [min(unseen)], set()
        while pending:
            identity = pending.pop()
            if identity not in labels:
                labels.add(identity)
                pending.extend(catchment_graph[identity] - labels)
        unseen.difference_update(labels)
        participants = {keys["catchments", identity] for identity in labels if ("catchments", identity) in keys}
        need(bool(participants), "SPLIT_GROUP", "each surveyed catchment component must bind a group", connections)
        first = min(participants)
        for name in participants:
            adjacency[first].add(name)
            adjacency[name].add(first)
            connected_catchments[name].update(labels)

    for (name, left), (other, right) in combinations(blocks.items(), 2):
        if left["time_scope"] == right["time_scope"] and max(left["utc"][0], right["utc"][0]) < min(left["utc"][1], right["utc"][1]):
            adjacency[name].add(other)
            adjacency[other].add(name)

    exposure = {key for block in blocks.values() for key in block["prior_exposures"]}
    available, output, membership = set(blocks), {}, {}
    while available:
        pending, group = [min(available)], set()
        while pending:
            item = pending.pop()
            if item not in group:
                group.add(item)
                pending.extend(adjacency[item] - group)
        available.difference_update(group)
        included = {blocks[name]["population"] for name in group if blocks[name]["eligibility"] == "include"}
        related_populations = {blocks[name]["population"] for name in group}
        identities = {identity for name in group for key in ("storms", "instruments", "lineage")
                      for identity in blocks[name][key]}
        identities.update(*(connected_catchments[name] for name in group))
        protected = {owner for owner in related_populations if populations[owner]["role"] in _HELD}
        inspected = bool(identities & exposure or any(blocks[name]["prior_exposures"] for name in group)
                         or related_populations - protected)
        need(len(included) <= 1, "SPLIT_GROUP",
             f"connected component spans multiple eligible populations: {', '.join(sorted(group))}", node)
        need(not (included & protected and inspected), "SPLIT_EXPOSURE",
             f"previously exposed or mixed component cannot become protected: {', '.join(sorted(group))}", node)
        identity = digest({"blocks": sorted(group), "lineage": sorted(identities), "populations": sorted(related_populations)})
        output[identity] = {"blocks": sorted(group), "lineage": sorted(identities), "eligible": sorted(included),
                            "exposure": "DECLARED_PROTECTED" if not inspected else "DECLARED_EXPOSED"}
        for name in group:
            membership[name] = identity
    return output, membership


def lower_splits(node, rows, properties):
    spec = fields(node, {"catalogue", "exposure_history", "populations", "blocks", "catchment_links"})
    populations = {}
    for item in elements(spec["populations"]):
        name, population = _population(item)
        need(name not in populations, "SPLIT_POPULATION", "population identifiers must be distinct", item)
        populations[name] = population
    blocks = {}
    entries = elements(spec["blocks"])
    need(1 <= len(entries) <= _MAX_BLOCKS and 1 <= len(populations) <= 32, "SPLIT_ROSTER",
         "declare bounded, nonempty scientific population rosters", node)
    dataset_blocks = {}
    for item in entries:
        name, block = _block(item, rows, properties, populations)
        need(name not in blocks and dataset_blocks.keys().isdisjoint(block["datasets"]), "SPLIT_ROSTER",
             "one original graph dataset can belong to only one block", item)
        blocks[name] = block
        for dataset in block["datasets"]:
            dataset_blocks[dataset] = name
    need(all(row.get("identity") in dataset_blocks for row in rows.values()
             if row["category"] == "dataset" and row["data_role"] in {"development", "selection", "validation", "confirmation"}),
         "SPLIT_ROSTER", "each development, selection and held dataset needs explicit population enrollment", node)
    components, membership = _components(blocks, spec["catchment_links"], populations, node)
    for name, population in populations.items():
        groups = [key for key, component in components.items() if name in component["eligible"]]
        have = len(groups)
        least = population["power"]["minimum_clusters"]
        stop = population["stopping"]
        population.update(
            independent_groups=groups,
            eligible_datasets=sorted(dataset for dataset, block in dataset_blocks.items()
                                     if blocks[block]["population"] == name and blocks[block]["eligibility"] == "include"),
            support="DECLARED_GROUP_COUNT_MET" if least <= have <= stop["limit"]
            and (stop["mode"] != "fixed" or have == stop["limit"]) else "OPEN_GROUP_COUNT_OR_STOPPING",
        )
    public = {"format": FORMAT, "status": "OPEN_ADOPTION", "catalogue": _pin(spec["catalogue"]),
              "exposure_history": _pin(spec["exposure_history"]), "populations": populations, "blocks": blocks,
              "components": components, "membership": membership, "dataset_blocks": dataset_blocks}
    pure = {**public, "populations": {key: {k: v for k, v in row.items() if k != "at"}
                                     for key, row in populations.items()},
            "blocks": {key: {k: v for k, v in row.items() if k != "at"} for key, row in blocks.items()}}
    return {**public, "identity": digest(pure)}


def split_access(graph, phase, selected):
    """Return the fixed split subject and custody lineage of all enrolled operands."""
    rows = {row["identity"]: row for row in graph["nodes"]}
    plan = rows[graph["study"]].get("splits")
    if plan is None:
        return None, {}
    lineage = {}
    enrollment = {}
    held_populations = set()
    basis = {plan["identity"], plan["catalogue"], plan["exposure_history"]}
    for dataset in selected:
        name = plan["dataset_blocks"].get(dataset)
        if name is None:
            require(phase == "predict", "SCI_RSI_SPLIT_SCOPE")
            continue
        block = plan["blocks"][name]
        population = plan["populations"][block["population"]]
        component = plan["membership"][name]
        require(block["eligibility"] == "include", "SCI_RSI_SPLIT_EXCLUDED")
        if phase == "score":
            require(population["role"] in _HELD and population["support"] == "DECLARED_GROUP_COUNT_MET",
                    "SCI_RSI_SPLIT_SCOPE")
            held_populations.add(block["population"])
        elif phase == "development":
            require(population["role"] in {"historical", "development"}, "SCI_RSI_SPLIT_SCOPE")
        basis.update(population[field] for field in ("eligibility", "measurement", "uncertainty", "multiplicity", "independence"))
        basis.add(population["power"]["basis"])
        if population["stopping"]["risk_plan"] is not None:
            basis.add(population["stopping"]["risk_plan"])
        lineage[dataset] = frozenset({component, *plan["components"][component]["lineage"]})
        enrollment[dataset] = {"block": name, "population": block["population"], "component": component}
    require(phase != "score" or len(held_populations) == 1, "SCI_RSI_SPLIT_SCOPE")
    subject = {"design": plan["identity"], "catalogue": plan["catalogue"], "exposure_history": plan["exposure_history"],
               "enrollment": enrollment, "policy_originals": sorted(basis)}
    return subject, lineage
