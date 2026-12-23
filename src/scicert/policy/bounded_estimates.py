"""Grade physical estimates using joint inner and outer bounds on the same quantity."""
from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..numerics.closed_intervals import components


def _exact(record, binding):
    require(type(record) is dict and set(record) == {"attainable_lower_bound", "attainable_upper_bound", "exact"}
            and type(record["attainable_lower_bound"]) is list and type(record["attainable_upper_bound"]) is list
            and type(record["exact"]) is bool and
            record["exact"] == (record["attainable_lower_bound"] == record["attainable_upper_bound"]), binding)
    return record["exact"]


def assessable(selected, task, finding, result_format, quantity, binding):
    prior_key, fit_key = "prior_" + quantity, "conditioned_" + quantity
    require(type(finding) is dict and finding.get("format") == result_format and
            finding.get("request_sha256") == raw_digest(canonical(selected)) and
            all(finding.get(k) == selected[k] for k in ("model_digest", "target_id")), binding)
    kind = finding.get("result_kind")
    if kind == "unresolved":
        require(finding.get("fit_status") == "unresolved" and type(finding.get("diagnostic")) is dict
                and finding.get("status") in ("OPEN", "RESOURCE_LIMIT"), binding)
        return False
    worlds = finding.get("worlds")
    require(finding.get("status") == "OPEN" and "diagnostic" not in finding and
            all(finding.get(k) == selected[k] for k in selected if k != "format") and
            finding.get("target_coordinate") == task["target_coordinate"] and
            type(worlds) is dict and sorted(worlds) == task["prior_worlds"], binding)
    inhabited = False
    possible = False
    for world in worlds.values():
        require(type(world) is dict, binding)
        _exact(world.get(prior_key), binding)
        _exact(world.get(fit_key), binding)
        fitted = world[fit_key]
        status = world.get("fit_status")
        require(status in ("inhabited", "unresolved", "excluded") and
                (status == "excluded") == (not fitted["attainable_upper_bound"]) and
                (not fitted["attainable_lower_bound"] or status == "inhabited"), binding)
        inhabited |= status == "inhabited"
        possible |= status != "excluded"
    prior_exact = _exact(finding.get(prior_key), binding)
    fit_exact = _exact(finding.get(fit_key), binding)
    require(possible == bool(finding[fit_key]["attainable_upper_bound"]) and
            finding.get("fit_status") == ("inhabited" if inhabited else "unresolved" if possible else "excluded") and
            kind == ("empty-world-class" if not possible else "exact-attainable-set" if fit_exact else "outer-enclosure"),
            binding)
    return inhabited and prior_exact and bool(finding[prior_key]["attainable_upper_bound"]) and fit_exact


def populate(finding, fact, worlds, exact, quantity, binding):
    prior_key, fit_key = "prior_" + quantity, "conditioned_" + quantity
    if finding["result_kind"] == "unresolved":
        fact.update(status="unresolved-model-conditional/v1", result_kind="unresolved", retained_worlds=None,
                    possibly_retained_worlds=None, diagnostic=finding["diagnostic"])
        return
    prior = finding[prior_key]["attainable_upper_bound"]
    fitted = finding[fit_key]["attainable_upper_bound"]
    if not fitted:
        kind = status = "empty-world-class"
    elif exact:
        kind = "exact-attainable-set"
        point = len(fitted) == 1 and fitted[0][0] == fitted[0][1]
        status = "point-model-conditional/v1" if point else "set-model-conditional/v1"
    else:
        kind, status = "outer-enclosure", "outer-enclosure-model-conditional/v1"
    fact.update(status=status, result_kind=kind, retained_worlds=[], possibly_retained_worlds=[])
    fact.update({"prior_target_intervals" if exact else "prior_target_enclosure_intervals": prior,
                 "identified_target_intervals" if exact else "target_enclosure_intervals": fitted,
                 "prior_intervals" if exact else "prior_enclosed_intervals": components(prior),
                 "identified_intervals" if exact else "enclosed_intervals": components(fitted)})
    for name, source in sorted(finding["worlds"].items()):
        require(worlds[name]["dynamics"] == source["dynamics"], binding)
        fit = source["fit_status"]
        if fit != "excluded":
            fact["possibly_retained_worlds"].append(name)
        if fit == "inhabited":
            fact["retained_worlds"].append(name)
        # Global exactness can arise from overlap among worlds. Named witnesses need their own attainment.
        if exact and fit == "inhabited" and source[fit_key]["exact"]:
            worlds[name]["intervals"] = components(source[fit_key]["attainable_lower_bound"])
