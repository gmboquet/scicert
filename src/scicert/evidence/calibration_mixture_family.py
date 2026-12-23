"""Positive-evidence posterior bounds for convex combinations of registered joint priors."""
from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.closed_intervals import endpoint
from . import calibration_mixture_posterior as mixture, continuous_history as history, finite_world_measurements as model


_PROBABILITIES = ("target_event_probability", "calibration_probabilities", "world_probabilities", "joint_probabilities")


def base_request(q, budget):
    model._fields(q, ("format", "protocol_digest", "target_id", "steps", "law", "joint_priors", "event",
                      "withheld_channels", "prior_family"))
    require(q["format"] == mixture.FAMILY_REQUEST and q["prior_family"] == mixture.PRIOR_FAMILY,
            "CALIBRATION_MIXTURE_PRIOR_FAMILY")
    return canonical({**{k: v for k, v in q.items() if k != "prior_family"}, "format": mixture.REQUEST}, budget.limits)


def _wire(bands):
    if type(bands) is dict:
        return {key: _wire(value) for key, value in bands.items()}
    return history._wire(bands)


def _include(hull, wire, budget):
    if type(wire) is dict:
        hull = {} if hull is None else hull
        for key, value in wire.items():
            hull[key] = _include(hull.get(key), value, budget)
        return hull
    budget.tick()
    return history._hull(hull, tuple(map(endpoint, wire)))


def _generator(row, prior, totals, worlds, budget):
    report = {"status": row["status"], "evidence": row["evidence"]}
    if row["status"] == "ZERO_EVIDENCE":
        return {**report, **dict.fromkeys(_PROBABILITIES)}

    evidence = tuple(map(endpoint, row["evidence"]))
    world_mass = dict.fromkeys(worlds, history.ZERO)
    if row["status"] == "BOUNDED":
        # The original finding has already computed these three posterior quantities.
        for key in ("target_event_probability", "calibration_probabilities", "joint_probabilities"):
            report[key] = row[key]
        for label, weights in prior.items():
            for world, weight in weights.items():
                budget.tick()
                cell = history._scale(totals[label][world]["evidence"], weight)
                world_mass[world] = history._add(world_mass[world], cell)
    else:
        require(row["status"] == "POSITIVE_NORMALIZER_UNRESOLVED", "CALIBRATION_MIXTURE_FAMILY_GENERATOR")
        masses, labels, cells = mixture._weighted_masses(prior, totals, budget)
        require(masses["evidence"] == evidence, "CALIBRATION_MIXTURE_FAMILY_EVIDENCE")
        target, calibration, joint = mixture._conditional(masses, labels, cells, budget)
        report.update(target_event_probability=history._wire(target), calibration_probabilities=_wire(calibration),
                      joint_probabilities=_wire(joint))
        for group in cells.values():
            for world, cell in group.items():
                budget.tick()
                world_mass[world] = history._add(world_mass[world], cell)
    report["world_probabilities"] = {world: history._wire(mixture._share(part, evidence, budget))
                                     for world, part in world_mass.items()}
    return report


def _summarize(q, base, budget, retained_bytes):
    priors = mixture._priors(q["joint_priors"], base["calibrations"], base["worlds"], budget)
    totals = {}
    for label, group in base["masses"].items():
        totals[label] = {}
        for world, masses in group.items():
            budget.tick()
            totals[label][world] = {k: tuple(map(endpoint, band)) for k, band in masses.items()}
    generators, statuses, evidence, hull = {}, set(), None, None
    for name, prior in priors.items():
        row = _generator(base["posteriors"][name], prior, totals, base["worlds"], budget)
        retained_bytes += len(canonical(row, budget.limits)) + len(name) + 4
        require(retained_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Combined joint-prior family report")
        generators[name] = row
        status = row["status"]
        statuses.add(status)
        evidence = _include(evidence, row["evidence"], budget)
        if status != "ZERO_EVIDENCE":
            # For fixed physical masses, a convex prior's posterior is an evidence-weighted
            # average of the positive generators' posteriors. A zero-evidence vertex contributes zero.
            hull = _include(hull, {k: row[k] for k in _PROBABILITIES}, budget)

    positive = "BOUNDED" in statuses
    if statuses == {"BOUNDED"}:
        status = "all-positive"
    elif statuses == {"ZERO_EVIDENCE"}:
        status = "zero-evidence"
    elif positive and "ZERO_EVIDENCE" in statuses:
        status = "partly-defined"
    else:
        status = "positivity-unresolved"
    conditional = _wire(hull) if hull is not None else None
    kind = "outer-enclosure" if positive else "zero-evidence" if status == "zero-evidence" else "unresolved"
    return {"family_status": status, "family_result_kind": kind, "family_evidence": history._wire(evidence), "family_generators": generators,
            "conditional_family_bounds": conditional,
            **{"family_" + k: conditional[k] if positive else None for k in _PROBABILITIES}}


def evaluate(value, store, request, q, header, budget, findings, materials):
    layer = {"format": mixture.FAMILY_RESULT, "prior_family": mixture.PRIOR_FAMILY, "request_sha256": raw_digest(request),
             "base_request_sha256": None, "base_finding_sha256": None, "family_status": "positivity-unresolved",
             "family_result_kind": "unresolved", "family_generators": None, "family_evidence": None, "conditional_family_bounds": None,
             **{"family_" + k: None for k in _PROBABILITIES}}
    base = header
    try:
        raw = base_request(q, budget)
        layer["base_request_sha256"] = raw_digest(raw)
        if materials is not None:
            materials["base_request"] = raw
        base = mixture.evaluate_source(value, store, raw, budget=budget, findings=findings)
        if materials is not None:
            materials["base_finding"] = base
        encoded = canonical(base, budget.limits)
        layer["base_finding_sha256"] = raw_digest(encoded)
        size = len(encoded)
        del encoded
        extra = {} if "diagnostic" in base else _summarize(q, base, budget, size)
        result = {**base, **layer, **extra}
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**base, **layer, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "originals": base.get("originals", []),
                "masses": None, "posteriors": None, "target_event_probability_over_priors": None,
                "calibration_probabilities_over_priors": None, "joint_probabilities_over_priors": None}
