"""Condition a registered joint distribution over calibration wrappers and coupled physical worlds."""
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.closed_intervals import endpoint
from ..numerics.rational import format_q, rational
from . import calibrated_history_sensitivity as sensitivity, calibrated_originals, coupled_calibration_sensitivity
from . import continuous_history as history, coupled_history, finite_world_measurements as model
from . import physical_history_posterior as physical


PROTOCOL = "scicert-coupled-calibration-mixture/1"
REQUEST = "scicert-coupled-calibration-mixture-posterior-request/1"
RESULT = "scicert-coupled-calibration-mixture-posterior-result/1"
FAMILY_REQUEST = "scicert-coupled-calibration-mixture-posterior-request/2"
FAMILY_RESULT = "scicert-coupled-calibration-mixture-posterior-result/2"
RANGE_REQUEST = "scicert-coupled-calibration-mixture-posterior-request/3"
RANGE_RESULT = "scicert-coupled-calibration-mixture-posterior-result/3"
CHRONOLOGY_REQUEST = "scicert-coupled-calibration-mixture-posterior-request/4"
CHRONOLOGY_RESULT = "scicert-coupled-calibration-mixture-posterior-result/4"
CHRONOLOGY_JOINT_REQUEST = "scicert-coupled-calibration-mixture-posterior-request/6"
CHRONOLOGY_JOINT_RESULT = "scicert-coupled-calibration-mixture-posterior-result/6"
PRIOR_FAMILY = "convex-hull-of-joint-priors/v1"
LAW = "joint-calibration-world-prior/conditionally-independent-triangular-readings/v1"
MASS_FIELDS = ("evidence", "event_mass", "complement_mass")


def build_child_request(wrapper, target, steps, event, withheld, worlds, budget):
    """Use the existing integration route to obtain unweighted world masses for one wrapper."""
    require(0 < len(worlds) <= 64, "CALIBRATION_MIXTURE_WORLD_ROSTER")
    weight = format_q(Fraction(1, len(worlds)))
    return canonical({"format": coupled_history.POSTERIOR_REQUEST, "model_digest": wrapper, "target_id": target,
                      "steps": steps, "law": physical.LAW, "event": event, "withheld_channels": withheld,
                      "history_priors": {"integration": dict.fromkeys(sorted(worlds), weight)}}, budget.limits)


def _register(q, originals, result, budget):
    protocol = originals.adopt(q["protocol_digest"], "protocol")
    model._fields(protocol, ("format", "target_id", "physical_model", "calibrations"))
    require(protocol["format"] == PROTOCOL and protocol["target_id"] == q["target_id"], "CALIBRATION_MIXTURE_PROTOCOL")
    labels = protocol["calibrations"]
    model._inventory(labels, 2)
    require(all(type(pin) is str for pin in labels.values()) and len(set(labels.values())) == len(labels),
            "CALIBRATION_MIXTURE_DISTINCT_WRAPPERS")
    physical_pin = protocol["physical_model"]
    originals.adopt(physical_pin, "physical-model")
    models, aliases = {}, set()
    for label, pin in sorted(labels.items()):
        wrapper = originals.adopt(pin, "wrapper")
        require(type(wrapper) is dict and wrapper.get("physical_model") == physical_pin, "CALIBRATION_MIXTURE_PHYSICAL_MODEL")
        alias = originals.aliases[pin]
        require(alias not in aliases, "CALIBRATION_MIXTURE_DISTINCT_WRAPPERS")
        aliases.add(alias)
        target, measurements, age, study = sensitivity._contract(wrapper, q["target_id"], originals, budget)
        models[label] = physical_pin, age, study
    # The shared physical digest fixes these contracts and the complete roster for every label.
    ref, _, observations, bounds, _, _ = study
    worlds = {world: spec["dynamics"] for world, spec in sorted(ref["worlds"].items())}
    result.update(physical_model=physical_pin, calibrations=dict(sorted(labels.items())), worlds=worlds,
                  common_target=target, common_measurements=measurements)
    physical._prior_planes(ref, bounds)
    physical.reading_likelihood(ref, observations, q["withheld_channels"], budget)
    return worlds, models


def _priors(spec, calibrations, worlds, budget):
    model._inventory(spec, 1)
    priors = {}
    for scenario, table in sorted(spec.items()):
        require(type(table) is dict and table.keys() == calibrations.keys(), "CALIBRATION_MIXTURE_PRIOR_ROSTER")
        rows, total = {}, Fraction(0)
        for label, row in sorted(table.items()):
            require(type(row) is dict and row.keys() == worlds.keys(), "CALIBRATION_MIXTURE_PRIOR_ROSTER")
            weights = {}
            for world, encoded in sorted(row.items()):
                value = rational(encoded, min(256, budget.limits.input_integer_bits))
                require(0 <= value <= 1, "CALIBRATION_MIXTURE_PRIOR_MASS")
                total = budget.fraction(total + value)
                weights[world] = value
            rows[label] = weights
        require(total == 1, "CALIBRATION_MIXTURE_PRIOR_MASS")
        priors[scenario] = rows
    return priors


def _integrate(q, originals, result, worlds, findings, budget):
    totals, published = {}, {}
    retained_bytes = 0
    failure = None
    for label, pin in result["calibrations"].items():
        request = build_child_request(pin, q["target_id"], q["steps"], q["event"], q["withheld_channels"], worlds, budget)
        child = coupled_history.evaluate_source({"model_digest": pin, "target_id": q["target_id"]}, originals.opened,
                                                request, posterior=True, budget=budget)
        encoded = canonical(child, budget.limits)
        meta = {"request_sha256": raw_digest(request), "finding_sha256": raw_digest(encoded),
                "result_kind": child["result_kind"], "status": child["status"]}
        result["child_findings"][label] = meta
        if "diagnostic" in child:
            meta["diagnostic"] = child["diagnostic"]
        retained_bytes += len(encoded)
        require(retained_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Combined calibration mixture child findings")
        if findings is not None:
            findings[label] = child
        if "diagnostic" in child:
            diagnostic = child["diagnostic"]
            error = VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
            if child["status"] == "RESOURCE_LIMIT":
                raise error
            require(error.code == "UNRESOLVED_OBLIGATION", "CALIBRATION_MIXTURE_CHILD")
            failure = failure or error
            continue
        readings = child["histories"]
        errors = child["propagated_error_bounds"]
        require(readings.keys() == errors.keys() == worlds.keys(), "CALIBRATION_MIXTURE_WORLD_ROSTER")
        expected = result.get("calibration_chains_by_calibration", {}).get(label, {})
        require(child["calibrations"] == originals.documents[pin]["calibrations"]
                and child.get("calibration_chains", {}) == expected, "CALIBRATION_MIXTURE_CHAIN_ROSTER")
        # This record is already included in the child byte budget and finding digest.
        result["propagated_error_bounds"][label] = errors
        totals[label], published[label] = {}, {}
        for world, dynamics in worlds.items():
            budget.tick()
            row = readings[world]
            require(row["dynamics"] == dynamics, "CALIBRATION_MIXTURE_WORLD_BINDING")
            published[label][world] = {k: row[k] for k in MASS_FIELDS}
            totals[label][world] = {k: tuple(map(endpoint, row[k])) for k in MASS_FIELDS}
    if failure is not None:
        raise failure
    result["masses"] = published
    return totals


def _report_chains(originals, result, budget):
    rosters = {label: set(originals.documents[pin]["calibrations"].values())
               for label, pin in result["calibrations"].items()}
    chains = calibrated_originals.calibration_chains(set().union(*rosters.values()), originals.documents.__getitem__, budget)
    if chains:
        groups, size = {}, len(canonical(chains, budget.limits))
        for label, roster in rosters.items():
            group = {pin: chains[pin] for pin in sorted(roster & chains.keys())}
            size += len(canonical(group, budget.limits)) + len(label) + 4
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined calibration mixture chain inventories")
            groups[label] = group
        result["calibration_chains"] = chains
        result["calibration_chains_by_calibration"] = groups


def _share(part, total, budget):
    # Removing a summand from the same endpoint recovers the sum of the other choices.
    other = (budget.fraction(total[0] - part[0]), budget.fraction(total[1] - part[1]))
    return history._probability(part, other)


def _weighted_masses(prior, totals, budget):
    masses = dict.fromkeys(MASS_FIELDS, history.ZERO)
    labels, pairs = {}, {}
    for label, weights in prior.items():
        labels[label], pairs[label] = history.ZERO, {}
        for world, weight in weights.items():
            budget.tick()
            scaled = {key: history._scale(band, weight) for key, band in totals[label][world].items()}
            for key in MASS_FIELDS:
                masses[key] = history._add(masses[key], scaled[key])
            pairs[label][world] = scaled["evidence"]
            labels[label] = history._add(labels[label], scaled["evidence"])
    return masses, labels, pairs


def _conditional(masses, labels, pairs, budget):
    evidence = masses["evidence"]
    target = history._probability(masses["event_mass"], masses["complement_mass"])
    return (target, {label: _share(v, evidence, budget) for label, v in labels.items()},
            {label: {w: _share(v, evidence, budget) for w, v in row.items()} for label, row in pairs.items()})


def _scenario(prior, totals, budget):
    masses, labels, pairs = _weighted_masses(prior, totals, budget)
    evidence = masses["evidence"]
    if evidence[0] == 0:
        status = "ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        return status, evidence, None, None, None
    return "BOUNDED", evidence, *_conditional(masses, labels, pairs, budget)


def _publish(q, result, priors, totals, budget):
    reports, label_hulls = {}, dict.fromkeys(totals)
    joint_hulls = {label: dict.fromkeys(rows) for label, rows in totals.items()}
    target_hull, singleton, size = None, True, 0
    for name, prior in priors.items():
        status, evidence, target, labels, joint = _scenario(prior, totals, budget)
        row = {"prior": q["joint_priors"][name], "evidence": history._wire(evidence), "status": status,
               "target_event_probability": history._wire(target), "calibration_probabilities": None, "joint_probabilities": None}
        if status == "BOUNDED":
            target_hull = history._hull(target_hull, target)
            singleton &= evidence[0] == evidence[1] and target[0] == target[1]
            row["calibration_probabilities"] = {label: history._wire(v) for label, v in labels.items()}
            row["joint_probabilities"] = {}
            for label, group in joint.items():
                band = labels[label]
                label_hulls[label] = history._hull(label_hulls[label], band)
                singleton &= band[0] == band[1]
                row["joint_probabilities"][label] = {w: history._wire(v) for w, v in group.items()}
                for world, v in group.items():
                    budget.tick()
                    joint_hulls[label][world] = history._hull(joint_hulls[label][world], v)
                    singleton &= v[0] == v[1]
        size += len(canonical(row, budget.limits))
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined calibration mixture posterior scenarios")
        reports[name] = row
    statuses = {row["status"] for row in reports.values()}
    if statuses == {"BOUNDED"}:
        kind = "exact-posterior-quantities" if singleton else "outer-enclosure"
        result.update(target_event_probability_over_priors=history._wire(target_hull),
                      calibration_probabilities_over_priors={k: history._wire(v) for k, v in label_hulls.items()},
                      joint_probabilities_over_priors={k: {w: history._wire(v) for w, v in group.items()}
                                                      for k, group in joint_hulls.items()})
    elif statuses == {"ZERO_EVIDENCE"}:
        kind = "zero-evidence"
    else:
        kind = "partially-defined-posterior" if "BOUNDED" in statuses else "unresolved"
    result.update(status="OPEN", result_kind=kind, posteriors=reports)


def evaluate_source(value, store, request, *, budget=None, findings=None, materials=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("calibration_mixture_posterior", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "CALIBRATION_MIXTURE_REQUEST")
    result = {"format": RESULT, "protocol_digest": value["protocol_digest"], "target_id": value["target_id"],
              "request_sha256": raw_digest(request), "law": LAW, "child_findings": {}, "propagated_error_bounds": {},
              "masses": None, "posteriors": None,
              "target_event_probability_over_priors": None, "calibration_probabilities_over_priors": None,
              "joint_probabilities_over_priors": None, "withheld_observations_used_in_likelihood": False,
              "calibration_choice_shared_across_readings": True, "within_calibration_world_law": physical.LAW,
              "discrepancy_probability_law_assumed": False, "empirical_prior_or_likelihood_validity_established": False,
              "causal_identification_established": False, "kernel_checked": False, "training_reward_eligible": False}
    originals = None
    token = history._budget.set(budget)
    try:
        q = decode(request, budget.limits)
        from . import calibration_chronology_conflict, calibration_chronology_refinement
        if type(q) is dict and q.get("format") == calibration_chronology_conflict.REQUEST:
            return calibration_chronology_conflict.evaluate(value, store, request, q, budget, materials=materials)
        if type(q) is dict and q.get("format") == calibration_chronology_refinement.REQUEST:
            return calibration_chronology_refinement.evaluate(value, store, request, q, budget, materials=materials)
        if type(q) is dict and q.get("format") in (CHRONOLOGY_REQUEST, CHRONOLOGY_JOINT_REQUEST):
            from . import calibration_chronology_posterior
            return calibration_chronology_posterior.evaluate(q, store, request, result, budget, findings)
        if type(q) is dict and q.get("format") == RANGE_REQUEST:
            from . import calibration_mixture_attainment
            return calibration_mixture_attainment.evaluate(value, store, request, q, result, budget, findings, materials)
        if type(q) is dict and q.get("format") == FAMILY_REQUEST:
            from . import calibration_mixture_family
            return calibration_mixture_family.evaluate(value, store, request, q, result, budget, findings, materials)
        model._fields(q, ("format", "protocol_digest", "target_id", "steps", "law", "joint_priors", "event", "withheld_channels"))
        require(q["format"] == REQUEST and all(q[k] == value[k] for k in ("protocol_digest", "target_id")),
                "CALIBRATION_MIXTURE_REQUEST")
        require(q["law"] == LAW, "UNSUPPORTED_CALIBRATION_MIXTURE_LAW")
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
        model._fields(q["event"], ("lower", "upper"))
        model._interval([q["event"]["lower"], q["event"]["upper"]])
        result.update(steps=q["steps"], event=q["event"], withheld_channels=q["withheld_channels"])
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="CALIBRATION_MIXTURE")
        worlds, models = _register(q, originals, result, budget)
        priors = _priors(q["joint_priors"], result["calibrations"], worlds, budget)
        coupled_calibration_sensitivity.admit(models, originals, budget)
        _report_chains(originals, result, budget)
        totals = _integrate(q, originals, result, worlds, findings, budget)
        _publish(q, result, priors, totals, budget)
        result["originals"] = sorted(originals.documents)
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        return {**result, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "originals": sorted(originals.documents) if originals is not None else [], "masses": None,
                "posteriors": None, "target_event_probability_over_priors": None,
                "calibration_probabilities_over_priors": None, "joint_probabilities_over_priors": None}
    finally:
        history._budget.reset(token)
