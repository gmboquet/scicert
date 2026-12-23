"""Joint posterior under one draw of calibration, physical world and chronology window."""
from fractions import Fraction

from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.closed_intervals import endpoint
from ..numerics.rational import rational
from . import calibrated_originals, calibration_chronology_attainment as attainment
from . import calibration_mixture_posterior as mixture
from . import continuous_history as history, coupled_calibration_sensitivity, coupled_history
from . import coupled_component_posterior as chronology_orders, finite_world_measurements as model


LAW = "joint-calibration-world-chronology-prior/conditionally-independent-triangular-readings/v1"
FORECAST_MASSES = ("future_event", "future_complement")
JOINT_FORECAST_MASSES = ("joint_future_event", "joint_future_complement")
JOINT_QUERY = "joint_future_readings"
JOINT_PROBABILITY = "joint_future_reading_probability"
PROBABILITIES = ("target_event_probability", "calibration_probabilities", "world_probabilities",
                 "chronology_mode_probabilities", "joint_probabilities", "joint_chronology_probabilities")
ORDER_QUERY = "report_temporal_order"
ORDER_PROBABILITIES = "temporal_order_probabilities"
ORDER_OUTPUTS = chronology_orders.ORDER_FIELDS
ORDER_MASSES = chronology_orders.ORDER_MASS_FIELDS


def probability_fields(report):
    predictive = ((JOINT_PROBABILITY,) if JOINT_QUERY in report else
                  ("future_reading_probability",) if "future_reading" in report else ())
    ordered = (ORDER_PROBABILITIES,) if ORDER_QUERY in report else ()
    return (*PROBABILITIES, *predictive, *ordered)


def _read_priors(spec, calibrations, worlds, modes, budget):
    model._inventory(spec, 1)
    priors, active = {}, set()
    for name, table in sorted(spec.items()):
        require(type(table) is dict and table.keys() == calibrations.keys(), "JOINT_CHRONOLOGY_PRIOR_ROSTER")
        total = Fraction(0)
        cells = {}
        for calibration, per_world in sorted(table.items()):
            require(type(per_world) is dict and per_world.keys() == worlds.keys(), "JOINT_CHRONOLOGY_PRIOR_ROSTER")
            for world, row in sorted(per_world.items()):
                require(type(row) is dict and row.keys() == modes.keys(), "JOINT_CHRONOLOGY_PRIOR_ROSTER")
                for mode, encoded in sorted(row.items()):
                    weight = rational(encoded, min(256, budget.limits.input_integer_bits))
                    require(0 <= weight <= 1, "JOINT_CHRONOLOGY_PRIOR_MASS")
                    total = budget.fraction(total + weight)
                    cells[calibration, world, mode] = weight
                    if weight:
                        active.add(mode)
        require(total == 1, "JOINT_CHRONOLOGY_PRIOR_MASS")
        priors[name] = cells
    return priors, active


def build_child_request(wrapper, q, worlds, active_modes, budget):
    """Request component integrals from the existing original-history calculation."""
    chronology = q["chronology"]
    weight = f"1/{len(active_modes)}"
    mode_weights = {mode: weight if mode in active_modes else "0/1" for mode in sorted(chronology["windows"])}
    world_weights = dict.fromkeys(sorted(worlds), mode_weights)
    forecast = "future_reading" in q
    joint = JOINT_QUERY in q
    if joint:
        request_format = coupled_history.CHRONOLOGY_JOINT_REQUEST
    elif ORDER_QUERY in q:
        request_format = coupled_history.MODE_FORECAST_REQUEST if forecast else coupled_history.MODE_ROSTER_REQUEST
    else:
        request_format = coupled_history.CHRONOLOGY_FORECAST_REQUEST if forecast else coupled_history.CHRONOLOGY_REQUEST
    return canonical({
        "format": request_format,
        "model_digest": wrapper, "target_id": q["target_id"], "steps": q["steps"], "event": q["event"],
        "law": coupled_history.CHRONOLOGY_LAW, "withheld_channels": q["withheld_channels"],
        "history_priors": {"integration": dict.fromkeys(sorted(worlds), f"1/{len(worlds)}")},
        "chronology_prior": {**chronology, "world_weights": world_weights},
        **({"future_reading": q["future_reading"]} if forecast else {}),
        **({JOINT_QUERY: q[JOINT_QUERY]} if joint else {}),
        **({ORDER_QUERY: True} if joint and ORDER_QUERY in q else {}),
    }, budget.limits)


def _component(row, mode, forecast, budget, *, ordered=False, joint=False):
    fit = row["component_masses"][mode]
    prior_mass = endpoint(fit["prior_mass"])
    if prior_mass == 0:
        return None, prior_mass
    scale = budget.fraction(1 / prior_mass)
    masses = {field: history._scale(tuple(map(endpoint, fit[key])), scale)
              for field, key in zip(mixture.MASS_FIELDS, ("evidence", "event", "complement"), strict=True)}
    if forecast or joint:
        field = "component_joint_future_reading_masses" if joint else "component_future_reading_masses"
        fresh = row[field][mode]
        require(tuple(map(endpoint, fresh["evidence"])) == masses["evidence"], "JOINT_CHRONOLOGY_FORECAST_EVIDENCE")
        masses.update((field, tuple(map(endpoint, fresh[key])))
                      for field, key in zip(JOINT_FORECAST_MASSES if joint else FORECAST_MASSES,
                                            ("event", "complement"), strict=True))
    if ordered:
        orders = row["component_order_masses"][mode]
        masses.update((field, history._scale(tuple(map(endpoint, orders[field])), scale)) for field in ORDER_MASSES)
    return masses, prior_mass


def _publish_joint_readings(result, child, label):
    published = child[JOINT_QUERY]
    common, curves = [], {}
    for row in published["readings"]:
        channel = row["channel"]
        pin = row["calibration_digest"]
        require(pin == child["calibrations"][channel], "JOINT_CHRONOLOGY_FORECAST_BINDING")
        curves[channel] = pin
        common.append({key: value for key, value in row.items() if key != "calibration_digest"})
    shared = {**published, "readings": common}
    require(result.setdefault(JOINT_QUERY, shared) == shared, "JOINT_CHRONOLOGY_FORECAST_BINDING")
    result.setdefault("joint_future_reading_calibrations", {})[label] = curves


def _integrate(q, originals, result, worlds, modes, active, findings, budget):
    rows, totals, child_bytes, row_bytes = {}, {}, 0, 0
    forecast = "future_reading" in q
    joint = JOINT_QUERY in q
    ordered = ORDER_QUERY in q
    for label, wrapper in result["calibrations"].items():
        child_request = build_child_request(wrapper, q, worlds, active, budget)
        child = coupled_history.evaluate_source({"model_digest": wrapper, "target_id": q["target_id"]},
                                                originals.opened, child_request, posterior=True, budget=budget)
        encoded = canonical(child, budget.limits)
        child_bytes += len(encoded)
        require(child_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Joint chronology child findings")
        result["child_findings"][label] = {"request_sha256": raw_digest(child_request),
                                          "finding_sha256": raw_digest(encoded),
                                          "result_kind": child["result_kind"], "status": child["status"]}
        if "diagnostic" in child:
            diagnostic = child["diagnostic"]
            result["child_findings"][label]["diagnostic"] = diagnostic
            raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
        require(child["histories"].keys() == child["propagated_error_bounds"].keys() == worlds.keys(),
                "CALIBRATION_MIXTURE_WORLD_ROSTER")
        require(child["calibrations"] == originals.documents[wrapper]["calibrations"]
                and child.get("calibration_chains", {}) == result.get("calibration_chains_by_calibration", {}).get(label, {}),
                "CALIBRATION_MIXTURE_CHAIN_ROSTER")
        result["propagated_error_bounds"][label] = child["propagated_error_bounds"]
        if findings is not None:
            findings[label] = child
        if forecast:
            published = child["future_reading"]
            curve = published["calibration_digest"]
            require(curve == child["calibrations"][published["channel"]], "JOINT_CHRONOLOGY_FORECAST_BINDING")
            common = {key: value for key, value in published.items() if key != "calibration_digest"}
            require(result.setdefault("future_reading", common) == common, "JOINT_CHRONOLOGY_FORECAST_BINDING")
            result.setdefault("future_reading_calibrations", {})[label] = curve
        if joint:
            require(child["format"] == coupled_history.CHRONOLOGY_JOINT_RESULT, "JOINT_CHRONOLOGY_FORECAST_BINDING")
            _publish_joint_readings(result, child, label)
        rows[label] = {}
        for world, pin in worlds.items():
            row = child["histories"][world]
            require(row["dynamics"] == pin and row["component_masses"].keys() == modes.keys(),
                    "JOINT_CHRONOLOGY_COMPONENT_ROSTER")
            world_rows = {}
            for mode in modes:
                budget.tick()
                masses, prior_mass = _component(row, mode, forecast, budget, ordered=ordered, joint=joint)
                require(masses is not None or mode not in active, "COUPLED_CHRONOLOGY_NULL_COMPONENT")
                totals[label, world, mode] = masses
                world_rows[mode] = {"prior_volume_fraction": history._text_q(prior_mass),
                                    "conditional_masses": None if masses is None else
                                    {key: history._wire(band) for key, band in masses.items()}}
            row_bytes += len(canonical(world_rows, budget.limits))
            require(row_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Joint chronology component masses")
            rows[label][world] = world_rows
    result["component_masses"] = rows
    return totals


def _scenario(prior, totals, calibrations, worlds, modes, budget, *, forecast, joint, ordered, allow_possible):
    forecast_masses = JOINT_FORECAST_MASSES if joint else FORECAST_MASSES if forecast else ()
    fields = (*mixture.MASS_FIELDS, *forecast_masses, *(ORDER_MASSES if ordered else ()))
    masses = dict.fromkeys(fields, history.ZERO)
    calibration_mass = dict.fromkeys(calibrations, history.ZERO)
    world_mass = dict.fromkeys(worlds, history.ZERO)
    mode_mass = dict.fromkeys(modes, history.ZERO)
    pairs = {c: dict.fromkeys(worlds, history.ZERO) for c in calibrations}
    triples = {c: {w: dict.fromkeys(modes, history.ZERO) for w in worlds} for c in calibrations}
    for (calibration, world, mode), weight in prior.items():
        budget.tick()
        if not weight:
            continue
        component = totals[calibration, world, mode]
        scaled = {key: history._scale(component[key], weight) for key in fields}
        for key, band in scaled.items():
            masses[key] = history._add(masses[key], band)
        evidence = scaled["evidence"]
        calibration_mass[calibration] = history._add(calibration_mass[calibration], evidence)
        world_mass[world] = history._add(world_mass[world], evidence)
        mode_mass[mode] = history._add(mode_mass[mode], evidence)
        pairs[calibration][world] = history._add(pairs[calibration][world], evidence)
        triples[calibration][world][mode] = evidence
    evidence = masses["evidence"]
    if evidence[1] == 0:
        return "ZERO_EVIDENCE", evidence, {}
    status = "BOUNDED" if evidence[0] > 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
    if status != "BOUNDED" and not allow_possible:
        return status, evidence, {}
    share = lambda part: mixture._share(part, evidence, budget)
    probabilities = {
        "target_event_probability": history._probability(masses["event_mass"], masses["complement_mass"]),
        "calibration_probabilities": {key: share(part) for key, part in calibration_mass.items()},
        "world_probabilities": {key: share(part) for key, part in world_mass.items()},
        "chronology_mode_probabilities": {key: share(part) for key, part in mode_mass.items()},
        "joint_probabilities": {c: {w: share(part) for w, part in block.items()} for c, block in pairs.items()},
        "joint_chronology_probabilities": {
            c: {w: {m: share(part) for m, part in block.items()} for w, block in row.items()} for c, row in triples.items()
        },
    }
    if forecast_masses:
        probability = JOINT_PROBABILITY if joint else "future_reading_probability"
        probabilities[probability] = history._probability(*(masses[key] for key in forecast_masses))
    if ordered:
        probabilities[ORDER_PROBABILITIES] = {
            label: history._probability(masses[key], masses[key + "_complement"])
            for key, label in ORDER_OUTPUTS.items()
        }
    return status, evidence, probabilities


def _append_hulls(result, values, budget):
    singleton = True
    for key, value in values.items():
        budget.tick()
        if isinstance(value, dict):
            singleton &= _append_hulls(result.setdefault(key, {}), value, budget)
        else:
            result[key] = history._hull(result.get(key), value)
            singleton &= value[0] == value[1]
    return singleton


def _wire(value):
    if isinstance(value, dict):
        return {key: _wire(row) for key, row in value.items()}
    return history._wire(value)


def _empty_family(q):
    return dict.fromkeys(("family_status", "family_evidence", "family_generators",
                          *("family_" + field for field in probability_fields(q))))


def _family_result(fields, statuses, evidence, hulls, generators):
    positive = "BOUNDED" in statuses
    if statuses == {"BOUNDED"}:
        status = "all-positive"
    elif statuses == {"ZERO_EVIDENCE"}:
        status = "zero-evidence"
    elif positive and "ZERO_EVIDENCE" in statuses:
        status = "partly-defined"
    else:
        status = "positivity-unresolved"
    kind = "outer-enclosure" if positive else "zero-evidence" if status == "zero-evidence" else "unresolved"
    return {
        "family_status": status, "family_result_kind": kind, "family_evidence": history._wire(evidence),
        "family_generators": generators,
        **{"family_" + field: _wire(hulls[field]) if positive else None for field in fields},
    }


def _publish(q, result, priors, totals, worlds, modes, budget):
    reports, hulls, size = {}, {}, 0
    fields = probability_fields(q)
    family = "prior_family" in q
    family_hulls, generators, evidence_hull = {}, {}, None
    singleton = True
    for label, prior in priors.items():
        status, evidence, probabilities = _scenario(
            prior, totals, result["calibrations"], worlds, modes, budget,
            forecast="future_reading" in q, joint=JOINT_QUERY in q, ordered=ORDER_QUERY in q, allow_possible=family)
        singleton &= evidence[0] == evidence[1]
        header = {"evidence": history._wire(evidence), "status": status}
        if family:
            _append_hulls(family_hulls, probabilities, budget)
            evidence_hull = history._hull(evidence_hull, evidence)
            generators[label] = {**header, **dict.fromkeys(fields), **_wire(probabilities)}
            size += len(canonical(generators[label], budget.limits)) + len(label) + 4
        named = probabilities if status == "BOUNDED" else {}
        singleton &= _append_hulls(hulls, named, budget)
        row = {"prior": q["joint_priors"][label], **header, **dict.fromkeys(fields), **_wire(named)}
        size += len(canonical(row, budget.limits))
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Joint chronology posterior scenarios")
        reports[label] = row
    statuses = {row["status"] for row in reports.values()}
    if statuses == {"BOUNDED"}:
        kind = "exact-posterior-quantities" if singleton else "outer-enclosure"
        result.update({f"{field}_over_priors": _wire(hull) for field, hull in hulls.items()})
    elif statuses == {"ZERO_EVIDENCE"}:
        kind = "zero-evidence"
    else:
        kind = "partially-defined-posterior" if "BOUNDED" in statuses else "unresolved"
    result.update(status="OPEN", result_kind=kind, posteriors=reports)
    if family:
        result.update(_family_result(fields, statuses, evidence_hull, family_hulls, generators))
        if attainment.FIELD in q:
            result.update(attainment.publish(q[attainment.FIELD], _wire(family_hulls), generators, budget))


def evaluate(q, store, request, result, budget, findings):
    fields = {"format", "protocol_digest", "target_id", "steps", "law", "joint_priors",
              "event", "withheld_channels", "chronology"}
    joint = q["format"] == mixture.CHRONOLOGY_JOINT_REQUEST
    optional = {ORDER_QUERY, "prior_family"}
    if joint:
        fields.add(JOINT_QUERY)
    else:
        optional.update(("future_reading", attainment.FIELD))
    model._fields(q, fields | (q.keys() & optional))
    if joint:
        result.update(future_reading_conditional_independence_assumed=False,
                      future_reading_marginal_noise_law="centered-triangular-given-history-and-fit/v1",
                      joint_future_reading_method="shared-calibration-and-chronology-cell-frechet-bounds/v1")
    if ORDER_QUERY in q:
        require(q[ORDER_QUERY] is True, "JOINT_CHRONOLOGY_ORDER_QUERY")
        result[ORDER_QUERY] = True
    if "prior_family" in q:
        require(q["prior_family"] == mixture.PRIOR_FAMILY, "CALIBRATION_MIXTURE_PRIOR_FAMILY")
        result.update(prior_family=mixture.PRIOR_FAMILY, **_empty_family(q))
        result.update(family_result_kind="unresolved", family_status="positivity-unresolved")
    if attainment.FIELD in q:
        result.update({attainment.FIELD: attainment.read_query(q)}, **attainment.unresolved())
    require(q["law"] == LAW, "UNSUPPORTED_CALIBRATION_MIXTURE_LAW")
    require(all(q[key] == result[key] for key in ("protocol_digest", "target_id")), "CALIBRATION_MIXTURE_REQUEST")
    require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    model._fields(q["event"], ("lower", "upper"))
    model._interval([q["event"]["lower"], q["event"]["upper"]])
    chronology = q["chronology"]
    model._fields(chronology, ("first", "second", "windows"))
    modes = chronology["windows"]
    model._inventory(modes, 1)
    for interval in modes.values():
        model._interval(interval)
    result.update(format=mixture.CHRONOLOGY_JOINT_RESULT if joint else mixture.CHRONOLOGY_RESULT,
                  law=LAW, within_calibration_world_law=coupled_history.CHRONOLOGY_LAW,
                  steps=q["steps"], event=q["event"], chronology=chronology, withheld_channels=q["withheld_channels"],
                  prior_scope="named-joint-calibration-world-chronology-tables",
                  chronology_mode_shared_across_readings=True, chronology_modes=modes, component_masses=None)
    fields = probability_fields(q)
    result.update({f"{field}_over_priors": None for field in fields})
    originals = calibrated_originals.Originals(store, request, budget, diagnostic="JOINT_CALIBRATION_CHRONOLOGY")
    try:
        worlds, models = mixture._register(q, originals, result, budget)
        if attainment.FIELD in q:
            attainment.check_roster(result[attainment.FIELD], result)
        priors, active = _read_priors(q["joint_priors"], result["calibrations"], worlds, modes, budget)
        coupled_calibration_sensitivity.admit(models, originals, budget)
        mixture._report_chains(originals, result, budget)
        totals = _integrate(q, originals, result, worlds, modes, active, findings, budget)
        _publish(q, result, priors, totals, worlds, modes, budget)
        result["originals"] = sorted(originals.documents)
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        if "prior_family" in q:
            result.update(_empty_family(q), family_result_kind="unresolved")
            result["family_status"] = "positivity-unresolved"
        if attainment.FIELD in q:
            result.update(attainment.unresolved())
        return {**result, "status": error.status, "result_kind": "unresolved", "diagnostic": error.diagnostic(),
                "originals": sorted(originals.documents), "component_masses": None, "posteriors": None,
                **{f"{field}_over_priors": None for field in fields}}
