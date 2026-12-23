"""Fit dated terminal readings jointly to one physical state after a registered guarded response."""
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import unit
from ..numerics import closed_intervals, continuous_forward, coupled_history as flow, proxy_calibration
from . import calibrated_originals, coupled_guarded_response as guarded, finite_world_measurements as model
from .dissipative_window_mean import fit_request
from .forward_worlds import wire_intervals
from .measurement_context import DATED_CHANNEL_FORMAT


REQUEST = "scicert-coupled-guarded-observations-request/1"
RESULT = "scicert-coupled-guarded-observations-result/1"
OBSERVATIONS = "scicert-guarded-terminal-observation-set/1"
_BRANCHES = ("immediate", "delayed", "no_hit")


@dataclass(frozen=True)
class _Reading:
    name: str
    curve: proxy_calibration.Curve
    date: tuple[Fraction, Fraction]
    domain: tuple[Fraction, Fraction]
    measured: tuple[Fraction, Fraction]
    preimage: list
    report: dict


def guarded_request(q, budget):
    return canonical({"format": guarded.REQUEST, **{k: q[k] for k in ("model_digest", "target_id", "steps", "window", "guard", "response")}},
                     budget.limits)


def _display(band, scale, offset, budget):
    return tuple(budget.fraction(budget.fraction(v - offset) / scale) for v in band)


def _terminal_observation(name, spec, originals, ref, datum, required_age, target_chart, curves, budget, epoch):
    model._fields(spec, ("reading", "calibration"))
    reading = originals.adopt(spec["reading"], "terminal-reading")
    curve_doc = originals.adopt(spec["calibration"], "calibration")
    model._fields(reading, ("format", "channel", "quantity", "support", "unit", "time_datum", "time_unit", "age",
                            "value", "absolute_error"))
    probe = ref["probes"]["target"]
    declared = model._interval(reading["age"])
    dates_match = (declared == required_age if epoch is None else
                   epoch.dates_constrain or declared[0] <= required_age[0] <= required_age[1] <= declared[1])
    require(reading["format"] == DATED_CHANNEL_FORMAT and reading["channel"] == name and model._name(reading["quantity"])
            and reading["support"] == probe["support"] and reading["time_datum"] == datum == probe["time_datum"]
            and reading["time_unit"] == "s" and dates_match, "GUARDED_TERMINAL_READING")
    output_kind, multiplier, origin = unit(reading["unit"], budget)
    center = budget.fraction(budget.fraction(continuous_forward._number(reading["value"], budget) * multiplier) + origin)
    error = budget.fraction(continuous_forward._number(reading["absolute_error"], budget) * multiplier)
    require(error >= 0, "GUARDED_TERMINAL_READING_ERROR")
    measured = budget.fraction(center - error), budget.fraction(center + error)
    kind, scale, offset = target_chart
    key = spec["calibration"], reading["quantity"], output_kind
    if key not in curves:
        curves[key] = proxy_calibration.read_curve(curve_doc, state=probe["state"], quantity=reading["quantity"],
                                                   support=probe["support"], time_datum=datum, input_kind=kind,
                                                   output_kind=output_kind, budget=budget)
    curve = curves[key]
    domain = _display(curve.domain, scale, offset, budget)
    preimage = [_display(band, scale, offset, budget) for band in curve.preimage(measured, budget)]
    record = {"reading_digest": spec["reading"], "calibration_digest": spec["calibration"], "quantity": reading["quantity"],
              "support": reading["support"], "time_datum": datum, "time_unit": "s", "age": reading["age"],
              "reading_unit": reading["unit"], "absolute_error": reading["absolute_error"],
              "canonical_absolute_error": flow._wire(error, budget), "reading_bounds": guarded._wire(measured, budget),
              "calibration_output_discrepancy": flow._wire(curve.discrepancy, budget),
              "calibration_domain": guarded._wire(domain, budget),
              "terminal_preimage" if epoch is None else "epoch_preimage": wire_intervals(preimage, budget)}
    return _Reading(name, curve, declared, domain, measured, preimage, record)


def _registered_readings(q, originals, epoch):
    ensemble = originals.adopt(q["observations_digest"], "terminal-observation-set")
    fields = ("format", "model_digest", "target_id", "observations")
    model._fields(ensemble, fields if epoch is None else (*fields, "epoch"))
    require(ensemble["format"] == (OBSERVATIONS if epoch is None else epoch.ensemble_format)
            and (epoch is None or ensemble["epoch"] == epoch.name) and all(ensemble[k] == q[k] for k in ("model_digest", "target_id")),
            "GUARDED_TERMINAL_OBSERVATION_SET")
    specs = ensemble["observations"]
    model._inventory(specs, 1)
    return specs


def _measurements(specs, q, originals, ref, chart, required_age, budget, epoch):
    curves, aliases, replicates = {}, {}, {}
    records = {}
    used, size = set(), 0
    for name, spec in sorted(specs.items()):
        budget.tick()
        reading = _terminal_observation(
            name, spec, originals, ref, q["window"]["time_datum"], required_age, chart, curves, budget, epoch)
        canonical_reading = originals.aliases[spec["reading"]]
        require(canonical_reading not in used, "GUARDED_TERMINAL_DUPLICATE_READING")
        used.add(canonical_reading)
        pin = spec["calibration"]
        require(aliases.setdefault(originals.aliases[pin], pin) == pin, "GUARDED_TERMINAL_CALIBRATION_ALIAS")
        size += len(canonical({name: reading.report}, budget.limits))
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined terminal calibration preimages")
        records[name] = reading
        replicates.setdefault(pin, []).append(reading)
    joint, groups = None, {}
    for pin, readings in sorted(replicates.items()):
        budget.tick(len(readings))
        low = max(r.measured[0] for r in readings)
        high = min(r.measured[1] for r in readings)
        common = (low, high) if low <= high else None
        if common is None:
            inverse = []
        else:
            # The same original instrument produces a single calibrated output at the shared reading time.
            # Its allowed discrepancy applies once, after intersecting the reading bands.
            inverse = next((r.preimage for r in readings if r.measured == common), None)
            if inverse is None:
                curve = readings[0].curve
                inverse = [_display(b, chart[1], chart[2], budget) for b in curve.preimage(common, budget)]
        groups[pin] = {"channels": [r.name for r in readings], "reading_bounds": guarded._wire(common, budget),
                       "terminal_preimage" if epoch is None else "epoch_preimage": wire_intervals(inverse, budget)}
        size += len(canonical({pin: groups[pin]}, budget.limits))
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined terminal calibration groups")
        joint = inverse if joint is None else closed_intervals.intersection(joint, inverse, budget)
    return records, groups, joint, size


def _individual(reading, named_worlds, old_sets, budget):
    inverse = reading.preimage
    possible = False
    by_law = {}
    rights = tuple(hi for _, hi in inverse)
    budget.tick(len(inverse))
    for name, world in named_worlds:
        budget.tick()
        pin = world["dynamics"]
        cover = old_sets[pin]
        if not cover:
            continue
        if pin not in by_law:
            covered, intersects = True, False
            for low, high in cover:
                # At most three pre-fit components. Find the first inverse component
                # that could contain or touch this one without allocating intersections.
                budget.tick(1 + len(inverse).bit_length())
                i = bisect_left(rights, low)
                if i == len(inverse):
                    covered = False
                    break
                left, right = inverse[i]
                covered &= left <= low and high <= right
                intersects |= left <= high
            by_law[pin] = covered, intersects
        covered, intersects = by_law[pin]
        if covered and world["prefit_status"] == "inhabited":
            return {"fit_status": "inhabited", "witness_world": name}
        possible |= intersects
    return {"fit_status": "unresolved" if possible else "excluded", "witness_world": None}


def _conflict(prefit, fit, individuals):
    if fit == "inhabited":
        return "compatible"
    if prefit == "excluded":
        return "prefit-excluded"
    if fit == "excluded":
        statuses = {row["fit_status"] for row in individuals.values()}
        if prefit == "inhabited" and "excluded" in statuses:
            return "single-reading-incompatibility"
        if statuses == {"inhabited"}:
            return "individually-attainable-jointly-incompatible"
    return "unresolved"


def _fit(finding, possible, guaranteed, readings, byte_count, budget, epoch):
    original_branches = finding["branches_by_law"]
    require(original_branches.keys() == set(finding["registered_worlds"].values()), "GUARDED_TERMINAL_ROSTER")
    triggered_only = epoch is not None and epoch.requires_triggered_response
    # Coverage concerns every possible state in the acquisition model, including
    # a state that another reading will subsequently exclude.
    common_domain = max(r.domain[0] for r in readings.values()), min(r.domain[1] for r in readings.values())
    base, surviving, old_sets, new_sets = {}, {}, {}, {}
    preserved = {}
    for pin, original in original_branches.items():
        budget.tick()
        require(type(original) is dict and set(original) == set(_BRANCHES), "GUARDED_TERMINAL_ROSTER")
        branches = {**original, "no_hit": None} if triggered_only else original
        base[pin] = branches
        domain, outer, inner = common_domain, possible, guaranteed
        inactive = False
        if epoch is not None:
            shift, outer, inner = epoch.branch_transport(pin, possible, guaranteed, budget)
            inactive = shift is None
            if not inactive:
                # Every possible sampled state y - shift must be in the calibration domain.
                domain = budget.fraction(domain[0] + shift[1]), budget.fraction(domain[1] + shift[0])
            budget.tick(len(inner))
        right_ends = tuple(hi for _, hi in inner) if epoch is not None else ()
        old, new, wires = [], [], {}
        all_guaranteed = True
        for branch in _BRANCHES:
            band = branches[branch]
            if band is None:
                wires[branch] = []
                continue
            lo, hi = (closed_intervals.endpoint(x) for x in band)
            require(inactive or domain[0] <= lo <= hi <= domain[1],
                    "UNRESOLVED_OBLIGATION",
                    "A terminal calibration does not cover the entire pre-fit guarded state enclosure" if epoch is None else
                    "A calibration does not cover the entire pre-fit guarded state enclosure at acquisition")
            old.append((lo, hi))
            selected = closed_intervals.intersection([(lo, hi)], outer, budget)
            wires[branch] = wire_intervals(selected, budget)
            new.extend(selected)
            if epoch is not None and all_guaranteed:
                budget.tick(1 + len(right_ends).bit_length())
                i = bisect_left(right_ends, lo)
                all_guaranteed = i < len(inner) and inner[i][0] <= lo and hi <= inner[i][1]
        byte_count += len(canonical({pin: wires}, budget.limits))
        require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Terminal branch intersections across physical laws")
        old_sets[pin], new_sets[pin] = closed_intervals.union(old), closed_intervals.union(new)
        preserved[pin] = new_sets[pin] == old_sets[pin] if epoch is None else all_guaranteed and epoch.preserves_dates(pin)
        surviving[pin] = wires
    states, worlds = {}, {}
    for name, pin in finding["registered_worlds"].items():
        budget.tick()
        before = finding["worlds"][name]
        require(before["dynamics"] == pin and
                (before["fit_status"] == "excluded") == all(band is None for band in original_branches[pin].values()),
                "GUARDED_TERMINAL_ROSTER")
        if pin not in states:
            if not new_sets[pin]:
                status = "excluded"
            elif before["fit_status"] == "inhabited" and preserved[pin]:
                status = "inhabited"
            else:
                status = "unresolved"
                if epoch is not None and epoch.dates_constrain:
                    witness = epoch.find_date_witness(pin, old_sets[pin], budget)
                    if witness is not None:
                        byte_count += len(canonical({pin: witness}, budget.limits))
                        require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Combined guarded acquisition witnesses")
                        epoch.date_witnesses[pin] = witness
                        status = "inhabited"
            if epoch is not None and epoch.dates_constrain and new_sets[pin]:
                dates = epoch.condition_date_cover(pin, old_sets[pin], byte_count, budget, inhabited=status == "inhabited")
                if dates is not None:
                    if dates:
                        terminal = epoch.terminal_cover_at_dates(dates, budget)
                        retained = {branch: [] if band is None else closed_intervals.intersection(
                            closed_intervals.components([band]), terminal, budget,
                        ) for branch, band in base[pin].items()}
                        new_sets[pin] = closed_intervals.union(band for components in retained.values() for band in components)
                        require(new_sets[pin], "GUARDED_EPOCH_AGE_FIT")
                        surviving[pin] = {branch: wire_intervals(components, budget) for branch, components in retained.items()}
                        report = epoch.date_refinements[pin]
                    else:
                        new_sets[pin] = []
                        surviving[pin] = dict.fromkeys(_BRANCHES, [])
                        status = "excluded"
                        report = epoch.date_exclusions[pin]
                    byte_count += len(canonical({"report": report, "branches": surviving[pin]}, budget.limits))
                    require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Combined guarded acquisition refinements")
            states[pin] = {"dynamics": pin, "prefit_status": before["fit_status"], "fit_status": status,
                           **guarded._terminal(new_sets[pin], status == "inhabited", budget)}
        worlds[name] = states[pin]
        byte_count += len(canonical({name: worlds[name]}, budget.limits))
        require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Combined terminal world results")
    inhabited = any(w["fit_status"] == "inhabited" for w in worlds.values())
    combined = closed_intervals.union(b for intervals in new_sets.values() for b in intervals)
    fit = "inhabited" if inhabited else "unresolved" if combined else "excluded"
    result = {"branches_by_law": surviving, "worlds": worlds, "fit_status": fit,
              "result_kind": {"inhabited": "outer-enclosure", "unresolved": "unresolved", "excluded": "empty-world-class"}[fit],
              **guarded._terminal(combined, inhabited, budget)}
    if epoch is None:
        named_worlds = sorted(worlds.items())
        individuals = {name: _individual(reading, named_worlds, old_sets, budget) for name, reading in readings.items()}
        result.update(individual_readings=individuals, reading_conflict_status=_conflict(finding["fit_status"], fit, individuals))
    else:
        epoch.fitted_dates(old_sets, result, byte_count, budget, terminal_covers=new_sets)
        if triggered_only:
            epoch.reading_conflict(result, readings, old_sets, budget)
    return result


def evaluate_source(value, store, request, *, budget=None, materials=None):
    return _evaluate_observations(value, store, request, budget=budget, materials=materials)


def _evaluate_observations(value, store, request, *, budget, materials, epoch=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments("coupled_guarded_observations" if epoch is None else "coupled_guarded_epoch", value)
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(isinstance(budget, Budget) and type(request) is bytes, "GUARDED_TERMINAL_REQUEST")
    selected = {k: value[k] for k in ("model_digest", "target_id")}
    result = {"format": RESULT if epoch is None else epoch.result_format, **selected, "observations_digest": value["observations_digest"],
              "request_sha256": raw_digest(request), "time_unit": "s", "time_datum": None, "unit": None,
              "fit_request_sha256": None, "fit_finding_sha256": None, "passage_request_sha256": None,
              "passage_finding_sha256": None, "guarded_request_sha256": None, "guarded_finding_sha256": None,
              "prefit_status": "unresolved", "prefit_passage_status": "unresolved", "reading_age_bounds": None,
              "reading_error_bounds": None, "kernel_checked": False, "training_reward_eligible": False}
    if epoch is not None:
        result.update(epoch=epoch.name, epoch_age=None, epoch_age_box=None, epoch_age_basis=None,
                      epoch_age_bounds=None, terminal_shift_bounds=None)
    originals = None
    try:
        q = decode(request, budget.limits)
        model._fields(q, ("format", "model_digest", "target_id", "steps", "window", "guard", "response", "observations_digest"))
        if epoch is not None:
            epoch.select_format(q["format"], result)
        require(q["format"] == (REQUEST if epoch is None else epoch.request_format)
                and all(q[k] == result[k] for k in ("model_digest", "target_id", "observations_digest")),
                "GUARDED_TERMINAL_REQUEST")
        base_request = guarded_request(q, budget)
        start, end, _, reset = guarded._read(decode(base_request, budget.limits), selected, budget)
        result.update(steps=q["steps"], guard=q["guard"], response=q["response"], window=q["window"],
                      time_datum=q["window"]["time_datum"], guarded_request_sha256=raw_digest(base_request))
        originals = calibrated_originals.Originals(store, request, budget, diagnostic="GUARDED_TERMINAL")
        for child in (base_request, guarded.passage_request(q, budget), fit_request(selected, q["steps"], budget)):
            originals.roles[raw_digest(child)] = "request"
        wrapper, ref, _, _, bounds, _, _ = calibrated_originals.read_physical(selected, originals, budget)
        base_pins = sorted(originals.documents)
        chart = unit(ref["target_coordinate"]["chart"], budget)
        result.update(physical_model=wrapper["physical_model"], target_coordinate=ref["target_coordinate"],
                      unit=ref["target_coordinate"]["display_unit"], calibrations=wrapper["calibrations"])
        require(q["response"]["unit"] == result["unit"], "COUPLED_GUARDED_RESPONSE_UNIT")
        model._fields(ref["probes"]["target"], ("state", "support", "time_datum", "age", "structural_error"))
        specs = _registered_readings(q, originals, epoch)
        required_age = (end, end) if epoch is None else epoch.register(ref, bounds, start, end, reset.rate, result, budget, materials)
        readings, groups, joint, size = _measurements(specs, q, originals, ref, chart, required_age, budget, epoch)
        if epoch is not None:
            epoch.intersect_dates(readings, result, budget)
        finding = guarded.evaluate_source(selected, originals.opened, base_request, budget=budget, materials=materials,
                                          _passage_roots=None if epoch is None else epoch.roots,
                                          _fit_capture=epoch.capture_fit if epoch is not None and epoch.dates_constrain else None,
                                          _mesh_capture=None if epoch is None else epoch.point_mesh_capture())
        if materials is not None:
            materials.update(guarded_request=base_request, guarded_finding=finding)
        result.update(guarded_finding_sha256=raw_digest(canonical(finding, budget.limits)),
                      prefit_status=finding["fit_status"], prefit_passage_status=finding["passage_status"])
        for key in ("target_state", "registered_worlds", "prior_constrained_reading_ages", "reading_age_bounds", "reading_error_bounds",
                    "passage_request_sha256", "passage_finding_sha256", "fit_request_sha256", "fit_finding_sha256"):
            if key in finding:
                result[key] = finding[key]
        if "diagnostic" in finding:
            d = finding["diagnostic"]
            raise VerificationError(d["code"], d["message"], d.get("path", ""))
        require(finding["format"] == guarded.RESULT and finding["request_sha256"] == result["guarded_request_sha256"]
                and finding["originals"] == base_pins and all(finding[k] == result[k] for k in (
                    "model_digest", "target_id", "target_coordinate", "physical_model", "unit", "time_datum",
                    "calibrations", "window", "steps", "guard", "response")), "GUARDED_TERMINAL_CHILD_BINDING")
        chains = dict(finding.get("calibration_chains", {}))
        observations = {name: reading.report for name, reading in readings.items()}
        new_curves = {record["calibration_digest"] for record in observations.values()} - set(wrapper["calibrations"].values())
        chains.update(calibrated_originals.calibration_chains(new_curves, originals.document, budget))
        if chains:
            result["calibration_chains"] = chains
        if epoch is None:
            possible = guaranteed = joint
            result["joint_terminal_preimage"] = wire_intervals(joint, budget)
        else:
            possible, guaranteed, size = epoch.transport(finding, joint, result, size, budget)
        result.update(_fit(finding, possible, guaranteed, readings, size, budget, epoch),
                      observations=observations, calibration_groups=groups, originals=sorted(originals.documents), status="OPEN")
        if materials is not None and epoch is not None and epoch.dates_constrain:
            materials["epoch_date_certificates"] = epoch.date_certificates
        canonical(result, budget.limits)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        result.pop("calibration_chains", None)
        unavailable = ({"joint_terminal_preimage": None, "individual_readings": None, "reading_conflict_status": "unresolved"}
                       if epoch is None else {"joint_epoch_preimage": None, "possible_terminal_preimage": None,
                                              "guaranteed_terminal_preimage": None, "guaranteed_hit_by_law": None,
                                              "acquisition_age_regions_by_law": None, "acquisition_age_regions": None,
                                              "acquisition_age_bounds": None, "joint_acquisition_support": None})
        if epoch is not None and epoch.dates_constrain:
            unavailable["acquisition_witness_by_law"] = None
            unavailable["acquisition_date_exclusions_by_law"] = None
            unavailable["acquisition_date_refinements_by_law"] = None
            unavailable.update(epoch.unavailable_projections())
        return {**result, **unavailable, "status": error.status, "diagnostic": error.diagnostic(), "fit_status": "unresolved",
                "result_kind": "unresolved", "worlds": None, "branches_by_law": None, "terminal_regions": None,
                "terminal_bounds": None, "observations": None, "calibration_groups": None,
                "originals": sorted(originals.documents) if originals is not None else []}
