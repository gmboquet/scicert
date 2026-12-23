"""Score finite-history decisions against the attainable components of registered proxy models."""
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode
from ..core.errors import VerificationError, require
from ..evidence import calibrated_proxy_history as calibrated, coupled_history, finite_world_measurements as model, measurement_context
from ..evidence import coupled_history_attainment as attainment, coupled_horizon_mean, coupled_mesh_refinement, coupled_threshold_passage
from ..evidence import coupled_guarded_epoch, coupled_guarded_response
from ..numerics import calibrated_history_projection, closed_intervals, continuous_forward, coupled_history as solver, proxy_calibration
from . import forward_decisions, identification_reward as reward, reading_conflict_decisions as conflict
from . import guarded_epoch_decisions as epoch, guarded_response_decisions as guarded, threshold_passage_decisions as passage


def _single_exclusions(world):
    excluded = []
    for channel, report in world["channels"].items():
        [(lo, hi)] = closed_intervals.components([report["prior_input_enclosure"]])
        inputs = closed_intervals.components(report["nominal_input_bands"])
        # An affine scalar projected from a convex prior attains every value between its extrema.
        if not any(a <= hi and lo <= b for a, b in inputs):
            excluded.append(channel)
    return sorted(excluded)


class _JointExclusion:
    """Retain the tested world's shared-prior system for on-demand subset checks."""

    def __init__(self, pin, *, with_bounds=False):
        self.with_bounds = with_bounds
        self.pin = pin
        self.minimal = None

    def __setitem__(self, pin, data):
        prior, target, channels, result, _, _ = data
        if pin != self.pin or result["conditioned_intervals"]:
            return
        if not self.with_bounds and (target.reduction_error or target.structural_error or any(
                r.reduction_error or r.structural_error or curve.discrepancy for r, curve in channels.values())):
            return
        self.prior = tuple(prior.values())
        self.dimension = len(target.coefficients)
        self.channels = {}
        self.preimages = {}
        self.tautologies = set()
        for name, (response, _) in channels.items():
            probe = result["channels"][name]
            self.preimages[name] = probe["preimage"]
            extrema = probe["prior_projection"]
            lo, hi = extrema["lower"][0], extrema["upper"][0]
            bands = [(a, b) for a, b in probe["nominal_bands"] if a <= hi and lo <= b]
            self.channels[name] = response, bands
            if any(a <= lo and hi <= b for a, b in bands):
                self.tautologies.add(name)
        # Each pruned prefix excludes every extension. The union of nonzero
        # channel multipliers therefore still excludes the prior. An empty band
        # roster produces no prefix certificates and is handled as a singleton.
        supported = {label[1] for entry in result["exclusions"]
                     for label, w in zip(entry["row_labels"], entry["multipliers"], strict=True)
                     if w and label[0] == "channel"}
        self.conflict = (supported or set(channels)) - self.tautologies

    def _feasible(self, selected, budget):
        budget.tick()
        selected = selected - self.tautologies
        if any(not self.channels[k][1] for k in selected):
            return False
        if len(selected) <= 1:
            # Every retained scalar band intersects its exact affine prior range.
            return True
        if self.conflict <= selected:
            return False
        return calibrated_history_projection.subset_feasible(self.prior, self.dimension, self.channels, selected, budget)

    def _physical_fit(self, selected, budget):
        if not self._feasible(selected, budget):
            return False
        if not self.with_bounds or not any(self.channels[k][0].reduction_error for k in selected):
            return True
        safe = {k: (self.channels[k][0], attainment.safe_bands(
            self.preimages[k], self.channels[k][0], budget)) for k in selected}
        if calibrated_history_projection.subset_feasible(self.prior, self.dimension, safe, selected, budget):
            return True
        return None

    def _deletions_fit(self, selected, budget):
        unresolved = False
        for name in sorted(selected):
            fit = self._physical_fit(selected - {name}, budget)
            if fit is False:
                return False
            unresolved |= fit is None
        require(not unresolved, "UNRESOLVED_OBLIGATION",
                "The remaining readings need a common physical fit after removing each cited reading")
        return True

    def necessary(self, names, budget):
        selected = set(names)
        if not selected <= self.channels.keys() or (not self.with_bounds and selected & self.tautologies):
            return False
        if self.minimal is not None and selected == set(self.minimal):
            return True
        fit = self._physical_fit(selected, budget)
        if fit is True:
            return False
        if not self._deletions_fit(selected, budget):
            return False
        require(fit is False, "UNRESOLVED_OBLIGATION", "Physical compatibility of the cited readings is unresolved")
        return True

    def minimal_witness(self, budget):
        if self.minimal is None:
            selected = set(self.conflict)
            for name in sorted(selected):
                reduced = selected - {name}
                if not self._feasible(reduced, budget):
                    selected = reduced
            # A feasible deletion stays feasible after any later deletions.
            if self.with_bounds:
                require(self._deletions_fit(selected, budget), "UNRESOLVED_OBLIGATION",
                        "Physical minimality of the excluded reading set")
            self.minimal = tuple(sorted(selected))
        return self.minimal


def _witness_budget():
    return Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))


def prepare(task, wrapper, references, attachment):
    value = {"model_digest": task["reference_digest"], "target_id": task["target_id"]}
    with_bounds = task["format"] == reward.COUPLED_BOUNDS_TASK
    bounded = reward.BOUNDED_ESTIMATES.get(task["format"])
    if bounded:
        request, law_formats = bounded.request(task), solver.FORMATS
        evaluate = (coupled_horizon_mean.evaluate_source if task["format"] in reward.HORIZON_MEAN_TASKS
                    else coupled_mesh_refinement.evaluate_source)
    elif task["format"] == passage.TASK:
        request, law_formats = passage.request(task), solver.FORMATS
        evaluate = coupled_threshold_passage.evaluate_source
    elif task["format"] == guarded.TASK:
        request, law_formats = guarded.request(task), solver.FORMATS
        evaluate = coupled_guarded_response.evaluate_source
    elif task["format"] == epoch.TASK:
        request, law_formats = epoch.request(task), solver.FORMATS
        evaluate = coupled_guarded_epoch.evaluate_source
        value["observations_digest"] = task["observations_digest"]
    elif task["format"] in reward.COUPLED_TASKS:
        steps = task["steps"]
        require(type(steps) is int and 1 <= steps <= 4096, "COUPLED_HISTORY_STEP_COUNT")
        if task["format"] == conflict.TASK:
            request = conflict.request(task)
        else:
            request_format = coupled_history.SET_BOUNDS_REQUEST if with_bounds else coupled_history.SET_REQUEST
            request = canonical({"format": request_format, **value, "steps": steps})
        evaluate, law_formats = coupled_history.evaluate_source, solver.FORMATS
    else:
        reduction = task["trajectory_reduction"]
        require(reduction in (continuous_forward.ORIGIN_REDUCTION, continuous_forward.CENTERED_REDUCTION),
                "UNSUPPORTED_CONTINUOUS_FORWARD_REDUCTION")
        request = canonical({"format": calibrated.REQUEST, **value, "trajectory_reduction": reduction})
        evaluate, law_formats = calibrated.evaluate_source, (continuous_forward.FORMAT,)
    model._fields(wrapper, ("format", "physical_model", "calibrations"))
    ref = attachment(wrapper["physical_model"])
    require(type(ref) is dict and ref.get("format") == model.CONTINUOUS_FORMAT, "CALIBRATED_HISTORY_PHYSICAL_MODEL")
    require(ref.get("target_id") == task["target_id"] and type(ref.get("target_coordinate")) is dict and
            canonical(ref["target_coordinate"], reward.LIMITS) == canonical(task["target_coordinate"], reward.LIMITS),
            "IDENTIFICATION_REWARD_WRONG_TARGET")
    model._inventory(ref.get("worlds"), 2)
    model._inventory(ref.get("channels"), 1)
    pins = wrapper["calibrations"]
    require(type(pins) is dict and pins.keys() == ref["channels"].keys(), "CALIBRATED_HISTORY_CHANNEL_ROSTER")
    laws, readings, curve_pins = set(), set(), set()
    for entry in ref["worlds"].values():
        model._fields(entry, ("dynamics",))
        reward._digest(entry["dynamics"])
        laws.add(entry["dynamics"])
    for name, channel in ref["channels"].items():
        model._fields(channel, ("quantity", "support", "unit", "source"))
        reward._digest(channel["source"])
        reward._digest(pins[name])
        readings.add(channel["source"])
        curve_pins.add(pins[name])
    require(len(readings) == len(ref["channels"]), "IDENTIFICATION_REWARD_REUSED_REFERENCE")
    specs = {}
    if task["format"] == epoch.TASK:
        specs = epoch.observation_roles(task, attachment)
        epoch_readings = {r["reading"] for r in specs.values()}
        require(readings.isdisjoint(epoch_readings), "IDENTIFICATION_REWARD_REUSED_REFERENCE")
        readings.update(epoch_readings)
        curve_pins.update(r["calibration"] for r in specs.values())
    roles = [{task["reference_digest"]}, {wrapper["physical_model"]}, readings, laws, curve_pins]
    if specs:
        roles.append({task["observations_digest"]})
    require(sum(map(len, roles)) == len(set.union(*roles)), "IDENTIFICATION_REWARD_REUSED_REFERENCE")
    require(set(references) == set.union(*roles), "IDENTIFICATION_REWARD_UNEXPECTED_REFERENCE")
    # Bind every role even if the projection encounters a resource or coverage limit in the first world.
    for roster, formats in ((laws, law_formats), (readings, (measurement_context.DATED_CHANNEL_FORMAT,)),
                            (curve_pins, proxy_calibration.FORMATS)):
        for pin in roster:
            original = attachment(pin)
            require(type(original) is dict and original.get("format") in formats, "CALIBRATED_HISTORY_ORIGINAL_ROLES")

    require(task["prior_worlds"] == sorted(ref["worlds"]), "IDENTIFICATION_REWARD_INCOMPLETE_PRIOR")
    if task["format"] == conflict.TASK:
        query = decode(request)["reading_conflict"]
        require(query["world"] in ref["worlds"] and set(query["readings"]) <= ref["channels"].keys(),
                "COUPLED_HISTORY_READING_CONFLICT")
    fact = {"reference_format": calibrated.MODEL, "study_sampling": "supplied-measurements", "model_identity": ref["model_id"],
            "physical_model": wrapper["physical_model"], "calibration_digests": sorted(curve_pins),
            "simulation_digests": sorted(laws)}
    worlds = {name: {"world_id": name, "dynamics": w["dynamics"]} for name, w in ref["worlds"].items()}
    if task["format"] in (passage.TASK, guarded.TASK, epoch.TASK):
        result = evaluate(value, references, request)
        category = reward.CLASSIFICATIONS[task["format"]]
        known = category.verdict(task, result) or "unresolved"
        if "diagnostic" in result:
            fact["diagnostic"] = result["diagnostic"]
        else:
            require(result["registered_worlds"] == {n: w["dynamics"] for n, w in worlds.items()}
                    and result["physical_model"] == wrapper["physical_model"] and result["calibrations"] == pins
                    and result["originals"] == sorted(references), "IDENTIFICATION_REWARD_PASSAGE_BINDING")
        if specs:
            fact["observations_digest"] = task["observations_digest"]
            if "diagnostic" not in result:
                require({n: {"reading": row["reading_digest"], "calibration": row["calibration_digest"]}
                         for n, row in result["observations"].items()} == specs, "IDENTIFICATION_REWARD_GUARDED_EPOCH_BINDING")
        status_field = {passage.TASK: "passage_status", guarded.TASK: "guarded_response_status", epoch.TASK: epoch.STATUS}
        fact[status_field[task["format"]]] = known
        fact.update(calibrated_finding=result, status=known, result_kind=result["result_kind"], retained_worlds=None)
        return fact, worlds, sorted(readings)
    if bounded:
        result = evaluate(value, references, request)
        fact["calibrated_finding"] = result
        bounded.populate(task, result, fact, worlds)
        return fact, worlds, sorted(readings)
    tested = (_JointExclusion(ref["worlds"][task["tested_world"]]["dynamics"], with_bounds=with_bounds)
              if task["kind"] == "test-world" else None)
    result = evaluate(value, references, request, raw_projections=tested)
    kind = result["result_kind"]
    fact.update(calibrated_finding=result, status=result["identification_status"], result_kind=kind)
    if task["format"] == conflict.TASK:
        status = conflict.verdict(task, result)
        fact.update(reading_conflict_query=query, reading_conflict_status=status or "unresolved", retained_worlds=None)
        if "diagnostic" in result:
            fact["diagnostic"] = result["diagnostic"]
        return fact, worlds, sorted(readings)
    if kind == "unresolved":
        fact.update(retained_worlds=None, diagnostic=result["diagnostic"])
        return fact, worlds, sorted(readings)

    original_exact = kind == "exact-attainable-set"
    require(original_exact or kind == "outer-enclosure", "IDENTIFICATION_REWARD_REFERENCE_PROFILE")
    exact = attainment.complete_ranges(result) if with_bounds else original_exact
    prior = result["prior_target_intervals" if original_exact else "prior_target_enclosure_intervals"]
    fitted = result["identified_target_intervals" if original_exact else "target_enclosure_intervals"]
    if with_bounds:
        fact["result_kind"] = "exact-attainable-set" if exact else "outer-enclosure"
    if with_bounds and exact:
        fact.update(status=(
            "empty-world-class" if not fitted else "point-model-conditional/v1"
            if len(fitted) == 1 and fitted[0][0] == fitted[0][1] else "set-model-conditional/v1"))
    fact.update({"prior_target_intervals" if exact else "prior_target_enclosure_intervals": prior,
                 "identified_target_intervals" if exact else "target_enclosure_intervals": fitted,
                 "prior_intervals" if exact else "prior_enclosed_intervals": closed_intervals.components(prior),
                 "identified_intervals" if exact else "enclosed_intervals": closed_intervals.components(fitted),
                 "retained_worlds": result["retained_worlds" if original_exact else "possibly_retained_worlds"]})
    for name, world in result["worlds"].items():
        original_world_exact = world["result_kind"] == "exact-attainable-set"
        wire = world["identified_target_intervals" if original_world_exact else "target_enclosure_intervals"]
        intervals = closed_intervals.components(wire)
        prior = closed_intervals.components(world["prior_target_intervals" if original_world_exact else "prior_target_enclosure_intervals"])
        world_exact = original_world_exact or exact
        excluded = []
        if world_exact and not intervals:
            if with_bounds:
                recorded = result["projection_fit_diagnostics"][name]["channels"]
                excluded = sorted(k for k, reading in recorded.items() if reading["status"] == "incompatible")
            else:
                excluded = _single_exclusions(world)
        worlds[name].update({"intervals" if world_exact else "enclosed_intervals": intervals,
                             "prior_intervals" if world_exact else "prior_enclosed_intervals": prior,
                             "baseline_compatible": True, "excluded_by": excluded})
        if tested is not None and exact and name == task["tested_world"] and not intervals and fact["retained_worlds"]:
            worlds[name]["_joint_exclusion"] = tested
    return fact, worlds, sorted(readings)


def _ranges(prepared, name):
    return prepared.worlds.get(name, {}).get("intervals", [])


def score(action, prepared):
    mode, kind = action.get("action"), prepared.task["kind"]
    if mode == "point":
        return forward_decisions.score(action, prepared)
    if mode == "set":
        key = "intervals" if "intervals" in action else "values"
        reward._fields(action, ("action", key), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        entries = action[key]
        require(type(entries) is list and entries, "IDENTIFICATION_REWARD_ANSWER_SET")
        proposed = closed_intervals.components(entries if key == "intervals" else [[v, v] for v in entries])
        known = prepared.fact["identified_intervals"]
        width = known[-1][1] - known[0][0] if known else 0
        ok = kind == "estimate" and 0 < width <= prepared.width and known != prepared.fact["prior_intervals"] and proposed == known
        return ok, mode, "the submitted components cover exactly the attainable calibrated targets within the requested width"
    if mode == "counterexample":
        keys = ("action", "world", "value") if "value" in action else ("action", "world")
        reward._fields(action, keys, "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        require(reward._text(action["world"]), "IDENTIFICATION_REWARD_WITNESS")
        ranges = _ranges(prepared, action["world"])
        value = closed_intervals.endpoint(action["value"]) if "value" in action else None
        ok = False
        if kind == "test-universal-interval" and ranges:
            lo, hi = prepared.challenged
            ok = (all(b < lo or hi < a for a, b in ranges) if value is None else
                  not lo <= value <= hi and any(a <= value <= b for a, b in ranges))
        return ok, mode, "the named history supplies an attainable counterexample to the challenged interval"
    if mode == "abstain":
        if "witnesses" in action:
            reward._fields(action, ("action", "witnesses"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            witnesses = action["witnesses"]
            require(type(witnesses) is list and len(witnesses) == 2 and all(type(w) is dict and
                    set(w) == {"world", "value"} and reward._text(w["world"]) for w in witnesses), "IDENTIFICATION_REWARD_WITNESS")
            values = [closed_intervals.endpoint(w["value"]) for w in witnesses]
            ok = all(any(a <= v <= b for a, b in _ranges(prepared, w["world"])) for w, v in zip(witnesses, values, strict=True))
            gap = abs(values[0] - values[1])
        else:
            reward._fields(action, ("action", "witness_worlds"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
            ids = action["witness_worlds"]
            require(type(ids) is list and len(ids) <= 64 and all(reward._text(k) for k in ids)
                    and len(set(ids)) == len(ids), "IDENTIFICATION_REWARD_WITNESS")
            ranges = [_ranges(prepared, name) for name in ids]
            ok = len(ranges) == 2 and all(ranges)
            gap = max(ranges[0][-1][1] - ranges[1][0][0], ranges[1][-1][1] - ranges[0][0][0]) if ok else 0
        return kind == "estimate" and ok and gap > prepared.width, mode, "two attainable outcomes exceed the requested width"
    if mode == "reject" and "observations" in action:
        reward._fields(action, ("action", "world", "observations"), "IDENTIFICATION_REWARD_ANSWER_FIELDS")
        ids = action["observations"]
        require(reward._text(action["world"]) and type(ids) is list and 2 <= len(ids) <= 64
                and all(reward._text(k) for k in ids) and len(set(ids)) == len(ids), "IDENTIFICATION_REWARD_WITNESS")
        witness = prepared.worlds.get(action["world"], {}).get("_joint_exclusion")
        ok = witness is not None and witness.necessary(ids, _witness_budget())
        return ok, mode, "the cited channels jointly exclude the tested world and each channel is necessary"
    # The original single-observation rejection rule consumes the proved excluded_by roster.
    return None


def controls(prepared):
    fact = prepared.fact
    kind = prepared.task["kind"]
    ranges = fact["identified_intervals"]
    answer = None
    if kind == "estimate" and ranges:
        wire = fact["identified_target_intervals"]
        answer = ({"action": "point", "value": wire[0][0]} if len(ranges) == 1 and ranges[0][0] == ranges[0][1]
                  else {"action": "set", "intervals": wire})
    elif kind == "test-world" and fact["retained_worlds"]:
        name = prepared.task["tested_world"]
        world = prepared.worlds[name]
        exclusions = world["excluded_by"]
        if exclusions:
            answer = {"action": "reject", "world": name, "observation": exclusions[0]}
        elif "_joint_exclusion" in world and prepared.rewards["reject"] > 0:
            try:
                witness = world["_joint_exclusion"].minimal_witness(_witness_budget())
            except VerificationError as error:
                if error.status != "RESOURCE_LIMIT":
                    raise
                raise VerificationError("UNRESOLVED_OBLIGATION", f"Calibrated exclusion witness: {error.code}") from error
            require(len(witness) >= 2, "UNRESOLVED_OBLIGATION", "No validated multichannel control witness")
            world["joint_exclusion"] = list(witness)
            answer = {"action": "reject", "world": name, "observations": list(witness)}
    elif kind == "test-universal-interval":
        lo, hi = prepared.challenged
        for name in fact["retained_worlds"]:
            bounds = _ranges(prepared, name)
            if bounds[0][0] < lo or hi < bounds[-1][1]:
                world = fact["calibrated_finding"]["worlds"][name]
                wire = world["identified_target_intervals" if "identified_target_intervals" in world else "target_enclosure_intervals"]
                answer = {"action": "counterexample", "world": name, "value": wire[0][0] if bounds[0][0] < lo else wire[-1][1]}
                break
    useful = bool(answer and reward._score(answer, prepared)[0] and prepared.rewards[answer["action"]] > 0)
    if prepared.task["format"] in reward.BOUNDED_ESTIMATES:
        # The always-abstain control must be able to name the two attained outcomes it relies on.
        known = [pieces for name in fact["retained_worlds"] if (pieces := _ranges(prepared, name))]
        gap = max(p[-1][1] for p in known) - min(p[0][0] for p in known) if known else 0
        return useful, prepared.rewards["abstain"] if gap > prepared.width else Fraction()
    abstain = prepared.rewards["abstain"] if kind == "estimate" and ranges and ranges[-1][1] - ranges[0][0] > prepared.width else Fraction()
    return useful, abstain
