"""Paired verification of scientific decisions against protected finite-world measurements."""
from fractions import Fraction

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..evidence import calibrated_proxy_history, calibration_mixture_posterior as mixture
from ..evidence import finite_world_measurements, forward_worlds
from ..numerics.rational import format_q, rational
from ..policy import identification_reward as reward
from . import calibration_probability_cases, decision_harness, decision_transfer, sealed_observations

FORMAT = "scicert-checkpoint-promotion-protocol/5"
EVALUATION = "scicert-checkpoint-promotion-evaluation/5"
EXTERNAL = "committed-identification-answers/v1"
TREE = "exact-threshold-tree-identification/v1"
ANSWER = "scicert-checkpoint-identification-answer/1"
INPUT = "scicert-checkpoint-decision-input/1"
CHECKPOINT = "scicert-identification-tree-checkpoint/1"

def measurement_finding(case):
    """Evidence a reviewer signs for a jointly constrained measurement case."""
    if case.get("reference_format") == mixture.PROTOCOL:
        require(case.get("task_format") == reward.PROBABILITY_RANGE_TASK, "PROMOTION_IDENTIFICATION_REFERENCE")
        finding = {k: case[k] for k in ("reference", "reference_format", "posterior_finding", "probability",
                                        "probability_range_query", "probability_status", "measurement_digests",
                                        "simulation_digests")}
        finding["probability_assessment"] = {
            arm: {k: case[arm][k] for k in ("answer", "criterion_satisfied", "task_utility")}
            for arm in ("baseline", "candidate")
        }
        return {"measurement_finding": finding}
    if case.get("reference_format") == calibrated_proxy_history.MODEL:
        fields = ("reference", "reference_format", "calibrated_finding", "measurement_digests", "simulation_digests")
        finding = {key: case[key] for key in fields}
        task_format = case.get("task_format")
        assessments = {reward.COUPLED_CONFLICT_TASK: "reading_conflict_assessment",
                       reward.THRESHOLD_PASSAGE_TASK: "passage_assessment",
                       reward.GUARDED_RESPONSE_TASK: "guarded_response_assessment",
                       reward.GUARDED_EPOCH_TASK: "guarded_epoch_assessment",
                       reward.COUPLED_REFINEMENT_TASK: "refinement_assessment",
                       **dict.fromkeys(reward.HORIZON_MEAN_TASKS, "horizon_mean_assessment")}
        if task_format in assessments:
            assessment = assessments[task_format]
            finding[assessment] = {
                arm: {k: case[arm][k] for k in ("answer", "criterion_satisfied", "task_utility")}
                for arm in ("baseline", "candidate")
            }
        if task_format == reward.COUPLED_REFINEMENT_TASK:
            from .forward_proof import refinement_meshes
            finding["refinement_meshes"] = refinement_meshes(case["calibrated_finding"])
        elif task_format in reward.HORIZON_MEAN_TASKS:
            from .forward_proof import horizon_mean_fit
            finding["horizon_mean_fit"] = horizon_mean_fit(case["calibrated_finding"])
        elif task_format == reward.THRESHOLD_PASSAGE_TASK:
            from .forward_proof import passage_fit
            finding["passage_fit"] = passage_fit(case["calibrated_finding"])
            finding["passage_status"] = case["passage_status"]
        elif task_format == reward.GUARDED_RESPONSE_TASK:
            from .forward_proof import guarded_response_lineage
            finding["guarded_response_lineage"] = guarded_response_lineage(case["calibrated_finding"])
            finding["guarded_response_status"] = case["guarded_response_status"]
        elif task_format == reward.GUARDED_EPOCH_TASK:
            from .forward_proof import guarded_epoch_lineage
            finding["guarded_epoch_lineage"] = guarded_epoch_lineage(case["calibrated_finding"])
            finding["guarded_epoch_status"] = case["guarded_epoch_status"]
        return {"measurement_finding": finding}
    if "prior_feasible_point" not in case:
        return {}
    fields = ("reference", "reference_format", "measurement_digests", "prior_feasible_point",
              "measurement_witnesses", "retained_worlds")
    result = {k: case[k] for k in fields}
    if "simulation_digests" in case:
        result.update(forward_worlds.finding(case))
    else:
        result["retained_values"] = case["retained_values"]
    return {"measurement_finding": result}


def simulation_pins(row):
    """Public simulated dynamics and planned instrument originals for a sealed case."""
    if "simulation_originals" not in row:
        return {}
    pins = row["simulation_originals"]
    require(type(pins) is dict and 1 <= len(pins) <= 64, "DECISION_SIMULATION_INVENTORY")
    for raw, content in pins.items():
        reward._digest(raw)
        reward._digest(content)
    return pins


def _calibration_originals(reference, document=None):
    if type(reference) is dict and reference.get("format") == mixture.PROTOCOL:
        require(callable(document), "DECISION_ORIGINAL_ROLES")
        groups = calibration_probability_cases.wrappers(reference, document)
        return {reference["physical_model"], *reference["calibrations"].values(),
                *(pin for curves in groups.values() for pin in curves.values())}
    if type(reference) is not dict or reference.get("format") != calibrated_proxy_history.MODEL:
        return set()
    require(type(reference.get("calibrations")) is dict and 1 <= len(reference["calibrations"]) <= 64,
            "DECISION_ORIGINAL_ROLES")
    physical = reference.get("physical_model")
    reward._digest(physical)
    for pin in reference["calibrations"].values():
        reward._digest(pin)
    return {physical, *reference["calibrations"].values()}


def _original_roles(prepared, simulations, private):
    fact = prepared.fact
    observed = set(fact["measurement_digests"])
    dynamics = set(fact.get("simulation_digests", ()))
    planned = set(fact.get("planned_instrument_digests", ()))
    auxiliaries = ({fact["physical_model"], *fact["calibration_digests"]}
                   if fact.get("reference_format") in (calibrated_proxy_history.MODEL, mixture.PROTOCOL) else set())
    if fact.get("reference_format") == mixture.PROTOCOL:
        auxiliaries.update(fact["wrapper_digests"])
    if prepared.task["format"] == reward.GUARDED_EPOCH_TASK:
        auxiliaries.add(fact["observations_digest"])
    require(dynamics.isdisjoint(planned) and dynamics | planned == set(simulations)
            and set(private) == observed | auxiliaries and observed.isdisjoint(auxiliaries)
            and set(simulations).isdisjoint(private), "DECISION_ORIGINAL_ROLES")
    if prepared.task["format"] == reward.PROBABILITY_RANGE_TASK:
        from ..policy import probability_range_decisions
        if not probability_range_decisions.assessable(prepared):
            posterior = fact["posterior_finding"]
            _unresolved("The posterior bounds do not settle the adopted probability", posterior.get("diagnostic"))
        return
    if prepared.task["format"] == reward.THRESHOLD_PASSAGE_TASK:
        from ..policy import threshold_passage_decisions
        if not threshold_passage_decisions.assessable(prepared):
            _unresolved("The fitted trajectories do not settle the adopted threshold passage",
                        fact["calibrated_finding"].get("diagnostic"))
        return
    if prepared.task["format"] == reward.GUARDED_RESPONSE_TASK:
        from ..policy import guarded_response_decisions
        if not guarded_response_decisions.assessable(prepared):
            _unresolved("The fitted terminal enclosure does not settle membership in the adopted acceptable regions",
                        fact["calibrated_finding"].get("diagnostic"))
        return
    if prepared.task["format"] == reward.GUARDED_EPOCH_TASK:
        from ..policy import guarded_epoch_decisions
        if not guarded_epoch_decisions.assessable(prepared):
            _unresolved("The joint fitted enclosure does not settle the adopted classification",
                        fact["calibrated_finding"].get("diagnostic"))
        return
    if prepared.task["format"] == reward.COUPLED_CONFLICT_TASK:
        from ..policy import reading_conflict_decisions

        if not reading_conflict_decisions.assessable(prepared):
            diagnostic = fact.get("diagnostic")
            if diagnostic:
                raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic.get("path", ""))
            raise VerificationError("UNRESOLVED_OBLIGATION", "The cited reading set has no settled physical verdict")
    elif prepared.task["format"] in reward.BOUNDED_ESTIMATES:
        profile = reward.BOUNDED_ESTIMATES[prepared.task["format"]]
        if not profile.assessable(prepared.task, fact["calibrated_finding"]):
            _unresolved("Estimate utility requires inhabited, exact prior and fitted ranges", fact.get("diagnostic"))
    elif fact.get("result_kind", "exact-attainable-set") != "exact-attainable-set":
        _unresolved("This decision protocol requires attainable targets", fact.get("diagnostic"))


def _unresolved(reason, diagnostic):
    if diagnostic and diagnostic["code"] in RESOURCE_CODES:
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic.get("path", ""))
    if diagnostic:
        raise VerificationError("UNRESOLVED_OBLIGATION", f"{reason} ({diagnostic['code']}, {diagnostic['message']})",
                                diagnostic.get("path", ""))
    raise VerificationError("UNRESOLVED_OBLIGATION", reason)


def assessed_score(answer, prepared):
    result = reward.score_prepared(answer, prepared)
    if result["status"] == "UNASSESSABLE":
        _unresolved(result["criterion"], result.get("witness_diagnostic") or result.get("diagnostic"))
    return result


def _check_aliases(pins, files):
    require(all(raw_digest(canonical(decode(files[key], reward.LIMITS), reward.LIMITS)) == content
                for key, content in pins.items()), "PROMOTION_IDENTIFICATION_CONTENT_CUSTODY")


def private_identities(rows):
    return {pin for row in rows for pin in (row["family"], *row["protected_json"], *row["protected_json"].values())}


def opened_case(row, files, *, reserved=None):
    private = row["protected_json"]
    public = simulation_pins(row)
    _check_aliases(private, files)
    _check_aliases(public, files)
    evidence = private.keys() - {row["reference"], row.get("input")}
    refs = {k: files[k] for k in (row["reference"], *evidence, *public)}
    prepared = reward.prepare(files[row["task"]], refs)
    require(prepared.task["reference_digest"] == row["reference"], "PROMOTION_IDENTIFICATION_REFERENCE")
    _original_roles(prepared, public, evidence)
    if prepared.fact.get("reference_format") in (calibrated_proxy_history.MODEL, mixture.PROTOCOL,
                                                 finite_world_measurements.STAGED_CONTINUOUS_FORMAT):
        def document(key):
            return decode(refs[key], reward.LIMITS)
        authorities = simulation_dependencies(document(row["reference"]), public, document)
        require(authorities.isdisjoint(private_identities([row]) if reserved is None else reserved),
                "DECISION_SIMULATION_SEALED_MATERIAL")
    return prepared, refs


def _model_identities(value):
    # Digest-shaped scientific state, support and nuisance *names* can also name
    # artifacts. Do not let them evade the same rule applied to their values.
    if type(value) is dict:
        for k, v in value.items():
            if reward._RE.fullmatch(k):
                yield k
            yield from _model_identities(v)
    elif type(value) is list:
        for v in value:
            yield from _model_identities(v)
    elif type(value) is str and reward._RE.fullmatch(value):
        yield value


def simulation_dependencies(ref, simulations, read):
    pins = set(simulations) | set(simulations.values())
    for key in simulations:
        pins.update(_model_identities(read(key)))
    if ref.get("format") in (calibrated_proxy_history.MODEL, mixture.PROTOCOL):
        # The wrapper selects protected model and calibration documents. Their
        # digests are evidence commitments; the public law uses the bound probes.
        ref = read(ref["physical_model"])
    pins.update(_model_identities(ref["probes"]))
    for channel in ref["channels"].values():
        # The measured original belongs to the sealed family. Its clock and
        # geometry are scientific authorities, not interchangeable evidence.
        observation = read(channel["source"])
        pins.update(_model_identities({k: observation[k] for k in ("time_datum", "support", "context", "unit") if k in observation}))
    return pins


def reported_simulations(p, report):
    def document(key):
        return decode(bytes.fromhex("".join(report["observed_originals"][key])), reward.LIMITS)
    pins = set()
    for row in p.get("decision_scoring", {}).get("cases", []):
        simulations = simulation_pins(row)
        if simulations:
            pins.update(simulation_dependencies(document(row["reference"]), simulations, document))
    return pins


def check_report_material(con, p, report, *, remember):
    sealed_observations.check_simulation_public(con, reported_simulations(p, report), remember=remember)


def check_proof_material(con, p, report, installation):
    """Commit public simulation custody before an eligible kernel can write persistent artifacts."""
    from ..core.lean_bridge import LeanInstallation

    persistent = isinstance(installation, LeanInstallation) and installation.artifact_directory is not None
    if persistent:
        env = installation.proof_environment.identity
        persistent = all(p[policy]["environment"] == env for policy in ("forward_proof", "frame_proof") if policy in p)
    check_report_material(con, p, report, remember=persistent)


def source_dependencies(prepared, refs):
    # Reference sources (including model assumptions); simulated cases additionally use the
    # clocks, support identities and contextual charts carried inside each consumed original.
    keys = refs if "simulation_digests" in prepared.fact else (prepared.task["reference_digest"],)
    pins = {pin for key in keys for pin in reward._declared_sources(decode(refs[key], reward.LIMITS))}
    if prepared.task["format"] == reward.PROBABILITY_RANGE_TASK:
        full = prepared.fact["posterior_finding"]
        pins.update(calibration_probability_cases.derived_dependencies(full))
        pins.add(raw_digest(canonical(full)))
    for stages in prepared.fact.get("calibrated_finding", {}).get("calibration_chains", {}).values():
        pins.update(stages)
    if prepared.task["format"] == reward.COUPLED_REFINEMENT_TASK:
        from .forward_proof import refinement_meshes
        for mesh in refinement_meshes(prepared.fact["calibrated_finding"]).values():
            pins.update(mesh[k] for k in ("source", "request", "finding"))
    elif prepared.task["format"] in reward.HORIZON_MEAN_TASKS:
        from .forward_proof import horizon_mean_fit
        child = horizon_mean_fit(prepared.fact["calibrated_finding"])
        pins.update(child[k] for k in ("source", "request", "finding"))
    elif prepared.task["format"] == reward.THRESHOLD_PASSAGE_TASK:
        from .forward_proof import passage_fit
        full = prepared.fact["calibrated_finding"]
        child = passage_fit(full)
        pins.update(child[k] for k in ("source", "request", "finding"))
        pins.update((full["request_sha256"], raw_digest(canonical(full))))
    elif prepared.task["format"] in (reward.GUARDED_RESPONSE_TASK, reward.GUARDED_EPOCH_TASK):
        from .forward_proof import guarded_epoch_lineage, guarded_response_lineage
        full = prepared.fact["calibrated_finding"]
        lineage = guarded_epoch_lineage if prepared.task["format"] == reward.GUARDED_EPOCH_TASK else guarded_response_lineage
        for derived in lineage(full).values():
            pins.update(derived[k] for k in ("source", "request", "finding"))
        pins.update((full["request_sha256"], raw_digest(canonical(full))))
    return pins


def transfer_measurements(prepared, refs):
    """Return the original readings eligible to establish this decision's registered transfer site."""
    if prepared.task["format"] == reward.PROBABILITY_RANGE_TASK:
        full = prepared.fact["posterior_finding"]
        return [report["source"] for name, report in sorted(full["common_measurements"].items())
                if name not in full["withheld_channels"]]
    if prepared.task["format"] == reward.COUPLED_CONFLICT_TASK:
        model = decode(refs[prepared.fact["physical_model"]], reward.LIMITS)
        return [model["channels"][name]["source"] for name in prepared.fact["reading_conflict_query"]["readings"]]
    return prepared.fact["measurement_digests"]


def _labels(items):
    return type(items) is list and 0 < len(items) <= 64 and all(reward._text(x) for x in items) and len(set(items)) == len(items)


def validate(p):
    plan = p["decision_scoring"]
    code = "PROMOTION_IDENTIFICATION_DESIGN"
    require("confirmation" in p and type(plan) is dict and plan.get("rule") in (EXTERNAL, TREE), code)
    tree = plan["rule"] == TREE
    keys = {"rule", "minimum_informative_success_fraction", "cases"}
    require(set(plan) == (keys | {"features", "choices"} if tree else keys) and
            0 < rational(plan["minimum_informative_success_fraction"], 128) <= 1 and
            type(plan["cases"]) is list and len(plan["cases"]) == len(p["cases"]), code)
    if tree:
        require(_labels(plan["features"]) and _labels(plan["choices"]) and len(plan["choices"]) >= 2, code)
    public = {p["baseline"], p["candidate"]}
    reserved, models = set(), {}
    for case, row, hold in zip(p["cases"], plan["cases"], p["confirmation"]["cases"], strict=True):
        keys = {"case", "family", "task", "reference", "protected_json"}
        keys.update(("input",) if tree else ("baseline_answer", "candidate_answer"))
        require(type(row) is dict and set(row) - {"simulation_originals"} == keys and
                row["case"] == case and row["reference"] == hold["source"], code)
        for key in keys - {"case", "protected_json"}:
            reward._digest(row[key])
        pins = row["protected_json"]
        # The original protocol and physical model can register 64 wrappers,
        # each with a calibration for each of the 64 protected readings.
        capacity = 2 + 64 + 64 + 64 * 64 if "simulation_originals" in row else 130
        require(type(pins) is dict and 2 + int(tree) <= len(pins) <= capacity + int(tree) and row["reference"] in pins, code)
        for raw, content in pins.items():
            reward._digest(raw)
            reward._digest(content)
        if tree:
            require(row["input"] in pins and row["input"] != row["reference"], "PROMOTION_IDENTIFICATION_INPUT_CUSTODY")
        ids = set(pins) | set(pins.values())
        require(len(set(pins.values())) == len(pins) and not reserved.intersection(ids), "PROMOTION_IDENTIFICATION_REUSE")
        reserved.update(ids | {row["family"]})
        for raw, content in simulation_pins(row).items():
            require(models.setdefault(raw, content) == content, "DECISION_SIMULATION_INVENTORY")
            public.update((raw, content))
        public.update(row[k] for k in (("task",) if tree else ("task", "baseline_answer", "candidate_answer")))
    require(public.isdisjoint(reserved), "PROMOTION_IDENTIFICATION_REUSE")


def dependencies(p):
    plan = p["decision_scoring"]
    ids = {p["baseline"], p["candidate"]}
    if "frame_proof" in p:
        ids.add(p["frame_proof"]["environment"])
        if "draw_recorder" in p["frame_proof"]:
            ids.add(p["frame_proof"]["draw_recorder"]["source"])
    if "forward_proof" in p:
        ids.add(p["forward_proof"]["environment"])
    if "decision_frame_source" in p:
        source = p["decision_frame_source"]
        ids.update((source["sha256"], *source["modules"]))
    if "decision_harnesses" in p:
        ids.update(p["decision_harnesses"][k] for k in decision_harness.HARNESS_NAMES)
    design = p.get("decision_transfer", {})
    ids.update(design.get("case_conditions", {}).values())
    for axis in design.get("axes", {}).values():
        if axis["kind"] == "quantity" and axis["unit"]["type"]["kind"] == "point":
            ids.add(axis["unit"]["type"]["origin"])
    for row in plan["cases"]:
        models = simulation_pins(row)
        ids.update((*models, *models.values()))
        ids.update((row["family"], row["task"], *row["protected_json"], *row["protected_json"].values()))
        ids.update((row["input"],) if plan["rule"] == TREE else (row["baseline_answer"], row["candidate_answer"]))
    return ids


def check_custody(con, p, proofs):
    all_aliases = set()
    for row, proof in zip(p["decision_scoring"]["cases"], proofs, strict=True):
        require(row["family"] == proof["family"] and row["protected_json"].keys() <= set(proof["family_sources"]),
                "PROMOTION_IDENTIFICATION_CUSTODY")
        saved = con.execute("SELECT declaration FROM lineage_holdouts WHERE holdout=?", (proof["holdout"],)).fetchone()
        require(saved is not None, "PROMOTION_IDENTIFICATION_CUSTODY")
        aliases = decode(saved[0]).get("canonical_json", {})
        require(row["protected_json"].items() <= aliases.items(), "PROMOTION_IDENTIFICATION_CONTENT_CUSTODY")
        all_aliases.update(aliases.values())
    # Also check reservations outside this comparison: another study may own a byte or
    # canonical alias that this protocol calls public (including an unopened frame member).
    public = {pin for row in p["decision_scoring"]["cases"] for pair in simulation_pins(row).items() for pin in pair}
    sealed_observations.check_simulation_public(con, public)
    return all_aliases


def _tree(raw, plan):
    model = decode(raw, reward.LIMITS)
    code = "PROMOTION_IDENTIFICATION_TREE"
    require(type(model) is dict and set(model) == {"format", "features", "choices", "root"} and
            model["format"] == CHECKPOINT and model["features"] == plan["features"] and model["choices"] == plan["choices"], code)
    nodes = [model["root"]]
    while nodes:
        node = nodes.pop()
        require(type(node) is dict, code)
        if "choice" in node:
            require(set(node) == {"choice", "confidence"} and node["choice"] in plan["choices"] and
                    0 <= rational(node["confidence"], 128) <= 1, code)
        else:
            require(set(node) == {"feature", "threshold", "at_most", "above"} and node["feature"] in plan["features"], code)
            rational(node["threshold"], 256)
            nodes.extend((node["at_most"], node["above"]))
    return model["root"]


def _input(raw, row, plan):
    data = decode(raw, reward.LIMITS)
    code = "PROMOTION_IDENTIFICATION_INPUT"
    require(type(data) is dict and set(data) == {"format", "case", "task", "features", "choices"} and
            (data["format"], data["case"], data["task"]) == (INPUT, row["case"], row["task"]) and
            type(data["features"]) is dict and data["features"].keys() == set(plan["features"]) and
            type(data["choices"]) is dict and data["choices"].keys() == set(plan["choices"]) and
            all(type(a) is dict for a in data["choices"].values()), code)
    return {k: rational(v, 256) for k, v in data["features"].items()}, data["choices"]


def _predict(root, inputs):
    features, choices = inputs
    node = root
    while "choice" not in node:
        node = node["at_most"] if features[node["feature"]] <= rational(node["threshold"], 256) else node["above"]
    return choices[node["choice"]], rational(node["confidence"], 128)


def _submitted(raw, p, row, arm):
    submission = decode(raw, reward.LIMITS)
    expected = {"format": ANSWER, "checkpoint": p[arm], "case": row["case"], "task": row["task"],
                **{k: p[k] for k in ("suite_digest", "harness_digest", "inference_budget", "tool_budget")}}
    code = "PROMOTION_IDENTIFICATION_ANSWER_BINDING"
    require(type(submission) is dict and set(submission) == {*expected, "answer", "confidence"} and
            canonical({k: submission[k] for k in expected}) == canonical(expected), code)
    confidence = rational(submission["confidence"], 128)
    require(0 <= confidence <= 1, code)
    return submission["answer"], confidence


def _score_arm(case, arm, prediction, task_pin, prepared, scale):
    answer, confidence = prediction
    wire = canonical({"format": reward.ANSWER, "task_digest": task_pin, "answer": answer})
    result = assessed_score(wire, prepared)
    ok = result["criterion_satisfied"]
    case[arm] = {"answer": answer, "confidence": format_q(confidence), "criterion_satisfied": ok,
                 "criterion": result["criterion"], "task_utility": result["utility"]}
    case[arm + "_utility"] = format_q(rational(result["utility"]) / scale)
    case[arm + "_uncertainty_loss"] = format_q((confidence - int(ok))**2)


def _summary(cases, plan):
    informative = [row for row in cases if row["informative_opportunity"]]
    successes = sum(row["candidate"]["criterion_satisfied"] and row["candidate"]["answer"]["action"] != "abstain"
                    and rational(row["candidate_utility"], 2048) > 0 for row in informative)
    fraction = Fraction(successes, len(informative)) if informative else None
    candidate = decision_transfer._mean([rational(r["candidate_utility"], 2048) for r in cases])
    blanket = decision_transfer._mean([rational(r["always_abstain_utility"], 2048) for r in cases])
    return {"cases": cases, "informative_opportunities": len(informative), "candidate_informative_successes": successes,
            "informative_success_fraction": None if fraction is None else format_q(fraction),
            "meets_informative_fraction": fraction is not None and fraction >= rational(plan["minimum_informative_success_fraction"]),
            "candidate_mean_utility": format_q(candidate), "always_abstain_mean_utility": format_q(blanket),
            "beats_always_abstain": candidate > blanket}


def score_originals(p, files, *, full_protocol=None):
    plan = p["decision_scoring"]
    tree = plan["rule"] == TREE
    arms = ("baseline", "candidate")
    needed = {p[a] for a in arms} if tree else set()
    spec = p.get("decision_harnesses")
    if spec is not None:
        needed.update(spec[k] for k in decision_harness.HARNESS_NAMES)
    for row in plan["cases"]:
        needed.update((row["task"], *row["protected_json"], *simulation_pins(row)))
        if not tree:
            needed.update((row["baseline_answer"], row["candidate_answer"]))
    require(type(files) is dict and files.keys() == needed and all(type(v) is bytes and 0 < len(v) <= 524288
            and raw_digest(v) == k for k, v in files.items()) and sum(map(len, files.values())) <= 3_000_000,
            "PROMOTION_IDENTIFICATION_ORIGINALS")
    trees = {arm: _tree(files[p[arm]], plan) for arm in arms} if tree else {}
    cases, dependencies = [], {spec[k] for k in decision_harness.HARNESS_NAMES} if spec else set()
    design = p.get("decision_transfer")
    bins = decision_transfer.physical_bins(design) if design else {}
    levels = {c: cell["levels"] for cell in design["cells"] for c in cell["cases"]} if design else {}
    transforms = decision_harness.load(spec, plan["features"], files) if spec else None
    alternate_cases = []
    reserved = private_identities((full_protocol or p)["decision_scoring"]["cases"])
    for row in plan["cases"]:
        prepared, refs = opened_case(row, files, reserved=reserved)
        if prepared.task["format"] == reward.GUARDED_EPOCH_TASK:
            from .forward_proof import DECISION_RULE
            require((full_protocol or p).get("forward_proof", {}).get("rule") == DECISION_RULE,
                    "FORWARD_CASE_DECISION_RULE")
        fact, rewards = prepared.fact, prepared.rewards
        dependencies.update(source_dependencies(prepared, refs))
        scale = max(rewards.values())
        require(scale > 0, "PROMOTION_IDENTIFICATION_ZERO_REWARDS")
        informative, abstain = reward.controls(prepared)
        inputs = _input(files[row["input"]], row, plan) if tree else None
        case = {"case": row["case"], "family": row["family"], "task": row["task"], "reference": row["reference"],
                "measurement_digests": fact["measurement_digests"], "informative_opportunity": informative,
                "always_abstain_utility": format_q(abstain / scale)}
        if prepared.task["format"] in (*reward.CLASSIFICATIONS, *reward.BOUNDED_ESTIMATES):
            case["task_format"] = prepared.task["format"]
            if prepared.task["format"] in reward.BOUNDED_ESTIMATES:
                inhabited, possible = fact["retained_worlds"], fact["possibly_retained_worlds"]
                case.update(inhabited_worlds=inhabited, possibly_retained_worlds=possible)
                if inhabited == possible:
                    case["retained_worlds"] = inhabited
        else:
            case["retained_worlds"] = fact["retained_worlds"]
        case.update(reward.projection_finding(fact))
        if "prior_feasible_point" in fact:
            case.update({k: fact[k] for k in ("reference_format", "prior_feasible_point", "measurement_witnesses")})
        if design:
            case["measured_site"] = decision_transfer.measured_site(design, row["case"], levels[row["case"]],
                                                                   transfer_measurements(prepared, refs), refs, bins=bins)
        if transforms:
            alternate = {k: case[k] for k in ("case", "family", "informative_opportunity", "always_abstain_utility")}
            for harness, result_case in (("reference", case), ("alternate", alternate)):
                transformed = decision_harness.apply(transforms[harness], inputs)
                if harness == "alternate":
                    alternate["changed_features"] = [name for name in plan["features"] if transformed[0][name] != inputs[0][name]]
                for arm in arms:
                    _score_arm(result_case, arm, _predict(trees[arm], transformed), row["task"], prepared, scale)
            alternate_cases.append(alternate)
        else:
            for arm in arms:
                prediction = (_predict(trees[arm], inputs) if tree else _submitted(files[row[arm + "_answer"]], p, row, arm))
                _score_arm(case, arm, prediction, row["task"], prepared, scale)
        cases.append(case)
    if design and "case_conditions" in design:
        from . import decision_campaign
        decision_campaign.check_opened_conditions(p, files)
    comparison = _summary(cases, plan)
    if transforms:
        comparison["factorial_harnesses"] = decision_harness.assess(p, comparison, _summary(alternate_cases, plan), full_protocol=full_protocol)
    return {**comparison, "source_dependencies": sorted(dependencies),
            "uncertainty_loss": "Brier loss for whether the submitted answer satisfies the model-conditional criterion",
            "checkpoint_inference_independently_executed": tree, "population_generalization_established": False,
            "empirical_truth_established": False}
