"""Score a registered probability against physically attainable posteriors for a joint prior family."""
from ..core.budget import Budget
from ..core.codec import canonical, raw_digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..evidence import calibrated_originals, calibrated_proxy_history, calibration_mixture_attainment as attainment
from ..evidence import calibration_chronology_attainment as chronology_range, calibration_chronology_posterior as chronology
from ..evidence import calibration_chronology_refinement as refinement
from ..evidence import calibration_mixture_posterior as mixture, finite_world_measurements as model, measurement_context
from ..numerics import coupled_history as solver, proxy_calibration
from ..numerics.closed_intervals import endpoint
from ..numerics.rational import rational


TASK = "scicert-identification-decision-task/8"
KIND = "classify-attainable-probability"
STATUSES = ("attainable", "excluded", "undefined")
REQUEST_RESULTS = {mixture.RANGE_REQUEST: mixture.RANGE_RESULT, mixture.CHRONOLOGY_REQUEST: mixture.CHRONOLOGY_RESULT,
                   refinement.REQUEST: refinement.RESULT}
_BINDING = "IDENTIFICATION_REWARD_PROBABILITY_BINDING"


def request(task):
    """Return the adopted scientific request with its complete prior family and selector."""
    from . import identification_reward as reward

    reward._fields(task, ("format", "task_id", "kind", "reference_digest", "target_id", "posterior_request",
                          "probability", "rewards"), "IDENTIFICATION_REWARD_TASK_FIELDS")
    require(task["format"] == TASK and task["kind"] == KIND and reward._text(task["task_id"])
            and reward._text(task["target_id"]), "IDENTIFICATION_REWARD_TASK_BINDING")
    reward._digest(task["reference_digest"])
    reward._fields(task["rewards"], ("classify",), "IDENTIFICATION_REWARD_UTILITY")
    require(rational(task["rewards"]["classify"], 128) >= 0, "IDENTIFICATION_REWARD_UTILITY")
    require(0 <= rational(task["probability"], 256) <= 1, "IDENTIFICATION_REWARD_PROBABILITY")
    q = task["posterior_request"]
    require(type(q) is dict and type(q.get("format")) is str and q["format"] in REQUEST_RESULTS, _BINDING)
    dated = q["format"] != mixture.RANGE_REQUEST
    refined = q["format"] == refinement.REQUEST
    fields = {"format", "protocol_digest", "target_id", "law", "joint_priors", "event",
              "withheld_channels", "prior_family", "probability_range_query"}
    fields |= {"coarse_steps", "fine_steps"} if refined else {"steps"}
    if dated:
        fields |= {"chronology"} | (q.keys() & {"future_reading", chronology.ORDER_QUERY})
    model._fields(q, fields)
    require(q["protocol_digest"] == task["reference_digest"] and q["target_id"] == task["target_id"]
            and q["prior_family"] == mixture.PRIOR_FAMILY and q["law"] == (chronology.LAW if dated else mixture.LAW),
            _BINDING)
    if refined:
        refinement.step_counts(q)
    else:
        require(type(q["steps"]) is int and 1 <= q["steps"] <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    model._fields(q["event"], ("lower", "upper"))
    model._interval([q["event"]["lower"], q["event"]["upper"]])
    withheld = q["withheld_channels"]
    require(type(withheld) is list and len(withheld) <= 64 and all(map(model._name, withheld))
            and len(withheld) == len(set(withheld)), "PHYSICAL_POSTERIOR_WITHHELD_CHANNELS")
    model._inventory(q["joint_priors"], 1)
    if dated:
        spec = q["chronology"]
        model._fields(spec, ("first", "second", "windows"))
        model._inventory(spec["windows"], 1)
        for interval in spec["windows"].values():
            model._interval(interval)
        require(chronology.ORDER_QUERY not in q or q[chronology.ORDER_QUERY] is True, _BINDING)
        chronology_range.read_query(q)
    else:
        attainment.read_query(q)
    return canonical(q, reward.LIMITS)


def _originals(task, raw, references):
    """Bind the complete custody roster even when a fit stops at its first unresolved law."""
    from . import identification_reward as reward

    require(type(references) is dict and len(references) <= 2 + 3 * 64 + 64 * 64
            and all(type(v) is bytes and len(v) <= reward.LIMITS.bytes for v in references.values())
            and sum(map(len, references.values())) <= 8_000_000, "IDENTIFICATION_REWARD_REFERENCE_BUDGET")
    reader = calibrated_originals.Originals(references, raw, Budget(), diagnostic="IDENTIFICATION_REWARD")
    q = task["posterior_request"]
    protocol = reader.adopt(task["reference_digest"], "protocol")
    model._fields(protocol, ("format", "target_id", "physical_model", "calibrations"))
    require(protocol["format"] == mixture.PROTOCOL and protocol["target_id"] == task["target_id"], _BINDING)
    labels, physical_pin = protocol["calibrations"], protocol["physical_model"]
    model._inventory(labels, 2)
    ref = reader.adopt(physical_pin, "physical-model")
    require(type(ref) is dict and ref.get("format") == model.CONTINUOUS_FORMAT
            and ref.get("target_id") == task["target_id"] and model._name(ref.get("model_id")), _BINDING)
    model._inventory(ref.get("channels"), 1)
    model._inventory(ref.get("worlds"), 2)
    require(set(q["withheld_channels"]) <= ref["channels"].keys(), "PHYSICAL_POSTERIOR_WITHHELD_CHANNELS")
    worlds, readings, curves = {}, set(), set()
    for name, row in ref["worlds"].items():
        model._fields(row, ("dynamics",))
        law = reader.adopt(row["dynamics"], "dynamics")
        require(type(law) is dict and law.get("format") in solver.FORMATS, _BINDING)
        worlds[name] = row["dynamics"]
    for channel in ref["channels"].values():
        model._fields(channel, ("quantity", "support", "unit", "source"))
        doc = reader.adopt(channel["source"], "reading")
        require(type(doc) is dict and doc.get("format") == measurement_context.DATED_CHANNEL_FORMAT, _BINDING)
        readings.add(channel["source"])
    require(len(readings) == len(ref["channels"]), "IDENTIFICATION_REWARD_REUSED_REFERENCE")
    for pin in labels.values():
        wrapper = reader.adopt(pin, "wrapper")
        model._fields(wrapper, ("format", "physical_model", "calibrations"))
        sensors = wrapper["calibrations"]
        require(wrapper["format"] == calibrated_proxy_history.MODEL and wrapper["physical_model"] == physical_pin
                and type(sensors) is dict and sensors.keys() == ref["channels"].keys(), _BINDING)
        for curve in sensors.values():
            doc = reader.adopt(curve, "calibration")
            require(type(doc) is dict and doc.get("format") in proxy_calibration.FORMATS, _BINDING)
            curves.add(curve)
    require(len({reader.aliases[pin] for pin in labels.values()}) == len(labels), "CALIBRATION_MIXTURE_DISTINCT_WRAPPERS")
    require(reader.opened.keys() == references.keys(), "IDENTIFICATION_REWARD_UNEXPECTED_REFERENCE")
    query = q["probability_range_query"]
    require(("calibration" not in query or query["calibration"] in labels) and
            ("world" not in query or query["world"] in worlds), "CALIBRATION_MIXTURE_RANGE_ROSTER")
    if q["format"] != mixture.RANGE_REQUEST:
        spec = q["chronology"]
        chronology_range.check_roster(query, {"calibrations": labels, "worlds": worlds, "chronology_modes": spec["windows"]})
        chronology._read_priors(q["joint_priors"], labels, worlds, spec["windows"], reader.budget)
    fact = {"reference": task["reference_digest"], "reference_format": mixture.PROTOCOL, "physical_model": physical_pin,
            "wrapper_digests": sorted(labels.values()), "calibration_digests": sorted(curves),
            "measurement_digests": sorted(readings), "simulation_digests": sorted(set(worlds.values())),
            "study_sampling": "supplied-measurements", "model_identity": ref["model_id"]}
    return fact, labels, worlds


def _chronology_bracket(query, finding, generators, posteriors, q):
    require(finding.get("chronology") == q["chronology"] and finding.get("chronology_modes") == q["chronology"]["windows"]
            and finding.get(chronology.ORDER_QUERY) == q.get(chronology.ORDER_QUERY), _BINDING)
    field, _ = chronology_range.QUANTITIES[query["quantity"]]
    lower, upper, positive = [], [], []
    for name, row in sorted(generators.items()):
        if row["status"] == "ZERO_EVIDENCE":
            require(row.get(field) is None, _BINDING)
            continue
        band = chronology_range.selected(row, query)
        require(type(band) is list and len(band) == 2 and 0 <= endpoint(band[0]) <= endpoint(band[1]) <= 1, _BINDING)
        lower.append(band[0])
        upper.append(band[1])
        if row["status"] == "BOUNDED":
            require(band == chronology_range.selected(posteriors[name], query), _BINDING)
            positive.append((name, band))
    hull = [min(lower, key=endpoint), max(upper, key=endpoint)] if lower else None
    published = (chronology_range.selected(finding, query, prefix="family_") if positive else finding["family_" + field])
    require(published == (hull if positive else None), _BINDING)
    return attainment.bracket(hull, positive, Budget())


def _bind_meshes(q, finding):
    from . import identification_reward as reward

    meshes = finding.get("mesh_inputs")
    adopted = refinement.requests(finding, q, Budget(reward.LIMITS))
    require(finding.get("method") == refinement.METHOD and type(meshes) is dict and meshes.keys() == adopted.keys(), _BINDING)
    for phase, child in adopted.items():
        row = meshes[phase]
        require(type(row) is dict and row.get("status") == "OPEN" and row.get("steps") == q[f"{phase}_steps"]
                and row.get("request_sha256") == raw_digest(child), _BINDING)
        reward._digest(row.get("finding_sha256"))


def _verdict(task, finding, raw):
    q = task["posterior_request"]
    query = q["probability_range_query"]
    dated = q["format"] != mixture.RANGE_REQUEST
    require(type(finding) is dict and finding.get("format") == REQUEST_RESULTS[q["format"]]
            and finding.get("request_sha256") == raw_digest(raw) and finding.get("probability_range_query") == query
            and all(finding.get(k) == q[k] for k in ("protocol_digest", "target_id", "law", "prior_family")), _BINDING)
    status, bracket = finding.get("probability_range_status"), finding.get("probability_range")
    if "diagnostic" in finding:
        d = finding["diagnostic"]
        resource, unresolved = ("unresolved", "unresolved") if dated else ("resource-unresolved", "positivity-unresolved")
        require(type(d) is dict and type(d.get("code")) is str and finding.get("result_kind") == "unresolved"
                and ((d["code"] in RESOURCE_CODES and finding.get("status") == "RESOURCE_LIMIT" and status == resource)
                     or (d["code"] == "UNRESOLVED_OBLIGATION" and finding.get("status") == "OPEN" and status == unresolved))
                and bracket == {"attainable_lower_bound": [], "attainable_upper_bound": None, "exact": False}, _BINDING)
        return None
    generators, posteriors = finding.get("family_generators"), finding.get("posteriors")
    if q["format"] == refinement.REQUEST:
        _bind_meshes(q, finding)
    else:
        require(finding.get("steps") == q["steps"], _BINDING)
    require(finding.get("status") == "OPEN" and all(finding.get(k) == q[k] for k in ("withheld_channels", "event"))
            and type(generators) is dict and type(posteriors) is dict
            and generators.keys() == posteriors.keys() == q["joint_priors"].keys(), _BINDING)
    statuses = set()
    for name, row in generators.items():
        original = posteriors[name]
        require(type(original) is dict and original.get("prior") == q["joint_priors"][name] and type(row) is dict
                and row.get("evidence") == original.get("evidence") and type(row.get("evidence")) is list
                and len(row["evidence"]) == 2, _BINDING)
        low, high = map(endpoint, row["evidence"])
        require(0 <= low <= high, _BINDING)
        observed = "BOUNDED" if low > 0 else "ZERO_EVIDENCE" if high == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
        require(row.get("status") == original.get("status") == observed, _BINDING)
        statuses.add(observed)
    zero = statuses == {"ZERO_EVIDENCE"}
    require(zero == (finding.get("family_status") == "zero-evidence"), _BINDING)
    try:
        expected, ranges, witnesses = (_chronology_bracket(query, finding, generators, posteriors, q) if dated
                                       else attainment._range(query, finding, Budget()))
    except (KeyError, TypeError, ValueError) as error:
        raise VerificationError(_BINDING) from error
    require(status == expected and bracket == ranges and finding.get("probability_range_witnesses") == witnesses, _BINDING)
    if zero:
        return "undefined"
    if "BOUNDED" not in statuses:
        return None
    probability = rational(task["probability"], 256)
    [(lo, hi)] = ranges["attainable_upper_bound"]
    lower, upper = endpoint(lo), endpoint(hi)
    require(0 <= lower <= upper <= 1, _BINDING)
    if probability < lower or upper < probability:
        return "excluded"
    if any(endpoint(a) <= probability <= endpoint(b) for a, b in ranges["attainable_lower_bound"]):
        return "attainable"
    return None


def verdict(task, finding):
    """Classify the adopted rational using the original result and positive-evidence prior witnesses."""
    return _verdict(task, finding, request(task))


def prepare(original, task, references):
    from . import identification_reward as reward

    raw = request(task)
    fact, labels, worlds = _originals(task, raw, references)
    value = {"protocol_digest": task["reference_digest"], "target_id": task["target_id"]}
    finding = mixture.evaluate_source(value, references, raw)
    if "diagnostic" in finding:
        require(type(finding.get("originals")) is list and set(finding["originals"]) <= references.keys(), _BINDING)
        fact["diagnostic"] = finding["diagnostic"]
    else:
        require(finding.get("originals") == sorted(references) and finding.get("physical_model") == fact["physical_model"]
                and finding.get("calibrations") == labels and finding.get("worlds") == worlds, _BINDING)
    status = _verdict(task, finding, raw)
    fact.update(posterior_finding=finding, probability=task["probability"], probability_status=status or "unresolved",
                probability_range_query=finding["probability_range_query"], status=finding["probability_range_status"],
                result_kind=finding["result_kind"])
    worlds = {name: {"world_id": name, "dynamics": law} for name, law in worlds.items()}
    rewards = {"classify": rational(task["rewards"]["classify"], 128)}
    return reward.PreparedDecision(raw_digest(original), task, fact, worlds, rewards, None, None, None, None)


def assessable(prepared):
    if prepared.task["format"] != TASK:
        return False
    fact = prepared.fact
    known = verdict(prepared.task, fact["posterior_finding"])
    require(fact.get("probability_status") == (known or "unresolved")
            and fact.get("probability_range_query") == prepared.task["posterior_request"]["probability_range_query"]
            and fact.get("probability") == prepared.task["probability"], _BINDING)
    return known is not None


def score(action, prepared):
    from . import reading_conflict_decisions as conflict

    mode = action.get("action")
    if mode == "classify":
        submitted = conflict.classification(action)
    else:
        conflict._other_action(action)
        submitted = None
    known = prepared.fact["probability_status"]
    if known == "unresolved":
        return False, mode, "the registered posterior range leaves the adopted probability unsettled"
    return submitted == known, mode, "the decision classifies the adopted probability for the registered joint prior family"
