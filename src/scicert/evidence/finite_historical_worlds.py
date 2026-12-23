"""Check historical claims on one original finite world class."""

from collections.abc import Mapping
from graphlib import CycleError, TopologicalSorter

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q, rational
from ..policy.compatibility import uniform_linear_world
from .finite_target_map import read_finite_predicate
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

REQUEST = "scicert-finite-historical-world-request/1"
JOINT_REQUEST = "scicert-finite-historical-world-request/2"
JOINT_RESULT = "scicert-finite-historical-world-result/2"
JOINT_BAND = "scicert-finite-historical-joint-band/1"
CAUSAL_GRAPH = "scicert-finite-historical-causal-graph/1"
CAUSAL_TRANSPORT = "scicert-finite-historical-causal-transport/1"
ATTRIBUTION_PLAN = "scicert-finite-historical-mechanism-plan/1"
ATTRIBUTION_CHANGE = "scicert-finite-historical-mechanism-change/1"
STUDY = "scicert-finite-historical-study/1"
WORLD = "scicert-finite-historical-world/1"
PREMISE = "scicert-finite-historical-premise/1"
ORDER = "scicert-finite-historical-time-order/1"
READING = "scicert-finite-historical-reading/1"
OPERATOR = "scicert-finite-historical-reading-operator/1"
DESIGN = "scicert-finite-historical-intervention-design/1"
WARRANT = "scicert-finite-historical-intervention-warrant/1"
RESULT = "scicert-finite-historical-world-result/1"
_PREFIX = "FINITE_HISTORICAL_WORLD"
_FIT_ROLES = ("chronology", "physics", "observation", "sampling")
_CLAIMS = {
    "identified-set": ("values",),
    "temporal-precedence": (),
    "predictive-fit": (),
    "preferred-mechanism": ("mechanism",),
    "intervention-effect": ("mechanism", "design", "effect"),
    "mechanism-attribution": ("mechanism", "design", "effect", "plan", "change"),
}


def _number(value, budget):
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _label(value, code):
    require(type(value) is str and 0 < len(value) <= 160 and value == value.strip(), code)
    return value


def _record(ref, format_id, keys, original, budget, code):
    pin, raw = original(ref)
    value = fields(decode(raw, budget.limits), ("format", *keys), code)
    require(value["format"] == format_id, code)
    return pin, value


def _binding(value, expected, budget, code):
    require(canonical(value, budget.limits) == canonical(expected, budget.limits), code)


def _variable(value, coordinates, code):
    require(_label(value, code) in coordinates, code)
    return value


def _test(spec, coordinates, original, budget, code):
    fields(spec, ("variable", "predicate"), code)
    variable = _variable(spec["variable"], coordinates, code)
    _, raw = original(spec["predicate"])
    predicate = read_finite_predicate(decode(raw, budget.limits), budget)
    return lambda values: predicate(values[variable])


def _study(ref, original, opened, budget):
    code = _PREFIX + "_STUDY"
    _, study = _record(ref, STUDY, ("variables", "worlds", "premises", "target", "precedence", "predictive_fit"),
                       original, budget, code)
    variables = study["variables"]
    maximum = min(64, budget.limits.objects)
    require(type(variables) is dict and 0 < len(variables) <= maximum, code)
    coordinates = {_label(variable, code): original(index)[0] for variable, index in variables.items()}
    target = _variable(study["target"], coordinates, code)

    world_refs = study["worlds"]
    require(type(world_refs) is list and 0 < len(world_refs) <= maximum, code)
    worlds = {}
    for world_ref in world_refs:
        pin, world = _record(world_ref, WORLD, ("id", "mechanism", "values"), original, budget, code)
        name = _label(world["id"], code)
        require(name not in worlds, _PREFIX + "_ROSTER")
        values = fields(world["values"], coordinates, code)
        worlds[name] = {"sha256": pin, "mechanism": _label(world["mechanism"], code),
                        "values": {variable: _number(value, budget) for variable, value in values.items()}}

    fit = fields(study["premises"], _FIT_ROLES, code)
    tests, basis_refs, premise_pins = {}, {}, {}
    for role, premise_ref in (*fit.items(), ("predictive-fit", study["predictive_fit"])):
        pin, premise = _record(premise_ref, PREMISE, ("role", "basis", "test"), original, budget, code)
        require(premise["role"] == role, _PREFIX + "_PREMISE")
        tests[role] = _test(premise["test"], coordinates, original, budget, code)
        basis_refs[role] = premise["basis"]
        premise_pins[role] = pin

    _, order = _record(study["precedence"], ORDER, ("before", "after", "clock"), original, budget, code)
    before, after = (_variable(order[side], coordinates, code) for side in ("before", "after"))
    clock, _ = original(order["clock"])
    require(before != after and coordinates[before] == coordinates[after] == clock, _PREFIX + "_CLOCK")

    configuration = frozenset(opened)
    bases = {role: original(basis)[0] for role, basis in basis_refs.items()}
    require(len(set(bases.values())) == len(bases) and set(bases.values()).isdisjoint(configuration),
            _PREFIX + "_PREMISE_ALIAS")
    baseline = {}
    excluded_by = {}
    for name, world in worlds.items():
        budget.tick(len(_FIT_ROLES))
        failed = [role for role in _FIT_ROLES if not tests[role](world["values"])]
        if failed:
            excluded_by[name] = failed
        else:
            baseline[name] = world
    return coordinates, target, baseline, excluded_by, premise_pins, bases, (before, after), tests["predictive-fit"]


def _reading(ref, study, baseline, coordinates, original, fitted, budget):
    if ref is None:
        return baseline, None
    code = _PREFIX + "_READING"
    pin, reading = _record(ref, READING, ("study", "acquisition", "operator", "coordinate", "observed"),
                           original, budget, code)
    _binding(reading["study"], study, budget, code)
    acquisition, _ = original(reading["acquisition"])
    coordinate, _ = original(reading["coordinate"])
    operator_pin, operator = _record(
        reading["operator"], OPERATOR, ("study", "coordinate", "variable", "scale", "offset"),
        original, budget, code,
    )
    _binding(operator["study"], study, budget, code)
    _binding(operator["coordinate"], reading["coordinate"], budget, code)
    distinct = {pin, acquisition, operator_pin}
    require(len(distinct) == 3 and distinct.isdisjoint(fitted | {coordinate}), _PREFIX + "_READING_ALIAS")

    variable = _variable(operator["variable"], coordinates, code)
    scale, offset = (_number(operator[name], budget) for name in ("scale", "offset"))
    observed = _number(reading["observed"], budget)
    predictions = {name: budget.fraction(budget.fraction(scale * world["values"][variable]) + offset)
                   for name, world in baseline.items()}
    compatible = {name: world for name, world in baseline.items() if predictions[name] == observed}
    return compatible, {
        "reading_sha256": pin, "acquisition_sha256": acquisition, "operator_sha256": operator_pin,
        "coordinate_sha256": coordinate, "observed": format_q(observed),
        "predicted": {name: format_q(value) for name, value in predictions.items()},
        "excluded_worlds": [name for name in baseline if name not in compatible],
    }


def _intervention(selection, study, coordinates, target, compatible, original, previous, budget):
    if selection is None:
        return None, None
    code = _PREFIX + "_INTERVENTION"
    fields(selection, ("design", "warrant"), code)
    design_pin, design = _record(
        selection["design"], DESIGN, ("study", "mechanism", "coordinate", "applies", "control", "treated"),
        original, budget, code,
    )
    warrant_pin, warrant = _record(selection["warrant"], WARRANT, ("study", "design", "mechanism", "source"),
                                    original, budget, code)
    _binding(design["study"], study, budget, code)
    _binding(warrant["study"], study, budget, code)
    _binding(warrant["design"], selection["design"], budget, code)
    mechanism = _label(design["mechanism"], code)
    require(warrant["mechanism"] == mechanism, code)
    coordinate, _ = original(design["coordinate"])
    control, treated = (_variable(design[arm], coordinates, code) for arm in ("control", "treated"))
    require(control != treated and coordinates[control] == coordinates[treated] == coordinates[target] == coordinate,
            _PREFIX + "_CONTRAST_COORDINATE")

    applies = _test(design["applies"], coordinates, original, budget, code)
    source, _ = original(warrant["source"])
    roles = {design_pin, warrant_pin, source}
    require(len(roles) == 3 and roles.isdisjoint(previous | {coordinate, design["applies"]["predicate"]["sha256"]}),
            _PREFIX + "_INTERVENTION_ALIAS")
    contrasts = {}
    for name, world in compatible.items():
        budget.tick()
        if applies(world["values"]):
            baseline, treated_value = (world["values"][arm] for arm in (control, treated))
            contrasts[name] = budget.fraction(treated_value - baseline)
    return {
        "design_sha256": design_pin, "warrant_sha256": warrant_pin, "warrant_source_sha256": source,
        "mechanism": mechanism, "coordinate_sha256": coordinate,
        "contrasts": contrasts,
    }, (control, treated)


def _joint_bands(selection, study, coordinate, original, opened, budget):
    code = _PREFIX + "_JOINT_BANDS"
    require(type(selection) is list and 0 < len(selection) <= min(64, budget.limits.objects), code)
    constraints, sources = [], []
    distinct = set(opened)
    for ref in selection:
        pin, band = _record(
            ref, JOINT_BAND, ("study", "coordinate", "basis", "mean", "discrepancy"), original, budget, code,
        )
        _binding(band["study"], study, budget, code)
        band_coordinate, _ = original(band["coordinate"])
        basis, _ = original(band["basis"])
        require(band_coordinate == coordinate, code)
        require(pin != basis and {pin, basis}.isdisjoint(distinct), _PREFIX + "_JOINT_BAND_ALIAS")
        distinct.update((pin, basis))
        constraint = {field: band[field] for field in ("mean", "discrepancy")}
        constraints.append(constraint)
        sources.append({"band_sha256": pin, "basis_sha256": basis, **constraint})

    try:
        interval_witness = uniform_linear_world(constraints, budget=budget)
    except VerificationError as error:
        if error.code != "INCOMPATIBLE_WORLD":
            raise
        return constraints, sources, None

    bounds = interval_witness["bands"]
    limit = budget.limits.arithmetic_bits
    lower = max(rational(row["lower"], limit) for row in bounds)
    upper = min(rational(row["upper"], limit) for row in bounds)
    for source, row in zip(sources, bounds, strict=True):
        source.update(row)
    return constraints, sources, (lower, upper)


def _causal_profile(selection, study, coordinates, target, intervention, original, opened, budget):
    code = _PREFIX + "_CAUSAL_PROFILE"
    effects = fields(selection, ("graph", "transport"), code)
    require(intervention is not None, code)
    graph_pin, graph = _record(
        effects["graph"], CAUSAL_GRAPH,
        ("study", "design", "assignment", "outcome", "assumption", "parents", "basis"),
        original, budget, code,
    )
    transport_pin, transport = _record(
        effects["transport"], CAUSAL_TRANSPORT,
        ("study", "design", "graph", "coordinate", "assumption", "basis"),
        original, budget, code,
    )
    for record in (graph, transport):
        _binding(record["study"], study, budget, code)
        design, _ = original(record["design"])
        require(design == intervention["design_sha256"], code)
    _binding(transport["graph"], effects["graph"], budget, code)
    coordinate, _ = original(transport["coordinate"])
    require(graph["outcome"] == target and coordinate == coordinates[target], code)
    require(graph["assumption"] == "randomized-root-no-latents/v1"
            and transport["assumption"] == "same-selected-study-and-controlled-arms/v1", code)

    assignment = _label(graph["assignment"], code)
    parents = graph["parents"]
    require(type(parents) is dict and assignment not in coordinates
            and {assignment, target} <= parents.keys() <= (coordinates.keys() | {assignment}), code)
    for nodes in parents.values():
        require(type(nodes) is list and len(nodes) <= len(parents), code)
        names = {_label(node, code) for node in nodes}
        require(len(nodes) == len(names) and names <= parents.keys(), code)
        budget.tick(len(nodes))
    require(parents[assignment] == [], code)
    try:
        order = tuple(TopologicalSorter(parents).static_order())
    except CycleError as error:
        raise VerificationError(code, "The selected causal graph contains a cycle") from error
    descendants = {assignment}
    for node in order:
        if descendants.intersection(parents[node]):
            descendants.add(node)
    require(target in descendants, code)

    graph_basis, _ = original(graph["basis"])
    transport_basis, _ = original(transport["basis"])
    roles = {graph_pin, transport_pin, graph_basis, transport_basis}
    require(len(roles) == 4 and roles.isdisjoint(opened), _PREFIX + "_CAUSAL_ALIAS")
    return {
        "graph_sha256": graph_pin, "graph_basis_sha256": graph_basis,
        "transport_sha256": transport_pin, "transport_basis_sha256": transport_basis,
        "design_sha256": intervention["design_sha256"], "coordinate_sha256": coordinate,
        "assignment": assignment, "outcome": target, "graph_assumption": graph["assumption"],
        "transport_assumption": transport["assumption"],
    }


def _attribution(claim, study, coordinates, target, chronology, baseline, compatible, reading, causal, arms,
                 original, opened, budget):
    code = _PREFIX + "_ATTRIBUTION"
    plan_pin, plan = _record(
        claim["plan"], ATTRIBUTION_PLAN,
        ("study", "coordinate", "mechanism", "design", "graph", "transport", "operator",
         "before", "after", "predictions"),
        original, budget, code,
    )
    change_pin, change = _record(
        claim["change"], ATTRIBUTION_CHANGE, ("plan", "before", "after"), original, budget, code,
    )
    _binding(plan["study"], study, budget, code)
    _binding(plan["design"], claim["design"], budget, code)
    _binding(change["plan"], claim["plan"], budget, code)
    require(plan["mechanism"] == claim["mechanism"], code)
    references = {"coordinate": coordinates[target], "graph": causal["graph_sha256"],
                  "transport": causal["transport_sha256"], "operator": reading["operator_sha256"]}
    for role, digest in references.items():
        require(original(plan[role])[0] == digest, code)

    before, after = (_variable(plan[side], coordinates, code) for side in ("before", "after"))
    require(after == target and before != after and not {before, after}.intersection(arms)
            and coordinates[before] == coordinates[after], code)
    forecasts = fields(plan["predictions"], baseline, code)
    for name, forecast in forecasts.items():
        fields(forecast, ("world", "value"), code)
        require(original(forecast["world"])[0] == baseline[name]["sha256"]
                and format_q(_number(forecast["value"], budget)) == reading["predicted"][name],
                _PREFIX + "_ATTRIBUTION_PREDICTION")

    samples = []
    for side in ("before", "after"):
        sample = fields(change[side], ("value", "clock_value", "acquisition"), code)
        acquisition = original(sample["acquisition"])[0]
        value = _number(sample["value"], budget)
        clock_value = _number(sample["clock_value"], budget)
        samples.append((acquisition, value, clock_value))
    (start_source, start, start_time), (end_source, end, end_time) = samples
    roles = {plan_pin, change_pin, start_source, end_source}
    require(len(roles) == 4 and roles.isdisjoint(opened), _PREFIX + "_ATTRIBUTION_ALIAS")
    observed_change = budget.fraction(end - start)
    control, treated = arms
    earlier, later = chronology
    matches = []
    for name, world in compatible.items():
        budget.tick()
        values = world["values"]
        if (values[earlier] == start_time and values[later] == end_time
                and values[before] == values[control] == start and values[after] == values[treated] == end):
            matches.append(name)
    supported = (start_time < end_time and observed_change != 0
                 and observed_change == _number(claim["effect"], budget) and len(matches) == len(compatible))
    return {
        "status": "MODEL_CONDITIONAL" if supported else "CHANGE_NOT_IDENTIFIED",
        "mechanism": claim["mechanism"], "plan_sha256": plan_pin, "change_sha256": change_pin,
        "observed_change": format_q(observed_change), "matched_worlds": sorted(matches),
        "clock_coordinate_sha256": coordinates[earlier],
        "before": {"acquisition_sha256": start_source, "clock_value": format_q(start_time), "value": format_q(start)},
        "after": {"acquisition_sha256": end_source, "clock_value": format_q(end_time), "value": format_q(end)},
        "discriminator_operator_sha256": reading["operator_sha256"],
    }


def verify_finite_historical_worlds(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Resolve the same compatible worlds for an exact-set or conditional scientific claim."""
    budget = budget or Budget(LIMITS)
    code = _PREFIX + "_SELECTION"
    require(type(request) is bytes and 0 < len(request) <= budget.limits.bytes
            and isinstance(attachments, Mapping), code)
    pin = raw_digest(request)
    blocked = frozenset(restricted)
    require(pin == adopted_digest and pin not in blocked, code)
    selected = decode(request, budget.limits)
    require(type(selected) is dict and selected.get("format") in (REQUEST, JOINT_REQUEST), code)
    joint = selected["format"] == JOINT_REQUEST
    extra = ("joint_bands", "causal_profile") if joint else ()
    fields(selected, ("format", "study", "reading", "intervention", "claim", *extra), code)
    read = original_reader(attachments.__getitem__, blocked | {pin}, prefix=_PREFIX)
    opened = set()

    def original(ref):
        identity = verify_source_index(ref, read, budget, prefix=_PREFIX)
        opened.add(identity)
        return identity, read(identity, ref["bytes"])

    study = selected["study"]
    coordinates, target, baseline, failed, premises, bases, order, predicts = _study(study, original, opened, budget)
    if joint:
        constraints, band_sources, interval = _joint_bands(
            selected["joint_bands"], study, coordinates[target], original, frozenset(opened), budget,
        )
        jointly_fitted = {}
        for name, world in baseline.items():
            budget.tick()
            if interval is not None and interval[0] <= world["values"][target] <= interval[1]:
                jointly_fitted[name] = world
            else:
                failed[name] = ["joint-uniform-linear-discrepancy"]
        baseline = jointly_fitted

    compatible, reading = _reading(selected["reading"], study, baseline, coordinates, original, frozenset(opened), budget)
    intervention, arms = _intervention(selected["intervention"], study, coordinates, target,
                                       compatible, original, frozenset(opened), budget)
    budget.tick(len(compatible))
    values = {world["values"][target] for world in compatible.values()}
    mechanisms = {world["mechanism"] for world in compatible.values()}
    before, after = order
    temporal = bool(compatible) and all(world["values"][before] < world["values"][after] for world in compatible.values())
    predictive = bool(compatible) and all(predicts(world["values"]) for world in compatible.values())
    rivals = {name: world["mechanism"] for name, world in baseline.items()
              if name not in compatible and world["mechanism"] not in mechanisms}
    preferred = next(iter(mechanisms)) if reading is not None and len(mechanisms) == 1 and rivals else None

    claim = selected["claim"]
    code = _PREFIX + "_CLAIM"
    kind = claim.get("kind") if type(claim) is dict else None
    require(type(kind) is str and kind in _CLAIMS, code)
    fields(claim, ("kind", *_CLAIMS[kind]), code)
    require(joint or kind != "mechanism-attribution", code)
    causal = attribution = None
    if joint and selected["causal_profile"] is not None:
        require(kind in ("intervention-effect", "mechanism-attribution"), _PREFIX + "_CAUSAL_PROFILE")
        causal = _causal_profile(
            selected["causal_profile"], study, coordinates, target, intervention, original, frozenset(opened), budget,
        )
    if kind == "identified-set":
        declared = claim["values"]
        require(type(declared) is list and len(declared) <= budget.limits.objects, code)
        supported = bool(compatible) and {_number(value, budget) for value in declared} == values
    elif kind == "temporal-precedence":
        supported = temporal
    elif kind == "predictive-fit":
        supported = predictive
    elif kind == "preferred-mechanism":
        supported = preferred == _label(claim["mechanism"], code)
    else:
        mechanism = _label(claim["mechanism"], code)
        design, _ = original(claim["design"])
        effect = _number(claim["effect"], budget)
        supported = (preferred == mechanism and intervention is not None and (not joint or causal is not None)
                     and intervention["mechanism"] == mechanism and intervention["design_sha256"] == design
                     and intervention["contrasts"].keys() == compatible.keys()
                     and all(value == effect for value in intervention["contrasts"].values()))
        if kind == "mechanism-attribution":
            if supported:
                attribution = _attribution(
                    claim, study, coordinates, target, order, baseline, compatible, reading, causal, arms,
                    original, frozenset(opened), budget,
                )
                supported = attribution["status"] == "MODEL_CONDITIONAL"
            else:
                attribution = {"status": "CAUSAL_CONTRAST_OR_DISTINGUISHING_PREDICTION_UNRESOLVED"}

    if intervention is not None:
        intervention["contrasts"] = {name: format_q(value) for name, value in intervention["contrasts"].items()}
    result = {
        "format": RESULT, "status": "LOCAL_FINITE_HISTORICAL_WORLDS_CHECKED", "request_sha256": pin,
        "study_sha256": study["sha256"], "target_coordinate_sha256": coordinates[target],
        "fitted_premises": {role: premises[role] for role in _FIT_ROLES},
        "fitted_sources": {role: bases[role] for role in _FIT_ROLES}, "baseline_exclusions": failed,
        "predictive_fit_premise_sha256": premises["predictive-fit"],
        "predictive_fit_source_sha256": bases["predictive-fit"],
        "baseline": {name: world["sha256"] for name, world in baseline.items()},
        "compatible": {name: world["sha256"] for name, world in compatible.items()},
        "identified_values": [format_q(value) for value in sorted(values)],
        "nonempty_world_class": bool(compatible),
        "compatible_mechanisms": sorted(mechanisms), "preferred_mechanism": preferred,
        "refuted_rivals": rivals if preferred is not None else {},
        "temporal_precedence_supported": temporal, "predictive_fit_supported": predictive,
        "reading": reading, "intervention": intervention, "claim_kind": kind, "claim_supported": supported,
        "conditional_intervention_effect_supported": kind == "intervention-effect" and supported,
        "authority": "model-conditional", "native_kernel_checked": False, "empirical_causal_authority_established": False,
    }
    if joint:
        result["format"] = JOINT_RESULT
        witness = None
        if compatible:
            name = min(compatible)
            world = compatible[name]
            witness = uniform_linear_world(
                constraints, witness_slope=format_q(world["values"][target]), budget=budget,
            )
            witness.update(world_id=name, world_sha256=world["sha256"])
        result["joint_world"] = {
            "selected_bands": band_sources,
            "slope_interval": None if interval is None else {
                "lower": format_q(interval[0]), "upper": format_q(interval[1]),
            },
            "coordinate_sha256": coordinates[target],
            "witness": witness,
        }
        result["causal_profile"] = causal
        if attribution is not None:
            result["mechanism_attribution"] = attribution
        result["compatible_target_values"] = {
            name: format_q(world["values"][target]) for name, world in compatible.items()
        }
    canonical(result, budget.limits)
    return result
