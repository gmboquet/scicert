"""Certify the attainable prior and conditioned target sets of a coupled affine study."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import affine_worlds, finite_world_measurements, forward_worlds
from scicert.numerics import affine_forward, affine_projection, closed_intervals
from scicert.packages import measurement_inference

from . import joint_identification_native as joint

ORIGINALS = "SciCert.Statistics.ForwardMeasurementOriginals"
DYNAMICS = "SciCert.Statistics.AffineForwardDynamics"
NAMESPACE = "SciCertForwardStudy"


def _materials(prefix, pins):
    keys = [joint._string(pin) for pin in pins]
    values = joint._list(f"({key},{prefix}{i}Value)" for i, key in enumerate(keys))
    originals = joint._list(f"({key},{prefix}{i}Bytes)" for i, key in enumerate(keys))
    proof = "".join(f"apply List.Forall₂.cons ⟨rfl, {prefix}{i}Valid⟩; " for i in range(len(keys)))
    return values, originals, proof + "exact List.Forall₂.nil"


def _coordinates(mapping, axes):
    require(type(mapping) is dict and mapping.keys() == set(axes), "FORWARD_PUBLISHED_COORDINATES")
    return tuple(closed_intervals.endpoint(mapping[key]) for key in axes)


def _matches_weights(published, labels, weights):
    if type(published) is not list:
        return False
    support = [(label, w) for label, w in zip(labels, weights, strict=True) if w]
    return len(support) == len(published) and all(
        type(entry) is dict and entry.keys() == {"constraint", "weight"}
        and entry["constraint"] == list(label) and closed_intervals.endpoint(entry["weight"]) == weight
        for entry, (label, weight) in zip(published, support))


def _check_published(finding, worlds, model, axes, model_axes, witness_key):
    ids = sorted(model["worlds"])
    channels = sorted(model["channels"])
    labels = [(kind, name, side)
              for kind, names, sides in (("bound", axes, ("upper", "lower")),
                                         ("prior", sorted(model["nuisance_constraints"]), ("upper",)),
                                         ("channel", channels, ("upper", "lower")))
              for name in names for side in sides]
    require(tuple(model_axes) == tuple(sorted(model["nuisance_bounds"]))
            and set(ids) == set(worlds) == set(finding[witness_key]) == set(finding["simulated_channels"])
            and finding["measurement_digests"] == sorted(model["channels"][k]["source"] for k in channels)
            and finding["simulation_digests"] == sorted({m["dynamics"] for m in model["worlds"].values()})
            and _coordinates(finding["prior_feasible_point"], axes) == tuple(worlds[ids[0]]["prior_certificate"]["point"]),
            "FORWARD_PUBLISHED_ROSTER")
    for name in ids:
        world = worlds[name]
        witness = finding[witness_key][name]
        require(world["world_id"] == name and list(world["affine_rows"]) == labels
                and type(finding["simulated_channels"][name]) is dict and set(finding["simulated_channels"][name]) == set(channels)
                and type(witness) is dict and witness.keys() == {"dynamics", "feasible_point", "target_extrema",
                    "contradiction", "excluded_by", "joint_exclusion"}
                and witness["dynamics"] == model["worlds"][name]["dynamics"] == world["dynamics"]
                and witness["excluded_by"] == world["excluded_by"] and witness["joint_exclusion"] == world["joint_exclusion"],
                "FORWARD_PUBLISHED_WITNESS")
        cert = world["certificate"]
        if "multipliers" in cert:
            require(witness["feasible_point"] is None and witness["target_extrema"] is None and
                    _matches_weights(witness["contradiction"], labels, cert["multipliers"]), "FORWARD_PUBLISHED_WITNESS")
            continue
        extrema = witness["target_extrema"]
        require(witness["contradiction"] is None and _coordinates(witness["feasible_point"], axes) == tuple(cert["point"])
                and type(extrema) is dict and extrema.keys() == {"lower", "upper"}, "FORWARD_PUBLISHED_WITNESS")
        for side in ("lower", "upper"):
            record = extrema[side]
            target, point, weights = world["projection"][side]
            require(type(record) is dict and record.keys() == {"value", "nuisance", "multipliers"}
                    and closed_intervals.endpoint(record["value"]) == target and _coordinates(record["nuisance"], axes) == tuple(point)
                    and _matches_weights(record["multipliers"], labels, weights), "FORWARD_PUBLISHED_WITNESS")


def _channel_responses(lines, audits, finding, model, axes, ordered, budget):
    # The exact upper row is (c, measuredUpper - base). With the original
    # physical reading fixed, this uniquely determines the public affine response.
    lines.extend(["def responseMatches (reading : Value) (base : ℚ) (cs : List ℚ) (row : Option Row) : Bool :=",
                  "  (do",
                  "    let .object fs := reading | none",
                  '    let u ← SciCert.Scientific.MeasureSource.unit? 256 (← Fields.field? fs "unit")',
                  '    let y ← Fields.rational? 256 (← Fields.field? fs "value")',
                  '    let e ← Fields.rational? 256 (← Fields.field? fs "absolute_error")',
                  "    let r ← row",
                  "    return decide (r = ⟨cs,(y+e)*u.scale+u.offset-base⟩)) == some true"])
    readings = {pin: i for i, pin in enumerate(finding["measurement_digests"])}
    for index, world in enumerate(ordered, 1):
        row_index = {label: i for i, label in enumerate(world["affine_rows"])}
        for j, name in enumerate(sorted(model["channels"])):
            response = finding["simulated_channels"][world["world_id"]][name]
            require(type(response) is dict and response.keys() == {"constant", "coefficients"}, "FORWARD_PUBLISHED_RESPONSE")
            offset = feasibility._rational(closed_intervals.endpoint(response["constant"]), budget)
            coefficients = feasibility._numbers(_coordinates(response["coefficients"], axes), budget)
            reading = readings[model["channels"][name]["source"]]
            row = row_index["channel", name, "upper"]
            stmt = f"responseMatches reading{reading}Value ({offset}) {coefficients} rows{index}[{row}]? = true"
            theorem = f"publishedChannel{index}_{j}"
            lines.extend([f"theorem {theorem} : {stmt} := " + kernel_decision(stmt, "FORWARD_PUBLISHED_RESPONSE"),
                          f"#print axioms {theorem}"])
            audits.append(f"{NAMESPACE}.{theorem}")


def _ranges(lines, audits, worlds, dimension, conditioned, unconditioned, budget, *, unfold):
    """Make each world's existential theorem independently usable in the list induction."""

    def endpoint(proof_namespace, index, objective, certificate):
        fragment, names = projection.render(index, dimension, *objective, certificate, budget)
        lines.extend([f"namespace {proof_namespace}", *fragment, f"end {proof_namespace}"])
        audits.extend(f"{NAMESPACE}.{proof_namespace}.{name}" for name in names)

    for i, world in enumerate(worlds, 1):
        objective = world["objective"]
        endpoint(f"Prior{i}", 0, objective, world["prior_projection"])
        proof = f"Prior{i}.range0 y"
        lines.append(f"abbrev obj{i} := (Prior{i}.objectiveOffset0, Prior{i}.objectiveCoeffs0)")
        lines.extend([f"theorem prior{i} (y : ℝ) : worldAttains y (obj{i},rows0) ↔",
                      f"    {projection.MODULE}.inside y (Prior{i}.lower0,Prior{i}.upper0) := {proof}"])
        if world["feasible"]:
            endpoint(f"Posterior{i}", i, objective, world["projection"])
            result = (f"{projection.MODULE}.inside y (Posterior{i}.lower{i},Posterior{i}.upper{i}) "
                      f":= Posterior{i}.range{i} y")
        else:
            result = (f"False := by\n  constructor\n  · rintro ⟨x,hx,_⟩\n    exact conclusion{i} ⟨x,hx⟩\n"
                      "  · exact False.elim")
        lines.append(f"theorem posterior{i} (y : ℝ) : worldAttains y (obj{i},rows{i}) ↔ {result}")

    pairs = joint._list(f"(obj{i},rows{i})" for i in range(1, len(worlds) + 1))
    for prior, values in ((False, conditioned), (True, unconditioned)):
        label = "prior" if prior else "posterior"
        data = joint._list(f"({feasibility._rational(a,budget)},{feasibility._rational(b,budget)})" for a,b in values)
        ranges, facts = [], []
        for i, world in enumerate(worlds, 1):
            facts.append(f"{label}{i} y")
            if prior:
                ranges.append(f"(Prior{i}.lower0,Prior{i}.upper0)")
            elif world["feasible"]:
                ranges.append(f"(Posterior{i}.lower{i},Posterior{i}.upper{i})")
        valid = f"{projection.MODULE}.normalize {joint._list(ranges)} = {label}Set"
        lines.extend([f"def {label}Set : List {projection.MODULE}.Interval := {data}",
                      f"theorem {label}Union : {valid} := " + kernel_decision(valid, "FORWARD_INTERVAL_UNION"),
                      f"#print axioms {label}Union"])
        audits.append(f"{NAMESPACE}.{label}Union")
        choice = "true" if prior else "false"
        lines.extend([f"theorem {label}Projection (y : ℝ) : possible {choice} y (some (rows0,{pairs})) ↔",
                      f"    {projection.MODULE}.covers y {label}Set := by",
                      f"  rw [← {label}Union, {projection.MODULE}.covers_normalize]",
                      f"  simp only [{unfold}, {projection.MODULE}.covers,",
                      f"    {', '.join(facts)}, false_or, or_false]"])
    return pairs


def render_study(request, attachments, selected, finding, fact, worlds, budget):
    continuous = finding["model_format"] == finite_world_measurements.CONTINUOUS_FORMAT
    require(continuous or finding["model_format"] == finite_world_measurements.FORWARD_FORMAT,
            "JOINT_IDENTIFICATION_NATIVE_FORMAT")
    if continuous:
        from . import continuous_identification_native as history
    digest = finding["model_digest"]
    model_raw = attachments[digest]
    model = decode(model_raw)
    ids = sorted(worlds)
    ordered = [worlds[w] for w in ids]
    first = ordered[0]
    axes, dimension = first["variables"], len(first["variables"])
    outer = continuous and fact["result_kind"] == "outer-enclosure"
    intervals = (("target_enclosure_intervals", "enclosed_intervals"),
                 ("prior_target_enclosure_intervals", "prior_enclosed_intervals")) if outer else (
                    ("identified_target_intervals", "identified_intervals"), ("prior_target_intervals", "prior_intervals"))
    target, prior_target = (fact[data] for _, data in intervals)
    witness_key = "relaxation_witnesses" if outer else "measurement_witnesses"
    retained_key = "possibly_retained_worlds" if outer else "retained_worlds"
    status = ("empty-world-class" if not target else "point-model-conditional/v1" if len(target) == 1 and target[0][0] == target[0][1]
              else "set-model-conditional/v1")
    if outer and target:
        status = "outer-enclosure-model-conditional/v1"
    require(finding["model_identity"] == model["model_id"] and finding["target_coordinate"] == model["target_coordinate"]
            and finding["identification_status"] == status
            and finding[retained_key] == [w for w in ids if worlds[w]["feasible"]]
            and all(finding[key] == forward_worlds.wire_intervals(fact[data], budget)
                    for key, data in intervals), "JOINT_IDENTIFICATION_FINDING")
    model_axes = history.model_axes(axes) if continuous else axes
    originals_module = history.ORIGINALS if continuous else ORIGINALS
    _check_published(finding, worlds, model, axes, model_axes, witness_key)
    prior = tuple(row for key,row in first["affine_rows"].items() if key[0] != "channel")
    systems = [(prior, dimension, first["prior_certificate"])]
    systems.extend((tuple(w["affine_rows"].values()), dimension, w["certificate"]) for w in ordered)

    readings, dynamics = finding["measurement_digests"], finding["simulation_digests"]
    observed, observation_bytes, obs_proof = _materials("reading", readings)
    simulated, simulation_bytes, sim_proof = _materials("simulation", dynamics)
    documents = [("model", model_raw), ("request", request),
                 *((f"reading{i}", attachments[k]) for i, k in enumerate(readings)),
                 *((f"simulation{i}", attachments[k]) for i, k in enumerate(dynamics))]
    limit = budget.limits.bytes
    require(sum(len(raw) for _,raw in documents) <= limit, "KERNEL_SOURCE_BYTE_LIMIT")
    lines = SourceLines(limit)
    generic, audits = feasibility.render(systems, budget, source_limit=limit)
    lines.extend([f"import {wire_document_native.MODULE}", f"import {originals_module}", f"import {projection.MODULE}",
             generic, f"namespace {NAMESPACE}", f"open {feasibility.NAMESPACE} {feasibility.MODULE} SciCert.Wire",
             "set_option maxHeartbeats 10000000"])
    for name, raw in documents:
        fragment, relative = wire_document_native.render_document(name, raw, source_limit=lines.remaining)
        lines.extend(fragment)
        audits.extend(f"{NAMESPACE}.{n}" for n in relative)
    inventories = " ".join(joint._list(map(joint._string, keys)) for keys in
                           (model_axes, sorted(model["nuisance_constraints"]), sorted(model["channels"]), ids))
    lines.extend([f"def observations : List (String × List UInt8) := {observation_bytes}",
                  f"def simulations : List (String × List UInt8) := {simulation_bytes}"])
    if continuous:
        history.render_details(lines, audits, finding, ordered, model_axes, ids, sorted(model["channels"]),
                               inventories, observed, simulated, outer, budget)
        unfold = f"{originals_module}.projectedPossible, List.map_cons, List.map_nil, {originals_module}.attained"
    else:
        lines.extend([
                  f"def study (m : Value) (os ss : List (String × Value)) (r : Value) := {originals_module}.reconstructValues "
                  f"m os ss r {joint._string(digest)} {joint._string(finding['target_id'])} {inventories}",
                  f"def recovered := study modelValue {observed} {simulated} requestValue",
                  "abbrev World := (ℚ × List ℚ) × List Row",
                  "def worldAttains (y : ℝ) (w : World) : Prop :=",
                  f"  ∃ x, Fits {dimension} w.2 x ∧ {projection.MODULE}.value {dimension} w.1.1 w.1.2 x = y",
                  "def attained (y : ℝ) : List World → Prop",
                  "  | [] => False",
                  "  | w :: ws => worldAttains y w ∨ attained y ws",
                  "def possible : Bool → ℝ → Option (List Row × List World) → Prop",
                  "  | _, _, none => False",
                  "  | false, y, some (_,ws) => attained y ws",
                  "  | true, y, some (rs,ws) => attained y (ws.map (fun w => (w.1,rs)))"])
        _channel_responses(lines, audits, finding, model, axes, ordered, budget)
        unfold = "possible, List.map_cons, List.map_nil, attained"
    pairs = _ranges(lines, audits, ordered, dimension, target, prior_target, budget, unfold=unfold)
    expected = f"recovered = some (rows0,{pairs})"
    lines.extend([f"theorem original_systems : {expected} := " + kernel_decision(expected, "FORWARD_ORIGINALS_MISMATCH"),
                  "def documentsMatch := List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => "
                  "f.1 = v.1 ∧ Grammar.ByteDocument f.2 v.2)"])
    audits.append(f"{NAMESPACE}.original_systems")
    if continuous:
        lines.append("#print axioms original_systems")
        history.render_claim(lines, audits, observed, simulated, obs_proof, sim_proof, outer)
    else:
        lines.extend(["theorem original_target_set : ∃ m r os ss, Grammar.ByteDocument modelBytes m ∧",
                  "    Grammar.ByteDocument requestBytes r ∧ documentsMatch observations os ∧ documentsMatch simulations ss ∧",
                  "    ∀ y : ℝ,",
                  f"      (possible false y (study m os ss r) ↔ {projection.MODULE}.covers y posteriorSet) ∧",
                  f"      (possible true y (study m os ss r) ↔ {projection.MODULE}.covers y priorSet) := by",
                  f"  refine ⟨modelValue,requestValue,{observed},{simulated},modelValid,requestValid,?_,?_,?_⟩",
                  "  · " + obs_proof, "  · " + sim_proof, "  · intro y",
                  "    change (possible false y recovered ↔ _) ∧ (possible true y recovered ↔ _)",
                  "    rw [original_systems]", "    exact ⟨posteriorProjection y, priorProjection y⟩",
                  "#print axioms original_systems", "#print axioms original_target_set"])
        audits.append(f"{NAMESPACE}.original_target_set")
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    modules = [*joint.WIRE, wire_document_native.MODULE, *joint.MEASURES, feasibility.MODULE,
               joint.ORIGINALS, DYNAMICS, ORIGINALS, projection.MODULE]
    methods = [wire_document_native.METHOD, ORIGINALS + ".measured_iff", DYNAMICS + ".repeated_step", DYNAMICS + ".atKnot_real",
               *feasibility.METHODS, *projection.METHODS, projection.MODULE + ".covers_normalize"]
    helpers = [Path(m.__file__) for m in (joint, measurement_inference, finite_world_measurements, forward_worlds,
                                          affine_forward, affine_worlds, affine_projection, closed_intervals, feasibility, projection,
                                          wire_document_native)]
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *helpers], source_limit=budget.limits.bytes)
    return {"format": "scicert-native-forward-identification/1", "binding": binding, "source_sha256": raw_digest(source),
            "module_lock_sha256": lock, "adopted_request_sha256": adopted_digest, "finding": finding,
            "original_measurement_rows_kernel_checked": True, "real_nuisance_feasibility_kernel_checked": True,
            "discrete_forward_dynamics_kernel_checked": True, "prior_target_set_kernel_checked": True,
            "identified_target_set_kernel_checked": True, "published_responses_kernel_checked": True,
            "published_witness_binding": "host ordered-coordinate comparison to kernel-checked vectors",
            "minimal_exclusion_selection": "host subset feasibility checks", "digest_computation": "host SHA-256",
            "source_binding": "host scientific language admission", "independent_acquisition_established": False,
            "scientific_qualification_established": False, "native": native}
