"""Render certificates for the complete version 2 stratigraphic target projection."""
from fractions import Fraction
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, digest, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import (chronology_proxy, continuous_forward_worlds, finite_world_measurements,
                             forward_worlds, joint_chronology, measurement_context)
from scicert.numerics import affine_projection, chronology_projection, closed_intervals, continuous_forward
from scicert.packages import earth_science, evidence
from scicert.packages.earth_science import stratigraphic_clock, stratigraphic_identification as field
from scicert.packages.evidence import original_bytes

from . import continuous_identification_native as continuous
from . import forward_identification_native as forward
from . import joint_identification_native as joint
from .scientific import bind_source

CELLS = "SciCert.Statistics.ChronologyAffineCells"
DATES = "SciCert.Statistics.ChronologyOriginals"
ORIGINALS = "SciCert.Statistics.StratigraphicOriginals"
NAMESPACE = "SciCertStratigraphicStudy"
PROFILES = ("earth_science.stratigraphic_identification", "earth_science.stratigraphic_history_set")
RESULTS = (field.AFFINE_RESULT, field.AFFINE_HISTORY_SET_RESULT)


def _require_resolved(finding, formats):
    if finding["result_kind"] == "unresolved":
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    require(finding["status"] == "OPEN" and finding["format"] in formats, "UNRESOLVED_OBLIGATION")


def _weights(witness, labels):
    require(type(witness) is list and all(type(w) is dict and w.keys() == {"constraint", "weight"}
            and type(w["constraint"]) is list and all(type(k) is str for k in w["constraint"])
            for w in witness), "STRATIGRAPHIC_NATIVE_WEIGHTS")
    values = {tuple(w["constraint"]): closed_intervals.endpoint(w["weight"]) for w in witness}
    require(len(values) == len(witness) and values.keys() <= labels.keys()
            and all(w > 0 for w in values.values()), "STRATIGRAPHIC_NATIVE_WEIGHTS")
    return tuple(values.get(label, Fraction(0)) for label in labels)


def _case(world, witness, rows):
    require(type(witness) is dict and witness.keys() in ({"contradiction"}, {"extrema"}),
            "STRATIGRAPHIC_NATIVE_WITNESS")
    axes = world["variables"]
    if "contradiction" in witness:
        feasible = {"multipliers": _weights(witness["contradiction"], rows)}
        endpoints = None
    else:
        extrema = witness["extrema"]
        require(type(extrema) is dict and extrema.keys() == {"lower", "upper"}, "STRATIGRAPHIC_NATIVE_WITNESS")
        endpoints = {}
        for side in ("lower", "upper"):
            bound = extrema[side]
            require(type(bound) is dict and bound.keys() == {"value", "nuisance", "multipliers"},
                    "STRATIGRAPHIC_NATIVE_WITNESS")
            endpoints[side] = (closed_intervals.endpoint(bound["value"]), forward._coordinates(bound["nuisance"], axes),
                               _weights(bound["multipliers"], rows))
        feasible = {"point": endpoints["lower"][1]}
    return (tuple(rows.values()), len(axes), feasible), world["objective"], endpoints


def _intervals(mode, phase):
    report = mode["heldout_validation"] if phase == "withheld" else mode
    outer = report["result_kind"] == "outer-enclosure"
    if phase == "prior":
        return report["prior_target_enclosure_intervals" if outer else "prior_target_intervals"]
    return report["target_enclosure_intervals" if outer else "identified_target_intervals"]


def _phase_inputs(modes, order, phase, budget):
    systems, labelled, archives = [], [], []
    for name, mode, worlds in modes:
        start = len(systems)
        report = mode["heldout_validation"] if phase == "withheld" else mode
        witness_key = "world_witnesses" if mode["result_kind"] == "exact-attainable-set" else "relaxation_witnesses"
        cells = []
        for cell in report["cells"]:
            planes = cell["chronology_rows"]
            cells.append((cell["calibration_cell"], planes))
            witnesses = cell[witness_key]
            require(witnesses.keys() == worlds.keys(), "STRATIGRAPHIC_NATIVE_WORLD_ROSTER")
            for world_id, world in sorted(worlds.items()):
                rows, channels = chronology_projection.combined_rows(world, planes, order, budget)
                key = "prior" if phase == "prior" else "conditioned"
                if phase != "prior":
                    rows.update(channels)
                systems.append(_case(world, witnesses[world_id][key], rows))
        labelled.append((name, cells))
        archives.append((name, slice(start, len(systems)), _intervals(mode, phase)))
    return systems, labelled, archives


def _labelled_cells(cells, budget):
    def plane(row):
        a, b = (feasibility._rational(closed_intervals.endpoint(q), budget) for q in row["coefficients"])
        rhs = feasibility._rational(closed_intervals.endpoint(row["upper"]), budget)
        label = joint._list(map(joint._string, row["constraint"]))
        return f"({label},⟨{a},{b},{rhs}⟩)"

    def encode(cs):
        return joint._list(f"⟨{index},{joint._list(map(plane, rows))}⟩" for index, rows in cs)

    return joint._list(f"⟨{joint._string(name)},{encode(cs)}⟩" for name, cs in cells)


def _emit_case(lines, audits, index, system, objective, endpoints, budget):
    _, dimension, _ = system
    offset, coefficients = objective
    if endpoints is None:
        lines.extend([f"def objectiveOffset{index} : ℚ := {feasibility._rational(offset, budget)}",
                      f"def objectiveCoeffs{index} : List ℚ := {feasibility._numbers(coefficients, budget)}"])
        claim = (f"False := by\n  constructor\n  · rintro ⟨x,hx,_⟩\n    exact conclusion{index} ⟨x,hx⟩\n"
                 "  · exact False.elim")
    else:
        fragment, names = projection.render(index, dimension, offset, coefficients, endpoints, budget)
        lines.extend(fragment)
        audits.extend(f"{NAMESPACE}.{name}" for name in names)
        claim = f"{projection.MODULE}.inside y (lower{index},upper{index}) := range{index} y"
    lines.extend([f"def case{index} : {ORIGINALS}.System := "
                  f"⟨{dimension},(objectiveOffset{index},objectiveCoeffs{index}),rows{index}⟩",
                  f"theorem coverage{index} (y : ℝ) : case{index}.attains y ↔ {claim}"])


def _emit_phase(lines, audits, phase, items, cells, archives, intervals, budget):
    phase_str = f".{phase}"
    systems = joint._list(f"case{i}" for i, _ in items)

    def exact_ranges(cases):
        return joint._list(f"(lower{i},upper{i})" for i, (_, _, cert) in cases if cert is not None)

    def public_ranges(raw):
        return joint._list(f"({feasibility._rational(lo, budget)},{feasibility._rational(hi, budget)})"
                           for lo, hi in closed_intervals.components(raw))

    p = projection.MODULE
    lines.extend([f"def {phase}Systems : List {ORIGINALS}.System := {systems}",
                  f"def {phase}Set : List {p}.Interval := {public_ranges(intervals)}"])
    archive_systems = joint._list(
        f"({joint._string(name)},{joint._list(f'case{i}' for i, _ in items[indices])})"
        for name, indices, _ in archives)
    checks = {
        f"{phase}OriginalArchives": (f"recovered.map (fun study => study.archiveSystems {phase_str}) = "
                                     f"some {archive_systems}"),
        f"{phase}OriginalSystems": f"recovered.map (fun study => study.systems {phase_str}) = some {phase}Systems",
        f"{phase}OriginalCells": (f"recovered.map (fun study => study.labelledCells {phase_str}) = "
                                  f"some {_labelled_cells(cells, budget)}"),
        f"{phase}Union": f"{p}.normalize {exact_ranges(items)} = {phase}Set",
    }
    for j, (_, indices, bounds) in enumerate(archives):
        checks[f"{phase}Archive{j}"] = f"{p}.normalize {exact_ranges(items[indices])} = {public_ranges(bounds)}"
    for name, statement in checks.items():
        lines.extend([f"theorem {name} : {statement} := " + kernel_decision(statement, "STRATIGRAPHIC_NATIVE_MISMATCH"),
                      f"#print axioms {name}"])
        audits.append(f"{NAMESPACE}.{name}")
    facts = ", ".join(f"coverage{i} y" for i, _ in items)
    lines.extend([f"theorem {phase}Projection (y : ℝ) : {ORIGINALS}.systemsCover y "
                  f"((recovered.map (fun study => study.systems {phase_str})).getD []) ↔ {p}.covers y {phase}Set := by",
                  f"  rw [{phase}OriginalSystems, ← {phase}Union, {p}.covers_normalize]",
                  f"  simp only [Option.getD_some, {phase}Systems, {ORIGINALS}.systemsCover, "
                  f"{p}.covers, {facts}, false_or, or_false]"])


def _emit_original_claim(lines, audits, phases, observed, physics, dating_proof, physics_proof, outer, *,
                         module=ORIGINALS, namespace=NAMESPACE, phase_proofs=None):
    relation = "→" if outer else "↔"

    def claims(decoded):
        return " ∧\n      ".join(
            f"({module}.possible ({decoded}) .{phase} y {relation} {projection.MODULE}.covers y {phase}Set)"
            for phase in phases)

    proof = phase_proofs if phase_proofs is not None else [
        f"fun h => ({phase}Projection y).mp ({ORIGINALS}.possible_enclosed recovered .{phase} y h)" if outer
        else f"({ORIGINALS}.exact_possible_iff recovered .{phase} y originalKind).trans ({phase}Projection y)"
        for phase in phases
    ]
    name = "original_target_enclosures" if outer else "original_target_sets"
    lines.extend([
        "def documentsMatch := List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => "
        "f.1 = v.1 ∧ Grammar.ByteDocument f.2 v.2)",
        f"theorem {name} : ∃ r c ds ps, Grammar.ByteDocument requestBytes r ∧ Grammar.ByteDocument chronoBytes c ∧",
        "    documentsMatch dating ds ∧ documentsMatch physics ps ∧",
        f"    ∀ y : ℝ, {claims('study r c ds ps')} := by",
        f"  refine ⟨requestValue,chronoValue,{observed},{physics},requestValid,chronoValid,?_,?_,?_⟩",
        "  · " + dating_proof, "  · " + physics_proof, "  · intro y",
        f"    change {claims('recovered')}", f"    exact ⟨{', '.join(proof)}⟩", f"#print axioms {name}"])
    audits.append(f"{namespace}.{name}")


def _mode_dependencies(mode, fact, worlds, budget):
    dependency = mode["uncertainty_dependencies"]
    require(dependency == fact["uncertainty_dependencies"], "STRATIGRAPHIC_NATIVE_DEPENDENCIES")
    responses = []
    for world_name, world in sorted(worlds.items()):
        record = dependency[world_name]
        axes = world["variables"]
        offset, coefficients = world["objective"]
        target = continuous._detail(record["target"], (offset, coefficients[:-1]), False, budget)
        channels = []
        for name, response in sorted(fact["simulated_channels"][world_name].items()):
            values = forward._coordinates(response["coefficients"], axes)
            require(values[-1] == 0, "STRATIGRAPHIC_NATIVE_DEPENDENCIES")
            nominal = closed_intervals.endpoint(response["constant"]), values[:-1]
            channels.append(continuous._detail(record["channels"][name], nominal, True, budget))
        responses.append(f"({target},{joint._list(channels)})")
    return joint._list(responses)


def _emit_context(lines, audits, request, q, finding, original, released_control, *,
                  module=ORIGINALS, namespace=NAMESPACE, extra_recovery=None):
    chrono = original(q["chronology"])
    chronology = decode(chrono, joint_chronology.LIMITS)
    date_pins = {chronology["model"], chronology["calibration"], *(c["source"] for c in chronology["controls"])}
    released = "none"
    if released_control is not None:
        name, pin = released_control
        date_pins.add(pin)
        released = f"(some ({joint._string(name)},{joint._string(pin)}))"
    dates = sorted(date_pins)
    physics = sorted(set(finding["originals"]) - {q["chronology"], *dates})
    supports = joint._list(f"({joint._string(e['id'])},"
                           f"{joint._string(digest({'chronology': q['chronology'], 'location': e}))})"
                           for e in chronology["events"])
    data, raw_data, dating_proof = forward._materials("date", dates)
    models, raw_models, physics_proof = forward._materials("physical", physics)
    documents = [("request", request), ("chrono", chrono),
                 *((f"date{i}", original(pin)) for i, pin in enumerate(dates)),
                 *((f"physical{i}", original(pin)) for i, pin in enumerate(physics))]
    for name, raw in documents:
        fragment, names = wire_document_native.render_document(name, raw, source_limit=lines.remaining)
        lines.extend(fragment)
        audits.extend(f"{namespace}.{name}" for name in names)
    lines.extend([f"def dating : List (String × List UInt8) := {raw_data}",
                  f"def physics : List (String × List UInt8) := {raw_models}"])
    recoveries = [("study", "recovered", module + ".reconstructValues")]
    if extra_recovery is not None:
        recoveries.append(extra_recovery)
    for name, value, method in recoveries:
        lines.extend([f"def {name} (r c : Value) (ds ps : List (String × Value)) := {method} "
                      f"r c ds ps {joint._string(q['chronology'])} {supports} {released}",
                      f"def {value} := {name} requestValue chronoValue {data} {models}"])
    return data, models, dating_proof, physics_proof


def render_study(request, attachments, selected, budget, *, released_control=None):
    q = decode(request, joint_chronology.LIMITS)
    if type(q) is dict and q.get("format") in field.COUPLED_REQUESTS:
        from . import coupled_stratigraphic_native
        return coupled_stratigraphic_native.render_study(request, attachments, selected, budget,
                                                         released_control=released_control)
    if type(q) is dict and q.get("format") in (field.CALIBRATED_REQUEST, field.CALIBRATED_HISTORY_SET_REQUEST):
        from . import calibrated_stratigraphic_native
        return calibrated_stratigraphic_native.render_study(request, attachments, selected, budget,
                                                            released_control=released_control)
    require(type(q) is dict and q.get("format") in (field.AFFINE_REQUEST, field.AFFINE_HISTORY_SET_REQUEST),
            "STRATIGRAPHIC_NATIVE_REQUEST")
    multi = selected.profile == PROFILES[1]
    finding = field.evaluate_source(selected.value, attachments, request, history_set=multi,
                                    released_control=released_control)
    _require_resolved(finding, RESULTS)
    outer = finding["result_kind"] == "outer-enclosure"
    require(outer or finding["result_kind"] == "exact-attainable-set", "STRATIGRAPHIC_NATIVE_KIND")

    def original(pin):
        budget.tick()
        return original_bytes(attachments, pin, error_code="STRATIGRAPHIC_NATIVE_ORIGINAL")

    def document(pin):
        return decode(original(pin))

    modes, dependencies = [], []
    for history, mode in sorted(finding["histories"].items() if multi else [(finding["archive_history"], finding)]):
        ref = document(mode["model"])
        task = {"target_id": q["target_id"], "target_coordinate": finding["target_coordinate"]}
        fact, worlds, readings = finite_world_measurements.verify(ref, task, document, budget=budget)
        require(readings == mode["measurement_digests"] and fact["simulation_digests"] == mode["simulation_digests"]
                and fact["result_kind"] == mode["result_kind"], "STRATIGRAPHIC_NATIVE_MODEL_BINDING")
        modes.append((history, mode, worlds))
        details = _mode_dependencies(mode, fact, worlds, budget)
        dependencies.append(f"({joint._string(history)},{details})")
    phases = ["prior", "conditioned"]
    if "heldout_validation" in finding:
        mode_reports = [mode for _, mode, _ in modes]
        for mode in [finding, *mode_reports]:
            require(closed_intervals.components(_intervals(mode["heldout_validation"], "prior"))
                    == closed_intervals.components(_intervals(mode, "conditioned")), "STRATIGRAPHIC_NATIVE_FIT_BINDING")
        phases.append("withheld")
    systems, phase_items = [], {}
    for phase in phases:
        cases, cells, archives = _phase_inputs(modes, finding["parameter_order"], phase, budget)
        numbers = range(len(systems), len(systems) + len(cases))
        systems.extend(cases)
        phase_items[phase] = list(zip(numbers, cases, strict=True)), cells, archives

    limit = budget.limits.bytes
    generic, audits = feasibility.render([item[0] for item in systems], budget, source_limit=limit)
    lines = SourceLines(limit)
    lines.extend([f"import {wire_document_native.MODULE}", f"import {ORIGINALS}", f"import {projection.MODULE}",
                  generic, f"namespace {NAMESPACE}", f"open {feasibility.NAMESPACE} {feasibility.MODULE} SciCert.Wire",
                  "set_option maxHeartbeats 10000000"])
    inputs = _emit_context(lines, audits, request, q, finding, original, released_control)
    kind = f"recovered.map {ORIGINALS}.Reconstruction.allExact = some {str(not outer).lower()}"
    kinds = joint._list(f"({joint._string(name)},{str(mode['result_kind'] == 'exact-attainable-set').lower()})"
                        for name, mode, _ in modes)
    modes_match = f"recovered.map {ORIGINALS}.Reconstruction.modeKinds = some {kinds}"
    dependencies_match = (f"recovered.map {ORIGINALS}.Reconstruction.modeDependencies = "
                          f"some {joint._list(dependencies)}")
    lines.extend([f"theorem originalKind : {kind} := " + kernel_decision(kind, "STRATIGRAPHIC_NATIVE_KIND"),
                  "#print axioms originalKind",
                  f"theorem originalModeKinds : {modes_match} := " + kernel_decision(modes_match, "STRATIGRAPHIC_NATIVE_KIND"),
                  "#print axioms originalModeKinds",
                  f"theorem originalDependencies : {dependencies_match} := " +
                  kernel_decision(dependencies_match, "STRATIGRAPHIC_NATIVE_DEPENDENCIES"),
                  "#print axioms originalDependencies"])
    audits.extend(f"{NAMESPACE}.{name}" for name in ("originalKind", "originalModeKinds", "originalDependencies"))
    for index, (system, objective, endpoints) in enumerate(systems):
        _emit_case(lines, audits, index, system, objective, endpoints, budget)
    for phase, (items, cells, archives) in phase_items.items():
        _emit_phase(lines, audits, phase, items, cells, archives, _intervals(finding, phase), budget)
    _emit_original_claim(lines, audits, phases, *inputs, outer)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    if finding["format"] in field.COUPLED_RESULTS:
        from . import coupled_stratigraphic_native
        return coupled_stratigraphic_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation, proof_path=proof_path,
            budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    if finding["format"] in (field.CALIBRATED_RESULT, field.CALIBRATED_HISTORY_SET_RESULT):
        from . import calibrated_stratigraphic_native
        return calibrated_stratigraphic_native.certify_rendered(
            source, binding=binding, adopted_digest=adopted_digest, installation=installation, proof_path=proof_path,
            budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    modules = [*joint.WIRE, wire_document_native.MODULE, *joint.MEASURES, feasibility.MODULE, joint.ORIGINALS,
               continuous.ORIGINALS, CELLS, DATES, ORIGINALS, projection.MODULE]
    methods = [wire_document_native.METHOD, *feasibility.METHODS, *projection.METHODS,
               projection.MODULE + ".covers_normalize", DATES + ".reconstruct_sound",
               CELLS + ".cell_rows_iff", CELLS + ".common_restrictions_iff",
               *(f"{ORIGINALS}.{name}" for name in ("reconstruct_sound", "possible_enclosed", "exact_possible_iff"))]
    helpers = [Path(module.__file__) for module in (joint, forward, continuous, earth_science, evidence,
               field, stratigraphic_clock, chronology_proxy, joint_chronology, chronology_projection,
               finite_world_measurements, measurement_context, forward_worlds, continuous_forward_worlds,
               continuous_forward, affine_projection, projection, feasibility, wire_document_native, closed_intervals)]
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *helpers], source_limit=budget.limits.bytes)
    exact = finding["result_kind"] == "exact-attainable-set"
    return {"format": "scicert-native-stratigraphic-identification/1", "binding": binding,
            "source_sha256": raw_digest(source), "module_lock_sha256": lock, "adopted_request_sha256": adopted_digest,
            "finding": finding, "original_chronology_rows_kernel_checked": True,
            "identified_target_set_kernel_checked": exact, "target_enclosure_kernel_checked": not exact,
            "published_dependencies_kernel_checked": True,
            "heldout_target_projection_kernel_checked": "heldout_validation" in finding,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "scientific_qualification_established": False, "native": native}


def certify_release(source, request, *, binding, adopted_digest, attachments, released_control,
                    installation, proof_path, budget=None):
    """Prove the original-domain claim for a release authenticated by the forecast register."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    require(type(source) is bytes and type(request) is bytes and raw_digest(request) == adopted_digest,
            "JOINT_IDENTIFICATION_REQUEST_DIGEST")
    selected = bind_source(source).binding(binding)
    require(selected.category == "inference" and selected.profile == PROFILES[1], "JOINT_IDENTIFICATION_SOURCE")
    budget = budget or Budget(Limits(seconds=installation.timeout))
    code, audits, finding, lock = render_study(request, attachments, selected, budget,
                                              released_control=released_control)
    proof = certify_rendered(source, binding=binding, adopted_digest=adopted_digest, installation=installation,
                             proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
    name, pin = released_control
    return {**proof, "released_control": {"id": name, "source": pin}}
