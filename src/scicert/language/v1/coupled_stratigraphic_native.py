"""Certify coupled ODE histories restricted by the original stratigraphic dating constraints."""
from dataclasses import dataclass
from functools import partial
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import SourceLines
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_history, joint_chronology
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.numerics import closed_intervals
from scicert.packages.earth_science import calibrated_stratigraphic_history, stratigraphic_clock
from scicert.packages.evidence import original_bytes
from . import calibrated_projection_native as physical, calibrated_stratigraphic_native as calibrated
from . import coupled_history_native as flow, joint_identification_native as joint, stratigraphic_identification_native as affine

ORIGINALS = "SciCert.UQ.CoupledStratigraphicOriginals"
NAMESPACE = "SciCertCoupledStratigraphicStudy"
FORMAT = "scicert-native-coupled-stratigraphic-identification/1"
BOUNDS_FORMAT = "scicert-native-coupled-stratigraphic-identification/2"
BOUNDS_THEOREM = "original_dated_target_brackets"
BINDING = "COUPLED_STRATIGRAPHIC_NATIVE_BINDING"
RESULTS = affine.field.COUPLED_RESULTS
MODULES = list(dict.fromkeys([*flow.MODULES, affine.CELLS, affine.DATES, affine.ORIGINALS, calibrated.ORIGINALS, ORIGINALS]))
METHODS = list(dict.fromkeys([*flow.METHODS, affine.DATES + ".reconstruct_sound",
                              *(ORIGINALS + "." + method for method in ("restrict_fits_iff", "restrict_realizableAt_iff",
                                "cell_iff", "cell_encloses", "cell_exact", "possible_original_iff",
                                "withheld_implies_fitted", "plan_complete"))]))


@dataclass(frozen=True)
class ArchiveTraces:
    name: str
    axes: list
    channels: list
    laws: dict
    steps: int
    traces: dict


class _ArchiveSource:
    """Use the coupled-flow renderer on a world recovered from this archive's originals."""

    def __init__(self, lines, audits, spec, budget, namespace):
        self.lines, self.audits, self.budget, self.namespace = lines, audits, budget, namespace
        self.axes, self.channels = list(spec.axes), list(spec.channels)
        self.mesh_names = {}
        self.dynamics_claims = []
        self.finding = {"steps": spec.steps, "ode_traces": spec.traces, "worlds": {}}
        for name, pin in spec.laws.items():
            stages = spec.traces[pin]["mesh"]
            require(len(stages) == spec.steps, BINDING)
            zero = all(stage["defect_slope_bound"] == "0/1" for stage in stages)
            self.finding["worlds"][name] = {"euler_path_solves_registered_equations": zero}

    def checked(self, name, statement):
        calibrated._checked(self.lines, self.audits, name, statement, BINDING, namespace=self.namespace)

    def audit(self, name):
        calibrated._audit(self.lines, self.audits, name, namespace=self.namespace)


def emit_traces(lines, audits, archives, budget, *, study="recovered", byte_study="study r c ds ps", namespace=NAMESPACE):
    """Bind ArchiveTraces records to an Option CoupledStratigraphicOriginals.Reconstruction.

    Each archive's registered worlds are read before restriction to any chronological cell.
    The same law can be used with different physical nuisance boxes in different archives.
    """
    sources = {}
    serial = 0
    lines.extend([f"def archiveFlowWorld (source : Option {ORIGINALS}.Reconstruction) (i n : Nat)",
                  f"    (archive name pin : String) : Option ({flow.ORIGINALS}.World n) := do",
                  "  let s ← source", "  let a ← s.archives[i]?",
                  "  guard (a.name = archive ∧ a.binding.simulations.lookup name = some pin)",
                  "  let w ← a.worlds.lookup name",
                  "  if dimension : a.binding.axes.length = n then return dimension ▸ w else none"])
    for index, spec in enumerate(archives):
        require(spec.name not in sources and set(spec.traces) == set(spec.laws.values()), BINDING)
        src = sources[spec.name] = _ArchiveSource(lines, audits, spec, budget, namespace)
        count, name = len(src.axes), joint._string(spec.name)
        axes, channels = flow.strings(src.axes), flow.strings(src.channels)
        roster = joint._list(f"({joint._string(k)},{joint._string(v)})" for k, v in sorted(spec.laws.items()))
        archive = f"flowArchive{index}"
        lines.extend([f"def {archive} := ({study}).bind fun s => s.archives[{index}]?"])
        src.checked(f"flowRoster{index}", f"{archive}.map (fun a => (a.name,a.binding.axes,a.binding.channels,"
                    f"a.binding.simulations,a.worlds.map Prod.fst)) = some ({name},{axes},{channels},"
                    f"{roster},{flow.strings(sorted(spec.laws))})")
        for world, pin in sorted(spec.laws.items()):
            label = f"Flow{serial}"
            serial += 1
            keys = f"{index} {count} {name} {joint._string(world)} {joint._string(pin)}"
            lines.append(f"def checkedWorld{label} := archiveFlowWorld ({study}) {keys}")
            dynamics = flow.Source.trace(src, label, world, pin)
            if dynamics is not None:
                proof, predicate = dynamics
                src.dynamics_claims.append((proof, f"{predicate} (archiveFlowWorld ({byte_study}) {keys})"))
    return sources


def dynamics_receipt(finding, *, posterior=False):
    if posterior:
        archives = finding["archives"]
        world_field = "world_reports"
    else:
        archives = finding["histories"] if "histories" in finding else {finding["archive_history"]: finding}
        world_field = "uncertainty_dependencies"
    receipt = {}
    for marker, claim in flow.DYNAMICS_CLAIMS:
        worlds = {}
        for archive, mode in sorted(archives.items()):
            named = {}
            for world, report in sorted(mode[world_field].items()):
                pin = report["dynamics"]
                if marker in mode["ode_traces"][pin]:
                    named[world] = pin
            if named:
                worlds[archive] = named
        if worlds:
            receipt.update({claim + "_kernel_checked": True, claim + "_worlds": worlds})
    return receipt


def _case(sources, lines, audits, phase, i, archive, rows, feasibility_cert, raw, published, archive_exact, budget):
    src = sources[archive]
    n = len(src.axes)
    stem = phase + str(i)
    original, tree, bands = stem + "Original", stem + "Tree", stem + "Bands"
    check, proof = stem + "Checked", stem + "Range"
    conditioned = phase != "prior"
    flag = str(conditioned).lower()
    lines.append(f"def {original} := {ORIGINALS}.atIndex recovered .{phase} {i}")
    if raw is None:
        require("multipliers" in feasibility_cert and published is None, BINDING)
        certificate = ".exclude " + feasibility._numbers(feasibility_cert["multipliers"], budget)
        intervals, exact = [], archive_exact
    else:
        kind = published["result_kind"]
        require(kind in ("exact-attainable-set", "outer-enclosure"), BINDING)
        exact = kind == "exact-attainable-set"
        require(not archive_exact or exact, BINDING)
        ordered = sorted(raw["channels"], key=lambda k: (len(raw["channels"][k]["nominal_bands"]), k))
        require(set(ordered) == set(src.channels) == set(published["channels"]), BINDING)
        certificate = (physical._tree(lines, stem, tuple(rows), raw, ordered, budget) if conditioned else
                       physical._leaf(raw["prior_projection"], budget))
        intervals = affine._intervals(published, "conditioned" if conditioned else "prior")
        require(closed_intervals.components(intervals) ==
                (list(raw["conditioned_intervals"]) if conditioned else [raw["prior_interval"]]), BINDING)
        if phase != "conditioned":
            lines.extend([f"def checkedWorld{stem} : Option ({flow.ORIGINALS}.World {n}) := do",
                          f"  let entry ← {original}",
                          f"  if dimension : entry.dimension = {n} then return dimension ▸ entry.world else none"])
            for j, channel in enumerate(ordered):
                flow._coverage(src, stem, j, channel, raw, published)
        src.checked(stem + "FlowKind", f"{original}.map (fun e => e.world.zeroDefect) = some "
                    f"{str(published['euler_path_solves_registered_equations']).lower()}")
        src.checked(stem + "Exact", f"{original}.map (fun e => e.world.exact) = some {str(exact).lower()}")
    if raw is None and exact:
        src.checked(stem + "Exact", f"{original}.map (fun e => e.world.exact) = some true")

    src.checked(stem + "PriorRows", f"{original}.map (fun e => e.world.prior) = some " + joint._list(
        f"⟨{feasibility._numbers(a, budget)},{feasibility._rational(b, budget)}⟩" for a, b in rows.values()))
    lines.extend([f"def {tree} : {physical.TREE}.Tree := {certificate}",
                  f"def {bands} : List (ℚ × ℚ) := {physical._bands(intervals, budget)}",
                  f"def {check} := {original}.bind fun e => e.world.project {flag} {tree}"])
    src.checked(stem + "Certificate", f"{check} = some {bands}")
    rel = "↔" if exact else "→"
    lines.extend([f"theorem {proof} (y : ℝ) : {ORIGINALS}.candidate {original} .{phase} y "
                  f"{rel} {projection.MODULE}.covers y {bands} := by",
                  f"  have checked := {stem}Certificate", f"  cases hw : {original} with",
                  f"  | none => simp [{check},hw] at checked", "  | some e =>",
                  f"    have ok : e.world.project {flag} {tree} = some {bands} := by simpa [{check},hw] using checked"])
    if exact:
        lines.append(f"    have hx : e.world.exact = true := by simpa [hw] using {stem}Exact")
        method = f"e.world.exact_range {flag} {tree} {bands} ok hx y"
    else:
        method = f"e.world.enclosed {flag} {tree} {bands} ok y"
    lines.append(f"    simpa [{ORIGINALS}.candidate,{ORIGINALS}.CellWorld.realizable,{ORIGINALS}.PhaseConditioned,hw] "
                 f"using ({method})")
    src.audit(proof)
    return f"({joint._string(archive)},{bands})", proof, exact, bands


def _archive_specs(q, modes, raw_modes):
    outputs = []
    for name, mode in modes:
        data = raw_modes[name]
        require(data["ode_traces"] == mode["ode_traces"] and mode["steps"] == q["steps"]
                and mode["solver_method"] == coupled_history.METHOD, BINDING)
        dependencies = mode["uncertainty_dependencies"]
        require(set(dependencies) == set(data["worlds"])
                and set(mode["simulation_digests"]) == set(data["worlds"].values()), BINDING)
        for world, pin in data["worlds"].items():
            dep = dependencies[world]
            trace = mode["ode_traces"][pin]
            require(dep["dynamics"] == pin and set(dep["channels"]) == set(trace["channels"]), BINDING)
            for published, profile in [(dep["target"], trace["target"]),
                                       *((meta, trace["channels"][k]) for k, meta in dep["channels"].items())]:
                keys = ("solver_error", "chronology_error", "reduction_error", "structural_error", "age_bounds", "state")
                require(all(published[k] == profile[k] for k in keys), BINDING)
        outputs.append(ArchiveTraces(name, mode["nuisance_axes"], sorted(mode["calibrations"]), data["worlds"],
                                     q["steps"], mode["ode_traces"]))
    return outputs


def _source_claim(lines, audits, phases, inputs, outer, extra_claims, *, bounded):
    data, physics, dating_proof, physics_proof = inputs
    rel = "→" if outer else "↔"
    semantics = lambda decoded, phase: f"{ORIGINALS}.originalPossible ({decoded}) .{phase} y"
    formulas, proofs = [], []
    for phase in phases:
        formulas.append(f"({semantics('study r c ds ps', phase)} {rel} {projection.MODULE}.covers y {phase}Set)")
        bridge = f"({ORIGINALS}.possible_original_iff recovered .{phase} y)"
        proofs.append(f"(fun h => {phase}Projection y ({bridge}.mpr h))" if outer else
                      f"({bridge}.symm.trans ({phase}Projection y))")
    if "withheld" in phases:
        formulas.append(f"({semantics('study r c ds ps','withheld')} → {semantics('study r c ds ps','conditioned')})")
        proofs.append(f"{ORIGINALS}.withheld_implies_fitted recovered y")
    label = BOUNDS_THEOREM if bounded else ("original_target_enclosures" if outer else "original_target_sets")
    targets = "(∀ y : ℝ, " + " ∧\n      ".join(formulas) + ")"
    bundle = " ∧\n    ".join([targets, *(claim for _, claim in extra_claims)])
    lines.extend(["def documentsMatch := List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => "
                  "f.1 = v.1 ∧ Grammar.ByteDocument f.2 v.2)",
                  f"theorem {label} : ∃ r c ds ps, Grammar.ByteDocument requestBytes r ∧ Grammar.ByteDocument chronoBytes c ∧",
                  "    documentsMatch dating ds ∧ documentsMatch physics ps ∧",
                  "    " + bundle + " := by",
                  f"  refine ⟨requestValue,chronoValue,{data},{physics},requestValid,chronoValid,?_,?_,?_⟩",
                  "  · " + dating_proof, "  · " + physics_proof])
    targets_proof = "(fun y => ⟨" + ",".join(proofs) + "⟩)"
    complete = ("⟨" + ",".join([targets_proof, *(name for name, _ in extra_claims)]) + "⟩"
                if extra_claims else targets_proof)
    lines.append("  · exact " + complete)
    calibrated._audit(lines, audits, label, namespace=NAMESPACE)


def render_study(request, attachments, selected, budget, *, released_control=None):
    q = decode(request, joint_chronology.LIMITS)
    multi = selected.profile == affine.PROFILES[1]
    formats = ((affine.field.COUPLED_HISTORY_SET_REQUEST, affine.field.COUPLED_HISTORY_SET_BOUNDS_REQUEST)
               if multi else (affine.field.COUPLED_REQUEST, affine.field.COUPLED_BOUNDS_REQUEST))
    require(selected.profile in affine.PROFILES and type(q) is dict and q.get("format") in formats, BINDING)
    bounded = q["format"] in affine.field.COUPLED_BOUNDS_REQUESTS
    raw_modes = {}
    finding = affine.field.evaluate_source(selected.value, attachments, request, history_set=multi,
                                          released_control=released_control, budget=budget, raw_projections=raw_modes)
    affine._require_resolved(finding, RESULTS)
    outer = finding["result_kind"] == "outer-enclosure"
    modes = sorted(finding["histories"].items() if multi else [(finding["archive_history"], finding)])
    require(modes and set(raw_modes) == {name for name, _ in modes} and
            finding["result_kind"] in ("exact-attainable-set", "outer-enclosure")
            and all(mode["result_kind"] in ("exact-attainable-set", "outer-enclosure") for _, mode in modes)
            and outer == any(mode["result_kind"] == "outer-enclosure" for _, mode in modes), BINDING)
    phases = ["prior", "conditioned"]
    if "heldout_validation" in finding:
        for mode in [finding, *(mode for _, mode in modes)]:
            require(closed_intervals.components(affine._intervals(mode["heldout_validation"], "prior")) ==
                    closed_intervals.components(affine._intervals(mode, "conditioned")), BINDING)
        phases.append("withheld")

    def original(pin):
        budget.tick()
        return original_bytes(attachments, pin, error_code=BINDING)

    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"import {wire_document_native.MODULE}", f"import {ORIGINALS}", f"import {flow.MEAN_RATE}",
                  f"import {flow.SIGNALS}", f"import {flow.TREND_ORIGINALS}",
                  *flow.product_imports(mode["ode_traces"] for _, mode in modes)])
    if bounded:
        from . import coupled_stratigraphic_attainment_native as attainment
        lines.append(f"import {attainment.MODULE}")
    if "reading_conflict" in finding:
        from . import coupled_stratigraphic_conflict_native as conflict
        lines.append(f"import {conflict.MODULE}")
    if "heldout_discrimination" in finding:
        from . import coupled_stratigraphic_discrimination_native as discrimination
        lines.append(f"import {discrimination.MODULE}")
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire", "set_option maxRecDepth 50000",
                  "set_option maxHeartbeats 18000000"])
    inputs = affine._emit_context(lines, audits, request, q, finding, original, released_control,
                                  module=ORIGINALS, namespace=NAMESPACE)
    specs = _archive_specs(q, modes, raw_modes)
    sources = emit_traces(lines, audits, specs, budget)
    kinds = joint._list(f"({joint._string(name)},{str(mode['result_kind'] == 'exact-attainable-set').lower()})"
                        for name, mode in modes)
    dependencies = joint._list(f"({joint._string(name)},{calibrated._dependencies(mode,budget)})" for name, mode in modes)
    for name, field, value in (("originalKinds", "modeKinds", kinds), ("originalDependencies", "dependencies", dependencies)):
        calibrated._checked(lines, audits, name, f"recovered.map {ORIGINALS}.Reconstruction.{field} = some {value}",
                            BINDING, namespace=NAMESPACE)
    claims = [claim for src in sources.values() for claim in src.dynamics_claims]
    world_references = {}
    for phase in phases:
        calibrated._emit_phase(lines, audits, phase, modes, finding, raw_modes, budget, module=ORIGINALS,
                               namespace=NAMESPACE, emit_case=partial(_case, sources))
        if bounded:
            phase_claims, world_references[phase] = attainment.emit_phase(
                lines, sources, phase, modes, finding, raw_modes, budget)
            claims.extend(phase_claims)
    if "reading_conflict" in finding:
        claims.append(conflict.emit(q, finding, raw_modes, sources))
    if "heldout_discrimination" in finding:
        claims.extend(discrimination.emit(q, finding, next(iter(sources.values())), world_references))
    _source_claim(lines, audits, phases, inputs, outer, claims, bounded=bounded)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    helpers = (flow, *flow.HELPERS, calibrated, affine, affine.field, affine.forward, calibrated_stratigraphic_history,
               stratigraphic_clock, calibrated.chronology_proxy, joint_chronology, calibrated.chronology_projection)
    modules, methods = MODULES, METHODS
    bounds = {}
    bounded = finding["format"] in affine.field.COUPLED_BOUNDS_RESULTS
    if bounded:
        from . import coupled_stratigraphic_attainment_native as attainment
        from scicert.evidence import coupled_history_attainment
        modules = list(dict.fromkeys([*modules, *attainment.MODULES]))
        methods = list(dict.fromkeys([*methods, *attainment.METHODS]))
        helpers = (*helpers, attainment, attainment.attained, attainment.prior, coupled_history_attainment)
        bounds = {"dated_prior_target_bracket_kernel_checked": True,
                  "dated_prior_target_exact_kernel_checked": finding["prior_target"]["exact"],
                  "dated_conditioned_target_bracket_kernel_checked": True,
                  "original_dated_world_fit_witnesses_kernel_checked": True,
                  "conditioned_target_exact_kernel_checked": finding["conditioned_target"]["exact"]}
        if "heldout_validation" in finding:
            bounds["dated_heldout_target_bracket_kernel_checked"] = True
            bounds["dated_heldout_target_exact_kernel_checked"] = finding["heldout_validation"]["conditioned_target"]["exact"]
    if "reading_conflict" in finding:
        from . import coupled_stratigraphic_conflict_native as conflict
        modules = [*modules, conflict.MODULE]
        methods = [*methods, *conflict.METHODS]
        from scicert.evidence import reading_conflict
        helpers = (*helpers, conflict, conflict.stratigraphic_reading_conflict, reading_conflict)
        bounds["original_dated_reading_conflict_kernel_checked"] = True
    dynamics = dynamics_receipt(finding)
    modules, methods = flow.with_product_proofs(modules, methods, dynamics)
    if "heldout_discrimination" in finding:
        from . import coupled_stratigraphic_discrimination_native as discrimination
        modules = [*modules, discrimination.MODULE]
        methods = [*methods, *discrimination.METHODS]
        helpers = (*helpers, discrimination, discrimination.stratigraphic_discrimination)
        bounds["original_dated_pair_baseline_kernel_checked"] = True
        if "heldout_validation" in finding:
            bounds["original_dated_pair_discrimination_kernel_checked"] = True
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=list(dict.fromkeys([Path(__file__), *(Path(m.__file__) for m in helpers)])),
                                source_limit=budget.limits.bytes)
    exact = finding["conditioned_target"]["exact"] if bounded else finding["result_kind"] == "exact-attainable-set"
    exact_prior = finding["prior_target"]["exact"] if bounded else exact
    heldout = "heldout_validation" in finding
    return {"format": BOUNDS_FORMAT if bounded else FORMAT, "binding": binding, "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
            "module_lock_sha256": lock, "finding": finding, "native": native,
            "original_chronology_rows_kernel_checked": True, "calibration_original_bytes_kernel_checked": True,
            "original_ode_mesh_and_probe_errors_kernel_checked": True, "original_sensor_fit_kernel_checked": True,
            **dynamics, **bounds,
            "calibration_domain_coverage_kernel_checked": True, "branch_projections_kernel_checked": True,
            "original_target_projection_kernel_checked": True, "identified_target_set_kernel_checked": exact,
            "prior_target_set_kernel_checked": exact_prior, "target_enclosure_kernel_checked": not exact,
            "published_dependencies_kernel_checked": True, "heldout_target_projection_kernel_checked": heldout,
            "heldout_physical_narrowing_kernel_checked": heldout,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "scientific_qualification_established": False}
