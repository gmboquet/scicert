"""Prove the original-input projection of calibrated stratigraphic histories."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import calibrated_proxy_history, chronology_proxy, joint_chronology
from scicert.numerics import calibrated_history_projection, chronology_projection, closed_intervals
from scicert.packages.earth_science import calibrated_stratigraphic_history
from scicert.packages.evidence import original_bytes

from . import calibrated_projection_native as physical
from . import joint_identification_native as joint
from . import stratigraphic_identification_native as affine
from . import calibrated_projection_aggregate as aggregate

ORIGINALS = "SciCert.UQ.CalibratedStratigraphicOriginals"
NAMESPACE = "SciCertCalibratedStratigraphicStudy"
FORMAT = "scicert-native-calibrated-stratigraphic-identification/1"
RESULTS = (affine.field.CALIBRATED_RESULT, affine.field.CALIBRATED_HISTORY_SET_RESULT)


def _audit(lines, audits, name, *, namespace=NAMESPACE):
    lines.append(f"#print axioms {name}")
    audits.append(f"{namespace}.{name}")


def _checked(lines, audits, name, statement, code, *, namespace=NAMESPACE):
    lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, code))
    _audit(lines, audits, name, namespace=namespace)


def _profile(fields):
    return [closed_intervals.endpoint(q) for q in
            (*fields["age_bounds"], fields["reduction_error"], fields["structural_error"])]


def _channel_dependency(fields):
    return [*_profile(fields), *(closed_intervals.endpoint(q) for q in fields["reading_age_bounds"]),
            *(closed_intervals.endpoint(q) for q in fields["reading_bounds"]),
            closed_intervals.endpoint(fields["calibration_output_discrepancy"])]


def _dependencies(mode, budget):
    def world(fields):
        target = feasibility._numbers(_profile(fields["target"]), budget)
        channels = joint._list(f"({joint._string(name)},{feasibility._numbers(_channel_dependency(ch), budget)})"
                               for name, ch in sorted(fields["channels"].items()))
        return f"({target},{channels})"

    return joint._list(f"({joint._string(name)},{world(fields)})"
                       for name, fields in sorted(mode["uncertainty_dependencies"].items()))


def _sensor_coverage(lines, audits, stem, original, raw, published, budget):
    domain = physical.inverse._band(published["calibration_domain"], budget)
    extent = physical.inverse._band(published["prior_input_enclosure"], budget)
    bands = physical._bands(published["nominal_input_bands"], budget)
    preimage = physical._bands(published["calibration_preimage"], budget)
    leaf = stem + "Tree"
    value = stem + "Value"
    claim = stem + "Certificate"
    tested = (f"{physical.TREE}.check w.dimension w.world.prior "
              f"c.response.base c.response.coefficients c.response.radius [] {leaf}")
    reported = feasibility._numbers(_channel_dependency(published), budget)
    lines.extend([
        f"def {leaf} : {physical.TREE}.Tree := {physical._leaf(raw['prior_projection'], budget)}",
        f"def {value} := {stem}Channel.bind fun wc =>",
        "  let w := wc.1",
        "  let c := wc.2",
        "  let r := c.response",
        "  let k := c.calibration",
        "  let profile := [r.ageLower,r.ageUpper,r.reduction,r.structural,",
        "    k.ageBand.1,k.ageBand.2,k.readingBand.1,k.readingBand.2,k.discrepancy]",
        f"  return (({physical.ORIGINALS}.curveDomain? k.knots, {tested}),",
        "    (c.sensor.bands, k.components, profile))",
    ])
    _checked(lines, audits, claim,
             f"{value} = some ((some {domain},some [{extent}]),({bands},{preimage},{reported}))",
             "CALIBRATED_STRATIGRAPHIC_SENSOR_COVERAGE")
    theorem = stem + "Coverage"
    lines.extend([
        f"theorem {theorem} (w : {ORIGINALS}.CellWorld) (hw : {original} = some w)",
        f"    (c : {physical.ORIGINALS}.Channel w.world.box w.world.centered)",
        f"    (hc : w.world.channels[{stem}Index]? = some c)",
        f"    (x : Fin w.dimension → ℝ) (hx : {feasibility.MODULE}.Fits w.dimension w.world.prior x)",
        "    (d : ℝ) (hd : |d| ≤ (c.probe.profile.structural : ℝ)) :",
        f"    ∃ s ∈ c.calibration.segments, {physical.inverse.CALIBRATION}.inside (s.x0,s.x1) "
        "(c.probe.profile.reference x d) := by",
        f"  have verified : ({physical.ORIGINALS}.curveDomain? c.calibration.knots, {tested}) =",
        f"      (some {domain},some [{extent}]) := by",
        f"    simpa [{value}, {stem}Channel, {stem}Index, hw, hc] using congrArg (Option.map Prod.fst) {claim}",
        f"  exact w.world.channel_covered c {leaf} {extent} {domain} (congrArg Prod.snd verified)",
        "    (congrArg Prod.fst verified) (by decide +kernel) (by decide +kernel) x hx d hd",
    ])
    _audit(lines, audits, theorem)


def _emit_case(lines, audits, phase, i, name, rows, feasibility_cert, raw, published, exact, budget):
    stem = phase + str(i)
    original = stem + "Original"
    tree = stem + "Tree"
    ranges = stem + "Bands"
    case_check = stem + "Checked"
    condition = phase != "prior"
    original_spec = f"{ORIGINALS}.atIndex recovered .{phase} {i}"
    lines.append(f"def {original} := {original_spec}")
    if raw is None:
        require("multipliers" in feasibility_cert, "CALIBRATED_STRATIGRAPHIC_INFEASIBLE_CELL")
        cert = ".exclude " + feasibility._numbers(feasibility_cert["multipliers"], budget)
        intervals = []
    else:
        ordered = sorted(raw["channels"], key=lambda ch: (len(raw["channels"][ch]["nominal_bands"]), ch))
        cert = (physical._tree(lines, stem, tuple(rows), raw, ordered, budget) if condition
                else physical._leaf(raw["prior_projection"], budget))
        intervals = affine._intervals(published, "conditioned" if condition else "prior")
        if phase != "conditioned":
            for j, channel in enumerate(ordered):
                channel_stem = stem + "Sensor" + str(j)
                lines.extend([
                    f"def {channel_stem}Index : Nat := {j}",
                    f"def {channel_stem}Channel : Option (Σ w : {ORIGINALS}.CellWorld, "
                    f"{physical.ORIGINALS}.Channel w.world.box w.world.centered) := do",
                    f"  let w ← {original}",
                    f"  let c ← w.world.channels[{channel_stem}Index]?",
                    "  return ⟨w,c⟩",
                ])
                _checked(lines, audits, channel_stem + "Name",
                         f"{channel_stem}Channel.map (fun x => x.2.name) = some {joint._string(channel)}",
                         "CALIBRATED_STRATIGRAPHIC_SENSOR_ORDER")
                _sensor_coverage(lines, audits, channel_stem, original, raw["channels"][channel],
                                 published["channels"][channel], budget)
    channels = "w.world.sensors" if condition else "[]"
    check = (f"{physical.TREE}.check w.dimension w.world.prior w.world.target.base "
             f"w.world.target.coefficients w.world.target.radius {channels} {tree}")
    lines.extend([
        f"def {tree} : {physical.TREE}.Tree := {cert}",
        f"def {ranges} : List (ℚ × ℚ) := {physical._bands(intervals, budget)}",
        f"def {case_check} := {original}.bind fun w => {check}",
    ])
    _checked(lines, audits, stem + "Certificate", f"{case_check} = some {ranges}",
             "CALIBRATED_STRATIGRAPHIC_PROJECTION")
    _checked(lines, audits, stem + "PriorRows",
             f"{original}.map (fun w => w.world.prior) = some " + joint._list(
                 f"⟨{feasibility._numbers(a, budget)},{feasibility._rational(b, budget)}⟩" for a, b in rows.values()),
             "CALIBRATED_STRATIGRAPHIC_PRIOR_ROWS")
    if exact:
        _checked(lines, audits, stem + "Exact", f"{original}.map (fun w => w.world.exact) = some true",
                 "CALIBRATED_STRATIGRAPHIC_MODE_KIND")
    theorem = stem + "Range"
    relation = "↔" if exact else "→"
    flag = str(condition).lower()
    lines.extend([
        f"theorem {theorem} (y : ℝ) : {ORIGINALS}.candidate {original} .{phase} y "
        f"{relation} {projection.MODULE}.covers y {ranges} := by",
        f"  have certificate := {stem}Certificate",
        f"  cases hw : {original} with",
        f"  | none => simp [{case_check}, hw] at certificate",
        "  | some w =>",
        f"    have good : {check} = some {ranges} := by simpa [{case_check}, hw] using certificate",
        f"    have projected : w.world.possible {flag} y ↔ {projection.MODULE}.covers y {ranges} :=",
        f"      ({physical.TREE}.check_iff good w.world.target_radius_nonneg y).symm",
    ])
    unfold = f"{ORIGINALS}.candidate, {ORIGINALS}.CellWorld.realizable, {ORIGINALS}.PhaseConditioned, hw"
    if exact:
        lines.extend([
            f"    have hx : w.world.exact = true := by simpa [hw] using {stem}Exact",
            f"    simpa [{unfold}] using (({physical.ORIGINALS}.world_exact w.world {flag} y hx).trans projected)",
        ])
    else:
        lines.extend([
            "    intro h",
            f"    have hp : w.world.realizable {flag} y := by simpa [{unfold}] using h",
            f"    exact projected.mp ({physical.ORIGINALS}.world_enclosed w.world {flag} y hp)",
        ])
    _audit(lines, audits, theorem)
    return f"({joint._string(name)},{ranges})", theorem, exact, ranges


def _emit_phase(lines, audits, phase, modes, results, raw_modes, budget, *, module=ORIGINALS,
                namespace=NAMESPACE, emit_case=_emit_case):
    def check(name, statement, code):
        _checked(lines, audits, name, statement, code, namespace=namespace)

    exact = results["result_kind"] == "exact-attainable-set"
    entries, keys, labels = [], [], []
    union = aggregate.MODULE
    for name, mode in modes:
        is_exact = mode["result_kind"] == "exact-attainable-set"
        report = mode["heldout_validation"] if phase == "withheld" else mode
        raw_mode = raw_modes[name]
        label_cells, mode_ranges = [], []
        witness_key = "world_witnesses" if is_exact else "relaxation_witnesses"
        raw_cells = raw_mode["withheld" if phase == "withheld" else "fit"]
        for cell, (rows, cert, raw) in zip(report["cells"], raw_cells, strict=True):
            number = cell["calibration_cell"]
            label_cells.append((number, cell["chronology_rows"]))
            witnesses = cell[witness_key]
            require(witnesses.keys() == (raw_mode["worlds"].keys() if raw else set()),
                    "CALIBRATED_STRATIGRAPHIC_WORLD_ROSTER")
            if not raw:
                require(affine._weights(cell["dated_prior_contradiction"], rows) == cert["multipliers"],
                        "CALIBRATED_STRATIGRAPHIC_INFEASIBLE_CELL")
            for world, law in sorted(raw_mode["worlds"].items()):
                keys.append(f"⟨{joint._string(name)},{number},{joint._string(world)}⟩")
                item = emit_case(lines, audits, phase, len(entries), name, rows, cert, raw.get(law),
                                  witnesses.get(world), is_exact, budget)
                entries.append(item)
                mode_ranges.append(item[3])
        label_cells = name, label_cells
        mode_id = len(labels)
        labels.append(label_cells)
        mode_value = f"{projection.MODULE}.normalize ({joint._list(mode_ranges)}.flatten)"
        mode_intervals = physical._bands(affine._intervals(mode, phase), budget)
        check(f"{phase}Archive{mode_id}", f"{mode_value} = {mode_intervals}",
                 "CALIBRATED_STRATIGRAPHIC_ARCHIVE_UNION")
    all_entries = phase + "Entries"
    original_cases = f"{module}.orderedCases recovered .{phase}"
    worlds = phase + "Worlds"
    public = phase + "Set"
    lines.extend([
        f"def {all_entries} : List (String × List (ℚ × ℚ)) := {joint._list(x[0] for x in entries)}",
        f"def {worlds} := {module}.plan recovered .{phase} {all_entries}",
        f"def {public} : List (ℚ × ℚ) := {physical._bands(affine._intervals(results, phase), budget)}",
    ])
    check(phase + "Count", f"({original_cases}).length = {all_entries}.length",
             "CALIBRATED_STRATIGRAPHIC_CELL_COUNT")
    check(phase + "OriginalCases",
             f"({original_cases}).map {module}.CellWorld.key = {joint._list(keys)}",
             "CALIBRATED_STRATIGRAPHIC_ORIGINAL_CASES")
    check(phase + "OriginalCells",
             f"recovered.map (fun s => s.labelledCells .{phase}) = some {affine._labelled_cells(labels, budget)}",
             "CALIBRATED_STRATIGRAPHIC_ORIGINAL_CELLS")
    check(phase + "Union", f"{union}.intervals {worlds} = {public}",
             "CALIBRATED_STRATIGRAPHIC_UNION")
    encloses = phase + "Encloses"
    closed = [f"(fun y => ({theorem} y).mp)" if is_exact else theorem for _, theorem, is_exact, _ in entries]
    lines.append(f"theorem {encloses} : {union}.Every {union}.Encloses {worlds} := {aggregate._every(closed)}")
    if exact:
        attained = phase + "Attained"
        witnesses = [f"(fun y => ({theorem} y).mpr)" for _, theorem, _, _ in entries]
        lines.append(f"theorem {attained} : {union}.Every {union}.Attained {worlds} := {aggregate._every(witnesses)}")
        compiled = f"{union}.union_exact {encloses} {attained} y"
    else:
        compiled = f"{union}.union_encloses {encloses} y"
    proof = phase + "Projection"
    relation = "↔" if exact else "→"
    lines.extend([
        f"theorem {proof} (y : ℝ) : {module}.possible recovered .{phase} y "
        f"{relation} {projection.MODULE}.covers y {public} := by",
        f"  rw [← {module}.plan_complete recovered .{phase} {all_entries} {phase}Count y, ← {phase}Union]",
        f"  exact {compiled}",
    ])
    _audit(lines, audits, proof, namespace=namespace)
    if phase != "prior" and "histories" in results:
        phase_report = results["heldout_validation"] if phase == "withheld" else results
        key = "retained_archive_histories" if exact else "possibly_retained_archive_histories"
        names = joint._list(map(joint._string, phase_report[key]))
        check(phase + "Retained", f"({union}.candidates {worlds}).eraseDups = {names}",
                 "CALIBRATED_STRATIGRAPHIC_RETAINED")
    return f"{proof} y"


def render_study(request, attachments, selected, budget, *, released_control=None):
    q = decode(request, joint_chronology.LIMITS)
    require(type(q) is dict and q.get("format") in (
        affine.field.CALIBRATED_REQUEST, affine.field.CALIBRATED_HISTORY_SET_REQUEST),
        "CALIBRATED_STRATIGRAPHIC_REQUEST")
    multi = selected.profile == affine.PROFILES[1]
    raw_modes = {}
    finding = affine.field.evaluate_source(selected.value, attachments, request, history_set=multi,
                                          released_control=released_control, budget=budget, raw_projections=raw_modes)
    affine._require_resolved(finding, RESULTS)
    outer = finding["result_kind"] == "outer-enclosure"
    require(outer or finding["result_kind"] == "exact-attainable-set", "CALIBRATED_STRATIGRAPHIC_KIND")
    modes = sorted(finding["histories"].items() if multi else [(finding["archive_history"], finding)])
    require(outer == any(mode["result_kind"] == "outer-enclosure" for _, mode in modes),
            "CALIBRATED_STRATIGRAPHIC_KIND")
    require(raw_modes.keys() == {name for name, _ in modes}, "CALIBRATED_STRATIGRAPHIC_ARCHIVE_ROSTER")
    phases = ["prior", "conditioned"]
    if "heldout_validation" in finding:
        for mode in [finding, *(mode for _, mode in modes)]:
            require(closed_intervals.components(affine._intervals(mode["heldout_validation"], "prior"))
                    == closed_intervals.components(affine._intervals(mode, "conditioned")),
                    "CALIBRATED_STRATIGRAPHIC_FIT_BINDING")
        phases.append("withheld")

    def original(pin):
        budget.tick()
        return original_bytes(attachments, pin, error_code="CALIBRATED_STRATIGRAPHIC_ORIGINAL")

    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {wire_document_native.MODULE}", f"import {ORIGINALS}",
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000",
                  f"namespace {NAMESPACE}", "open SciCert.Wire"])
    audits = []
    inputs = affine._emit_context(lines, audits, request, q, finding, original, released_control,
                                  module=ORIGINALS, namespace=NAMESPACE)
    kinds = joint._list(f"({joint._string(name)},{str(mode['result_kind'] == 'exact-attainable-set').lower()})"
                        for name, mode in modes)
    _checked(lines, audits, "originalKinds",
             f"recovered.map {ORIGINALS}.Reconstruction.modeKinds = some {kinds}",
             "CALIBRATED_STRATIGRAPHIC_MODE_KIND")
    dependencies = joint._list(f"({joint._string(name)},{_dependencies(mode, budget)})" for name, mode in modes)
    _checked(lines, audits, "originalDependencies",
             f"recovered.map {ORIGINALS}.Reconstruction.dependencies = some {dependencies}",
             "CALIBRATED_STRATIGRAPHIC_DEPENDENCIES")
    proofs = [_emit_phase(lines, audits, phase, modes, finding, raw_modes, budget) for phase in phases]
    affine._emit_original_claim(lines, audits, phases, *inputs, outer,
                                module=ORIGINALS, namespace=NAMESPACE, phase_proofs=proofs)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    modules = list(dict.fromkeys([*physical.MODULES, affine.CELLS, affine.DATES, affine.ORIGINALS, ORIGINALS]))
    methods = list(dict.fromkeys([*physical.METHODS, affine.DATES + ".reconstruct_sound",
                                 ORIGINALS + ".restrict_fits_iff", ORIGINALS + ".plan_complete"]))
    helpers = (affine, affine.field, affine.forward, joint, physical, physical.inverse, aggregate,
               calibrated_stratigraphic_history, calibrated_proxy_history, chronology_proxy, joint_chronology,
               calibrated_history_projection, chronology_projection, closed_intervals, wire_document_native,
               feasibility, projection)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)],
                                source_limit=budget.limits.bytes)
    exact = finding["result_kind"] == "exact-attainable-set"
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "module_lock_sha256": lock, "adopted_request_sha256": adopted_digest, "finding": finding,
            "original_chronology_rows_kernel_checked": True, "calibration_original_bytes_kernel_checked": True,
            "calibration_domain_coverage_kernel_checked": True, "branch_projections_kernel_checked": True,
            "identified_target_set_kernel_checked": exact, "target_enclosure_kernel_checked": not exact,
            "published_dependencies_kernel_checked": True,
            "heldout_target_projection_kernel_checked": "heldout_validation" in finding,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "scientific_qualification_established": False, "native": native}
