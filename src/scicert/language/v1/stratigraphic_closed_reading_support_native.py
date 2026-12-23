"""Check closed-support witnesses and exclusions against original signed readings."""
from scicert.core.errors import require
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.packages.earth_science import stratigraphic_closed_reading_support as support

from . import calibrated_projection_native as projection
from . import joint_identification_native as joint
from . import stratigraphic_predictive_native as predictive
from .calibrated_posterior_native import _band, _q

MODULE = "SciCert.UQ.StratigraphicClosedReadingSupport"
METHODS = (MODULE + ".Outcome.sound", MODULE + ".sound")
TARGET = "SciCert.UQ.StratigraphicClosedTarget"
TARGET_METHODS = (TARGET + ".sound", TARGET + ".exact_iff")
NARROWING = "SciCert.UQ.StratigraphicTargetNarrowing"
NARROWING_METHODS = (NARROWING + ".subset", NARROWING + ".decision_sound", NARROWING + ".sound")
TARGET_REPORT = "publishedClosedTarget"
BINDING = "STRATIGRAPHIC_CLOSED_READING_SUPPORT_NATIVE_BINDING"


def _trees(lines, certificates, label, budget):
    require(type(certificates) is list, BINDING)
    trees = []
    for cell, (prior, multipliers, raw) in enumerate(certificates):
        if raw is None:
            trees.append("(.exclude " + feasibility._numbers(multipliers, budget) + ")")
        else:
            ordered = sorted(raw["channels"], key=lambda name: (len(raw["channels"][name]["nominal_bands"]), name))
            trees.append(projection._tree(lines, f"ClosedSupport{label}Cell{cell}", prior, raw, ordered, budget))
    return joint._list(trees)


def _outcome(lines, item, certificates, index, budget, outer_term):
    status = item.get("status")
    if status == "robust-fit":
        require(item.keys() == {"status", "witness"} and certificates is None, BINDING)
        point = item["witness"]
        require(point.keys() == {"dated_cell", "physical_coordinates"}
                and type(point["dated_cell"]) is int and point["dated_cell"] >= 0
                and len(point["physical_coordinates"]) == 2, BINDING)
        coordinates = joint._list(_q(x, budget) for x in point["physical_coordinates"])
        return f".robustFit {point['dated_cell']} {coordinates}"
    require(item.keys() == {"status"}, BINDING)
    if status == "unresolved":
        require(certificates is None, BINDING)
        return ".unresolved"
    require(status == "excluded" and type(certificates) is list, BINDING)
    if outer_term is None:
        outer_term = _trees(lines, certificates, str(index), budget)
    return ".excluded " + outer_term


def _bracket(bounds, budget):
    require(bounds.keys() == {support.LOWER, support.UPPER, "exact"}
            and bounds["exact"] is (bounds[support.LOWER] == bounds[support.UPPER]), BINDING)
    lower, upper = (joint._list(_band(band, budget) for band in bounds[key]) for key in (support.LOWER, support.UPPER))
    return f"⟨{lower},{upper}⟩"


def _projection(lines, key, certificates, bounds, label, budget):
    inner, outer = certificates
    outer_term = _trees(lines, outer, label + "Upper", budget)
    inner_term = "none" if inner is None else f"some {_trees(lines, inner, label + 'Lower', budget)}"
    report = f"⟨{key},⟨{inner_term},{outer_term}⟩,{_bracket(bounds, budget)}⟩"
    return report, outer_term, f"({key},{str(bounds['exact']).lower()})"


def emit(lines, audits, report, certificates, original_worlds, budget, theorem, namespace):
    project_target, compare_target = support.TARGET in report, support.NARROWING in report
    fields, raw_fields = {"law", "worlds"}, {"support"}
    if project_target:
        fields.add(support.TARGET)
        raw_fields.add("target")
    if compare_target:
        require(project_target, BINDING)
        fields.add(support.NARROWING)
        raw_fields.add("baseline")
    require(report.keys() == fields and report["law"] == support.LAW
            and report["worlds"].keys() == certificates.keys() == original_worlds.keys(), BINDING)
    rows, projections, world_exact = [], [], []
    baseline, baseline_exact = [], []
    for archive, worlds in sorted(report["worlds"].items()):
        require(worlds.keys() == certificates[archive].keys() == original_worlds[archive].keys(), BINDING)
        for world, outcome in sorted(worlds.items()):
            stored = certificates[archive][world]
            require(stored.keys() == raw_fields, BINDING)
            key = f"({joint._string(archive)},{joint._string(world)})"
            outer_term = None
            if project_target:
                require(stored["support"] is None or stored["support"] == stored["target"][1], BINDING)
                label = str(len(rows))
                term, outer_term, exact = _projection(lines, key, stored["target"], outcome[support.TARGET], label, budget)
                projections.append(term)
                world_exact.append(exact)
                outcome = {k: v for k, v in outcome.items() if k != support.TARGET}
            if compare_target:
                term, _, exact = _projection(
                    lines, key, stored["baseline"], outcome[support.BASELINE], f"Baseline{len(rows)}", budget)
                baseline.append(term)
                baseline_exact.append(exact)
                outcome = {k: v for k, v in outcome.items() if k != support.BASELINE}
            verdict = _outcome(lines, outcome, stored["support"], len(rows), budget, outer_term)
            rows.append(f"({key},{verdict})")
    published = "publishedClosedReadingSupport"
    lines.append(f"def {published} : {MODULE}.Reports := {joint._list(rows)}")
    release, phase = predictive.RELEASED_READINGS, predictive.DATE_PHASE
    replay = f"{predictive.UPDATE}.replay s {release} {phase}"
    checked = f"recovered.bind (fun s => ({replay}).map (fun rs => {MODULE}.checked rs {published})) = some true"
    theorem(lines, audits, "closedReadingSupportChecked", checked)
    name = "closedReadingSupportSound"
    sound = (f"(∀ (s : {predictive.ORIGINALS}.Reconstruction) (rs : List {predictive.UPDATE}.Replay), "
             f"recovered = some s → {replay} = some rs → {MODULE}.Sound s {release} {phase} rs {published})")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s rs hs hr",
        f"  exact {MODULE}.sound hr (by simpa [hs,hr] using closedReadingSupportChecked)",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    claims = [("closedReadingSupportChecked", checked), (name, sound)]
    if project_target:
        claims.extend(_emit_target(lines, audits, report[support.TARGET], projections, world_exact, release, phase,
                                   replay, budget, theorem, namespace))
    if compare_target:
        claims.extend(_emit_narrowing(lines, audits, report[support.NARROWING], baseline, baseline_exact, release, phase,
                                      replay, budget, theorem, namespace))
    return claims


def _emit_target(lines, audits, bounds, projections, world_exact, release, phase, replay, budget, theorem, namespace):
    published = TARGET_REPORT
    lines.append(f"def {published} : {TARGET}.Reports := {joint._list(projections)}")
    checked = f"recovered.bind (fun s => ({replay}).map (fun rs => {TARGET}.checked rs {published})) = some true"
    exact = str(bounds["exact"]).lower()
    claims = [
        ("closedTargetChecked", checked),
        ("closedTargetAggregate", f"{TARGET}.aggregate {published} = {_bracket(bounds, budget)}"),
        ("closedTargetAggregateExact", f"({TARGET}.aggregate {published}).exact = {exact}"),
        ("closedTargetWorldExact", f"{published}.map (fun p => (p.id,p.bounds.exact)) = {joint._list(world_exact)}"),
    ]
    for name, statement in claims:
        theorem(lines, audits, name, statement)
    name = "closedTargetSound"
    sound = (f"(∀ (s : {predictive.ORIGINALS}.Reconstruction) (rs : List {predictive.UPDATE}.Replay), "
             f"recovered = some s → {replay} = some rs → {TARGET}.Sound s {release} {phase} rs {published})")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s rs hs hr",
        f"  exact {TARGET}.sound hr (by simpa [hs,hr] using closedTargetChecked)",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    return [*claims, (name, sound)]


def _emit_narrowing(lines, audits, report, projections, world_exact, release, phase, replay, budget, theorem, namespace):
    status = report["status"]
    if status == "strictly-narrowed":
        require(report.keys() == {"status", "baseline", "excluded_target"}, BINDING)
        verdict = f".narrowed {_q(report['excluded_target'], budget)}"
    else:
        terms = {"baseline-empty": ".baselineEmpty", "unchanged": ".unchanged", "unresolved": ".unresolved"}
        require(report.keys() == {"status", "baseline"} and status in terms, BINDING)
        verdict = terms[status]
    before = "publishedClosedTargetBaseline"
    decision = "publishedClosedTargetDecision"
    lines.extend([
        f"def {before} : {TARGET}.Reports := {joint._list(projections)}",
        f"def {decision} : {NARROWING}.Decision := {verdict}",
    ])
    aggregate = f"({TARGET}.aggregate {before})"
    checked = (f"recovered.bind (fun s => ({replay}).map (fun rs => "
               f"{TARGET}.checked (rs.map {NARROWING}.baseline) {before})) = some true")
    bounds = report["baseline"]
    claims = [
        ("closedTargetBaselineChecked", checked),
        ("closedTargetBaselineAggregate", f"{aggregate} = {_bracket(bounds, budget)}"),
        ("closedTargetBaselineExact", f"{aggregate}.exact = {str(bounds['exact']).lower()}"),
        ("closedTargetBaselineWorldExact", f"{before}.map (fun p => (p.id,p.bounds.exact)) = {joint._list(world_exact)}"),
        ("closedTargetDecisionChecked", f"{decision}.checked {aggregate} ({TARGET}.aggregate {TARGET_REPORT}) = true"),
    ]
    for name, statement in claims:
        theorem(lines, audits, name, statement)
    name = "closedTargetNarrowingSound"
    sound = (f"(∀ (s : {predictive.ORIGINALS}.Reconstruction) (rs : List {predictive.UPDATE}.Replay), "
             f"recovered = some s → {replay} = some rs → "
             f"{NARROWING}.Sound s {release} {phase} rs {before} {TARGET_REPORT} {decision})")
    lines.extend([
        f"theorem {name} : {sound} := by", "  intro s rs hs hr",
        f"  exact {NARROWING}.sound hr (by simpa [hs,hr] using closedTargetBaselineChecked)",
        "    (by simpa [hs,hr] using closedTargetChecked) closedTargetDecisionChecked",
        f"#print axioms {name}",
    ])
    audits.append(f"{namespace}.{name}")
    return [*claims, (name, sound)]
