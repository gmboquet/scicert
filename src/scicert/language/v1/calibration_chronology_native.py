"""Certify the registered joint posterior from original study and child inputs."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibration_chronology_attainment as attainment
from scicert.evidence import calibration_chronology_posterior as evidence, calibration_mixture_posterior as mixture
from scicert.packages.evidence import original_bytes
from . import calibrated_posterior_native as polygon, calibration_chronology_cells_native as cells
from . import coupled_chronology_forecast_native as forecasts, coupled_chronology_native as chronology
from . import coupled_chronology_order_native as ordering, coupled_component_native as component
from . import coupled_chronology_joint_forecast_native as rectangles
from . import coupled_history_native as flow, coupled_predictive_native as predictive
from . import joint_identification_native as joint


FORMAT = "scicert-native-coupled-calibration-mixture-posterior/4"
JOINT_FORMAT = "scicert-native-coupled-calibration-mixture-posterior/6"
NAMESPACE = "SciCertCalibrationChronology"
ORIGINALS = "SciCert.UQ.CalibrationChronologyOriginals"
SOURCES = "SciCert.UQ.CalibrationChronologySources"
JOINT_ORIGINALS = "SciCert.UQ.CalibrationChronologyJointOriginals"
FAMILY = "SciCert.UQ.CalibrationChronologyFamily"
RANGE = "SciCert.UQ.CalibrationChronologyAttainment"
MIXTURE = "SciCert.UQ.CalibrationChronologyMixture"
CONTEXT = "SciCert.UQ.CalibratedSensitivityOriginals"
BINDING = "CALIBRATION_CHRONOLOGY_NATIVE_BINDING"
ORIGINAL_THEOREM = "originalJointCalibrationChronology"
RECTANGLE_CLAIM = "original_joint_chronology_rectangle_kernel_checked"
ORDER_CLAIM = "original_joint_chronology_order_kernel_checked"
FAMILY_CLAIM = "original_joint_chronology_prior_family_kernel_checked"
FAMILY_POSITIVE = "joint_chronology_prior_family_positive_support_kernel_checked"
FAMILY_THEOREM = "originalJointChronologyPriorFamily"
RANGE_THEOREM = "originalJointChronologyProbabilityRange"
RANGE_CLAIM = "original_joint_chronology_probability_range_kernel_checked"
RANGE_EXACT = "exact_joint_chronology_probability_range_kernel_checked"
RANGE_AUDITS = ("rangeRequested", "rangeWitnesses", "rangeBoundsChecked", "rangeExactFlag", RANGE_THEOREM)
FAMILY_AUDITS = ("familyRequested", "familyWeights", "familyGenerators", "familyEvidence", "familyHulls",
                 "familyStatus", "familyKind", "familyPositiveSupport", FAMILY_THEOREM)
CLAIMS = ("original_joint_calibration_chronology_prior_kernel_checked",
          "original_calibration_world_window_masses_kernel_checked",
          "original_joint_calibration_chronology_probabilities_kernel_checked")
AUDITS = ("parentRegistration", "validPriorTables", "publishedScenarios", "publishedHulls", "publishedKind",
          "sourceCellsMatch", "originalCellRoster", ORIGINAL_THEOREM)


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, proposition):
    lines.append(f"theorem {name} : {proposition} := " + kernel_decision(proposition, BINDING))
    _audit(lines, audits, name)


def _key(calibration, world, mode):
    return "⟨" + ",".join(map(joint._string, (calibration, world, mode))) + "⟩"


def _keys(finding):
    return [(c, w, m) for c in sorted(finding["calibrations"]) for w in sorted(finding["worlds"])
            for m in sorted(finding["chronology_modes"])]


def _register(lines, audits, finding, budget):
    roster = [joint._list(map(joint._string, sorted(finding[field])))
              for field in ("calibrations", "worlds", "chronology_modes")]
    rectangle = finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT
    forecast = rectangle or "future_reading" in finding
    roster.extend((str(forecast).lower(), str(evidence.ORDER_QUERY in finding).lower()))
    keys = _keys(finding)

    def table(row):
        prior = row["prior"]
        return joint._list(f"({_key(c, w, m)},{polygon._q(prior[c][w][m], budget)})" for c, w, m in keys)

    protocol, target = map(joint._string, (finding["protocol_digest"], finding["target_id"]))
    base = "q.base" if rectangle else "q"
    originals = JOINT_ORIGINALS if rectangle else ORIGINALS
    lines.extend([
        f"abbrev Materials := {CONTEXT}.Materials",
        f"def publishedRoster : {MIXTURE}.Roster := ⟨{','.join(roster)}⟩",
        f"def publishedPriors : List (String × {MIXTURE}.Prior) := {polygon._quoted_map(finding['posteriors'], table)}",
        f"def registered (r : Value) (docs : Materials) := {originals}.registration r docs {protocol} {target}",
        f"def declared (r : Value) (docs : Materials) := (registered r docs).map (fun q => (q.roster,{base}.priors))",
        "def selectedChild (r : Value) (docs : Materials) (label : String) : Option (Value × Materials) := do",
        "  let reg ← registered r docs",
    ])
    if rectangle:
        lines.append(f"  {JOINT_ORIGINALS}.selectedChild reg r docs label")
    else:
        lines.extend([
            "  let wrapper ← reg.calibrations.lookup label",
            f"  let child ← {ORIGINALS}.childRequest reg r label",
            f"  let original ← {CONTEXT}.inputsForRequest docs reg.target wrapper child (some reg.physical)",
            "  let inputs := [(wrapper,original.wrapper),(reg.physical,original.model)] ++ original.curves ++",
            "    original.readings ++ original.laws",
            "  return (child,inputs.stableSort (fun a b => a.1 ≤ b.1))",
        ])
    _checked(lines, audits, "parentRegistration",
             "declared requestValue originalValues = some (publishedRoster,publishedPriors)")


def _query_values(values, finding, budget, *, prefix="", suffix=""):
    quoted = joint._string

    def get(field):
        return values[prefix + field + suffix]

    target = get("target_event_probability")
    if target is None:
        return "none"

    def band(value):
        return polygon._band(value, budget)

    fields = [f"(.target,{band(target)})"]
    if finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT:
        fields.append(f"(.forecast,{band(get(evidence.JOINT_PROBABILITY))})")
    elif "future_reading" in finding:
        fields.append(f"(.forecast,{band(get('future_reading_probability'))})")
    if evidence.ORDER_QUERY in finding:
        orders = get(evidence.ORDER_PROBABILITIES)
        fields.extend(f"(.order .{direction},{band(orders[label])})"
                      for direction, label in zip(ordering.DIRECTIONS, evidence.ORDER_OUTPUTS.values(), strict=True))
    for query, field in (("calibration", "calibration_probabilities"),
                         ("world", "world_probabilities"), ("mode", "chronology_mode_probabilities")):
        fields.extend(f"(.{query} {quoted(name)},{band(value)})"
                      for name, value in sorted(get(field).items()))
    rows = get("joint_probabilities")
    fields.extend(f"(.pair {quoted(c)} {quoted(w)},{band(value)})"
                  for c, block in sorted(rows.items()) for w, value in sorted(block.items()))
    rows = get("joint_chronology_probabilities")
    fields.extend(f"(.triple {_key(c, w, m)},{band(rows[c][w][m])})" for c, w, m in _keys(finding))
    return f"(some {joint._list(fields)})"


def _reports(lines, audits, finding, budget):
    rows = finding["component_masses"]
    row_terms = []
    for c, w, m in _keys(finding):
        row = rows[c][w][m]
        cell = cells.cell_term(row["prior_volume_fraction"], row["conditional_masses"], budget)
        row_terms.append(f"({_key(c,w,m)},{cell})")

    reports = polygon._quoted_map(finding["posteriors"], lambda record: _view(record, finding, budget))
    hulls = _query_values(finding, finding, budget, suffix="_over_priors")
    lines.extend([
        f"def publishedRows : List {MIXTURE}.Row := {joint._list(row_terms)}",
        f"def expectedScenarios : {MIXTURE}.Reports := {reports}",
        f"def expectedHulls : Option (List ({MIXTURE}.Query × (ℚ × ℚ))) := {hulls}",
        f"def expectedKind : String := {joint._string(finding['result_kind'])}",
        f"def expectedValid : Bool := {MIXTURE}.valid publishedRoster publishedRows publishedPriors",
        f"def recomputed := {MIXTURE}.reports publishedRoster publishedRows publishedPriors",
    ])
    _checked(lines, audits, "validPriorTables", "expectedValid = true")
    _checked(lines, audits, "publishedScenarios", "recomputed = expectedScenarios")
    _checked(lines, audits, "publishedHulls", f"{MIXTURE}.hulls publishedRoster recomputed = expectedHulls")
    _checked(lines, audits, "publishedKind", f"{MIXTURE}.kind recomputed = expectedKind")


def _view(record, finding, budget):
    return (f"⟨{joint._string(record['status'])},{polygon._band(record['evidence'], budget)},"
            f"{_query_values(record, finding, budget)}⟩")


def _family(lines, audits, finding, budget, *, refined=False):
    rectangle = finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT
    sources = cells.JOINT_MODULE if rectangle else SOURCES
    family = "q.base.family" if rectangle else "q.family"
    report = polygon._quoted_map(finding["family_generators"], lambda record: _view(record, finding, budget))
    hulls = _query_values(finding, finding, budget, prefix="family_")
    evidence_band = polygon._optional(finding["family_evidence"], lambda value: polygon._band(value, budget))
    status, kind = map(joint._string, (finding["family_status"], finding["family_result_kind"]))
    positive = str(finding["family_result_kind"] == "outer-enclosure").lower()
    lines.extend([
        f"def issuedGenerators : {MIXTURE}.Reports := {report}",
        f"def issuedFamilyEvidence : Option (ℚ × ℚ) := {evidence_band}",
        f"def issuedFamilyHulls : Option (List ({MIXTURE}.Query × (ℚ × ℚ))) := {hulls}",
        f"def computedFamily := {FAMILY}.generators publishedRoster publishedRows publishedPriors",
    ])
    _checked(lines, audits, "familyRequested", f"(registered requestValue originalValues).map (fun q => {family}) = some true")
    _checked(lines, audits, "familyWeights", f"{FAMILY}.rowWeights publishedPriors publishedRows = true")
    _checked(lines, audits, "familyGenerators", "computedFamily = issuedGenerators")
    _checked(lines, audits, "familyEvidence", f"{FAMILY}.evidenceHull computedFamily = issuedFamilyEvidence")
    _checked(lines, audits, "familyHulls", f"{FAMILY}.familyHulls publishedRoster computedFamily = issuedFamilyHulls")
    _checked(lines, audits, "familyStatus", f"{FAMILY}.familyStatus computedFamily = {status}")
    _checked(lines, audits, "familyKind", f"{FAMILY}.resultKind computedFamily = {kind}")
    _checked(lines, audits, "familyPositiveSupport", f"{FAMILY}.hasPositive computedFamily = {positive}")
    lines.extend([
        f"theorem {FAMILY_THEOREM} : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
        "    documentsMatch originalBytes docs ∧ declared req docs = some (publishedRoster,publishedPriors) ∧",
        f"    (registered req docs).map (fun q => {family}) = some true ∧ originalRows req docs ∧",
        f"    computedFamily = issuedGenerators ∧ {FAMILY}.evidenceHull computedFamily = issuedFamilyEvidence ∧",
        f"    {FAMILY}.familyHulls publishedRoster computedFamily = issuedFamilyHulls ∧",
        f"    {FAMILY}.familyStatus computedFamily = {status} ∧ {FAMILY}.resultKind computedFamily = {kind} ∧",
        "    (∀ measure, represents req docs measure →",
        f"      {FAMILY}.Sound publishedRoster publishedRows publishedPriors measure) := by",
        "  refine ⟨requestValue,originalValues,requestValid,?_,parentRegistration,familyRequested,originalCellRoster,",
        "    familyGenerators,familyEvidence,familyHulls,familyStatus,familyKind,?_⟩",
        "  · exact originalsMatch",
        "  · intro measure physical",
        "    have bounds := physical.2" if refined else
        f"    have bounds := {sources}.row_bounds _ publishedRoster publishedRows originalCellRoster measure physical",
        f"    exact {FAMILY}.sound publishedRoster publishedRows publishedPriors measure validPriorTables familyWeights bounds",
    ])
    _audit(lines, audits, FAMILY_THEOREM)


def _range_selector(query):
    quantity = query["quantity"]
    if quantity == "joint_chronology":
        return ".triple " + _key(query["calibration"], query["world"], query["component"])
    if quantity == "temporal_order":
        directions = dict(zip(evidence.ORDER_OUTPUTS.values(), ordering.DIRECTIONS, strict=True))
        return ".order ." + directions[query["direction"]]
    alternatives = {"target_event": ".target", "future_reading": ".forecast", "calibration": ".calibration",
                    "world": ".world", "chronology_mode": ".mode", "joint": ".pair"}
    _, selectors = attainment.QUANTITIES[quantity]
    return " ".join([alternatives[quantity], *(joint._string(query[key]) for key in selectors)])


def _range(lines, audits, finding, budget, *, refined=False):
    bounds = finding["probability_range"]
    exact = str(bounds["exact"]).lower()
    status = joint._string(finding["probability_range_status"])
    inner, outer = bounds["attainable_lower_bound"], bounds["attainable_upper_bound"]
    for intervals in (inner, outer):
        require(type(intervals) is list and len(intervals) <= 1, BINDING)

    def wire(intervals):
        return "none" if not intervals else "(some " + polygon._band(intervals[0], budget) + ")"

    witnesses = finding["probability_range_witnesses"]
    indices = {label: i for i, label in enumerate(sorted(finding["posteriors"]))}
    named, anchors = "none", "none"
    if witnesses is not None:
        require(set(witnesses) == {"lower", "upper"} and all(label in indices for label in witnesses.values()), BINDING)
        left, right = witnesses["lower"], witnesses["upper"]
        named = f"some ({joint._string(left)},{joint._string(right)})"
        anchors = f"some (⟨{indices[left]},by decide⟩,⟨{indices[right]},by decide⟩)"
    lines.extend([
        f"def rangeQuery : {MIXTURE}.Query := {_range_selector(finding[attainment.FIELD])}",
        f"def rangeReport : {RANGE}.Report := ⟨{wire(inner)},{wire(outer)},{exact},{status}⟩",
        f"def rangeAnchors : Option ({RANGE}.Anchors publishedPriors.length) := {anchors}",
        f"def rangeNames : Option (String × String) := {named}",
    ])
    _checked(lines, audits, "rangeRequested",
             "(registered requestValue originalValues).bind (fun q => q.probabilityQuery) = some rangeQuery")
    _checked(lines, audits, "rangeWitnesses", f"{RANGE}.names publishedPriors rangeAnchors = rangeNames")
    _checked(lines, audits, "rangeBoundsChecked",
             f"{RANGE}.checked publishedRoster publishedRows publishedPriors rangeQuery rangeAnchors rangeReport = true")
    _checked(lines, audits, "rangeExactFlag", f"rangeReport.exact = {exact}")
    lines.extend([
        f"theorem {RANGE_THEOREM} : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
        "    documentsMatch originalBytes docs ∧ declared req docs = some (publishedRoster,publishedPriors) ∧",
        "    (registered req docs).map (fun q => q.family) = some true ∧ originalRows req docs ∧",
        "    (registered req docs).bind (fun q => q.probabilityQuery) = some rangeQuery ∧",
        f"    {RANGE}.names publishedPriors rangeAnchors = rangeNames ∧ rangeReport.exact = {exact} ∧",
        "    (∃ measure, represents req docs measure) ∧",
        "    (∀ measure, represents req docs measure →",
        f"      {RANGE}.Sound publishedRows publishedPriors measure rangeQuery rangeReport) := by",
        "  refine ⟨requestValue,originalValues,requestValid,originalsMatch,parentRegistration,familyRequested,",
        "    originalCellRoster,rangeRequested,rangeWitnesses,rangeExactFlag,?_,?_⟩",
        *(["  · exact sharedMeasure"] if refined else [f"  · apply {SOURCES}.all_original _ _ (by decide)",
            "    intro row member",
            "    obtain ⟨input,bound,valid,_,_⟩ := originalCellRoster row member",
            "    exact ⟨input,bound,valid⟩"]),
        "  · intro measure physical",
        "    have bounds := physical.2" if refined else
        f"    have bounds := {SOURCES}.row_bounds _ publishedRoster publishedRows originalCellRoster measure physical",
        f"    have solved := {FAMILY}.sound publishedRoster publishedRows publishedPriors measure validPriorTables familyWeights bounds",
        f"    exact {RANGE}.sound publishedRoster publishedRows publishedPriors measure solved rangeQuery rangeAnchors rangeReport rangeBoundsChecked",
    ])
    _audit(lines, audits, RANGE_THEOREM)


def _scope(index):
    return f"Calibration{index}.{flow.NAMESPACE}"


def _sources(lines, audits, finding, axes):
    labels = sorted(finding["calibrations"])
    rectangle = finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT
    inputs = cells.JOINT_MODULE if rectangle else cells.MODULE
    flags = ("input.fit.ordered = publishedRoster.ordered" if rectangle else
             "input.forecast.isSome = publishedRoster.predictive ∧ input.ordered = publishedRoster.ordered")
    parts, branches = [], []
    for i, label in enumerate(labels):
        child = _scope(i)
        quoted = joint._string(label)
        lines.extend([
            f"theorem selectedChild{i} : selectedChild requestValue originalValues {quoted} = "
            f"some ({child}.requestValue,{child}.originalValues) := by",
            "  apply SciCert.Wire.equalSome (SciCert.Wire.sameDocumentBatch 64)",
            "  decide +kernel",
        ])
        _audit(lines, audits, f"selectedChild{i}")
        parts.append(f"({child}.publishedWindowCells.map fun x => (⟨{quoted},x.1.1,x.1.2⟩,x.2))")
        start = "if" if i == 0 else "else if"
        branches.extend([f"  {start} row.1.calibration = {quoted} then",
                         f"    {child}.recoveredWindowCell child materials row.1.world row.1.mode"])
    source_rows = "[]"
    for part in reversed(parts):
        source_rows = f"{part} ++ ({source_rows})"
    lines.extend([
        f"def recoveredCell (r : Value) (docs : Materials) (row : {MIXTURE}.Row) : Option ({inputs}.Inputs {axes}) := do",
        "  let (child,materials) ← selectedChild r docs row.1.calibration",
        *branches,
        "  else none",
        f"def sourceRows : List {MIXTURE}.Row := {source_rows}",
    ])
    _checked(lines, audits, "sourceCellsMatch", "sourceRows = publishedRows")
    lines.extend([
        f"def originalRows (r : Value) (docs : Materials) : Prop := ∀ row ∈ publishedRows,",
        "  ∃ input, recoveredCell r docs row = some input ∧ input.Sound row.2 ∧",
        f"    {flags}",
        "theorem originalCellRoster : originalRows requestValue originalValues := by",
        "  intro row member",
        "  rw [← sourceCellsMatch] at member",
        "  unfold sourceRows at member",
    ])
    for i, _ in enumerate(labels):
        child = _scope(i)
        lines.extend([
            "  rcases List.mem_append.mp member with chosen | member",
            "  · obtain ⟨slot,present,rfl⟩ := List.mem_map.mp chosen",
            f"    obtain ⟨input,found,proved⟩ := {child}.{cells.AUDIT} slot present",
            "    refine ⟨input,?_,proved,?_⟩",
            f"    · simpa [recoveredCell,selectedChild{i}] using found",
            f"    · exact {child}.{cells.WINDOW_FLAGS} _ _ _ _ _ found",
        ])
    lines.append("  cases member")
    _audit(lines, audits, "originalCellRoster")


def _original(lines, audits, documents, *, rectangle=False):
    sources = cells.JOINT_MODULE if rectangle else SOURCES
    lines.extend([
        "def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
        "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
        "theorem originalsMatch : documentsMatch originalBytes originalValues := by",
        "  " + documents.removeprefix("  · "),
        "def represents (r : Value) (docs : Materials) (m : " + MIXTURE + ".Masses) : Prop :=",
        f"  {sources}.Represents (recoveredCell r docs) publishedRows m",
        f"theorem {ORIGINAL_THEOREM} : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
        "    documentsMatch originalBytes docs ∧ declared req docs = some (publishedRoster,publishedPriors) ∧",
        "    originalRows req docs ∧ recomputed = expectedScenarios ∧",
        f"    {MIXTURE}.hulls publishedRoster recomputed = expectedHulls ∧ {MIXTURE}.kind recomputed = expectedKind ∧",
        "    (∃ measure, represents req docs measure) ∧",
        "    (∀ measure, represents req docs measure → ∀ name p, (name,p) ∈ publishedPriors →",
        f"      {MIXTURE}.ViewSound publishedRoster publishedRows p measure ({MIXTURE}.scenario publishedRoster publishedRows p) ∧",
        f"      ∀ query ∈ publishedRoster.queries, {MIXTURE}.RatioSound ({MIXTURE}.hull recomputed query)",
        f"        ({MIXTURE}.numerator publishedRows p measure query) ({MIXTURE}.trueMass publishedRows p measure .evidence)) := by",
        "  refine ⟨requestValue,originalValues,requestValid,?_,parentRegistration,originalCellRoster,",
        "    publishedScenarios,publishedHulls,publishedKind,?_,?_⟩",
        "  · exact originalsMatch",
        f"  · apply {sources}.all_original _ _ (by decide)",
        "    intro row member",
        "    obtain ⟨input,bound,sound,_⟩ := originalCellRoster row member" if rectangle else
        "    obtain ⟨input,bound,sound,_,_⟩ := originalCellRoster row member",
        "    exact ⟨input,bound,sound⟩",
        "  · intro measure physical",
        f"    have bounds := {sources}.row_bounds _ publishedRoster publishedRows originalCellRoster measure physical",
        f"    exact {MIXTURE}.posterior_sound publishedRoster publishedRows publishedPriors measure validPriorTables bounds",
    ])
    _audit(lines, audits, ORIGINAL_THEOREM)


def imports(finding, children, *, decision=None, aggregates=True):
    if decision is not None:
        from . import calibration_probability_decision_native as grading
        require(attainment.FIELD in finding, grading.BINDING)
    ordered = evidence.ORDER_QUERY in finding
    rectangle = finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT
    return [f"import {wire_document_native.MODULE}", f"import {SOURCES}", f"import {ORIGINALS}",
            *([f"import {JOINT_ORIGINALS}", f"import {cells.JOINT_MODULE}", f"import {rectangles.MODULE}"]
              if rectangle else []),
            f"import {chronology.POSTERIOR_LAW}",
            *([f"import {FAMILY}"] if aggregates and "prior_family" in finding else []),
            *([f"import {RANGE}"] if aggregates and attainment.FIELD in finding else []),
            *([f"import {grading.CHRONOLOGY_MODULE}"] if decision is not None else []),
            *(f"import {module}" for module in component.MODULES[1:] if ordered and not rectangle),
            *([f"import {forecasts.MODULE}", f"import {forecasts.ORIGINALS}"] if "future_reading" in finding else []),
            f"import {flow.MEAN_RATE}", f"import {flow.SIGNALS}", f"import {flow.TREND_ORIGINALS}",
            *flow.product_imports(child["ode_traces"] for child in children.values()), f"import {flow.union.MODULE}"]


def render_body(lines, request, finding, children, docs, budget, *, decision=None, shared=None, aggregates=True):
    require(finding["format"] in (mixture.CHRONOLOGY_RESULT, mixture.CHRONOLOGY_JOINT_RESULT)
            and children.keys() == finding["calibrations"].keys(), BINDING)
    rectangle = finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT
    q = decode(request, budget.limits)
    _, active = evidence._read_priors(q["joint_priors"], finding["calibrations"], finding["worlds"],
                                     finding["chronology_modes"], budget)
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire", "set_option maxRecDepth 50000",
                  "set_option maxHeartbeats 18000000"])
    audits = []
    ordered = evidence.ORDER_QUERY in finding
    if shared is None:
        names = flow.window_history_native.capture(lines, audits, NAMESPACE, request, docs, budget)
        shared = {pin: (f"{NAMESPACE}.{name}", docs[pin]) for pin, name in names.items()}
    else:
        require(shared.keys() == docs.keys() and all(shared[pin][1] == docs[pin] for pin in docs), BINDING)
        names = {pin: shared[pin][0] for pin in docs}
        code, claims = wire_document_native.render_document("request", request, source_limit=lines.remaining)
        lines.extend(code)
        audits.extend(f"{NAMESPACE}.{claim}" for claim in claims)
    original_docs = flow.window_history_native._role(lines, "original", docs, names)
    axes = {tuple(child["nuisance_axes"]) for child in children.values()}
    require(len(axes) == 1, BINDING)
    for i, (label, wrapper) in enumerate(sorted(finding["calibrations"].items())):
        child = children[label]
        child_request = evidence.build_child_request(wrapper, q, finding["worlds"], active, budget)
        require(finding["child_findings"][label]["request_sha256"] == raw_digest(child_request)
                and finding["child_findings"][label]["finding_sha256"] == raw_digest(canonical(child, budget.limits))
                and finding["propagated_error_bounds"][label] == child["propagated_error_bounds"], BINDING)
        if rectangle:
            pins = finding["joint_future_reading_calibrations"][label]
            common = finding[evidence.JOINT_QUERY]
            expected = {**common, "readings": [{**row, "calibration_digest": pins[row["channel"]]}
                                               for row in common["readings"]]}
            require(pins.keys() == {row["channel"] for row in common["readings"]}
                    and child[evidence.JOINT_QUERY] == expected, BINDING)
        if "future_reading" in finding:
            expected = {**finding["future_reading"], "calibration_digest": finding["future_reading_calibrations"][label]}
            require(child["future_reading"] == expected, BINDING)
        code, claims, _ = chronology.render_value(
            {"model_digest": wrapper, "target_id": finding["target_id"]}, child_request, raw_digest(child_request),
            docs, budget, include_imports=False, shared_documents=shared, evaluated=child, certify_windows=True,
            certify_order_windows=ordered)
        lines.extend([f"namespace Calibration{i}", code.rstrip("\n"), f"end Calibration{i}"])
        audits.extend(f"{NAMESPACE}.Calibration{i}.{claim}" for claim in claims)
    _register(lines, audits, finding, budget)
    _reports(lines, audits, finding, budget)
    _sources(lines, audits, finding, len(next(iter(axes))))
    _original(lines, audits, original_docs, rectangle=rectangle)
    if aggregates and "prior_family" in finding:
        _family(lines, audits, finding, budget)
    if aggregates and attainment.FIELD in finding:
        _range(lines, audits, finding, budget)
    if decision is not None:
        from . import calibration_probability_decision_native as grading
        grading.render_chronology(lines, audits, decision, request, finding, budget)
    lines.append(f"end {NAMESPACE}")
    return audits


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibration_mixture_posterior"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    children = {}
    finding = mixture.evaluate_source(selected.value, attachments, request, budget=budget, findings=children)
    if "diagnostic" in finding:
        error = finding["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    docs = {pin: original_bytes(attachments, pin, error_code=BINDING, nonempty=True) for pin in finding["originals"]}
    lines = SourceLines(budget.limits.bytes)
    lines.extend(imports(finding, children, decision=decision))
    audits = render_body(lines, request, finding, children, docs, budget, decision=decision)
    return lines.source(), audits, finding, selected.module_lock_sha256


def proof_requirements(finding, audits, code, *, namespace=NAMESPACE, decision=None, budget=None):
    require(finding["format"] in (mixture.CHRONOLOGY_RESULT, mixture.CHRONOLOGY_JOINT_RESULT)
            and all(f"{namespace}.{audit}" in audits for audit in AUDITS), BINDING)
    rectangle = finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT
    scope = lambda i: f"{namespace}.{_scope(i)}"
    forecast = "future_reading" in finding
    ordered = evidence.ORDER_QUERY in finding
    by_calibration = finding.get("calibration_chains_by_calibration")
    chain_claims = {}
    if by_calibration is not None:
        require(by_calibration.keys() == finding["calibrations"].keys(), BINDING)
    for i, label in enumerate(sorted(finding["calibrations"])):
        require(all(f"{scope(i)}.{name}" in audits for name in (cells.AUDIT, cells.WINDOW_FLAGS,
                    "originalChronologyPosterior", "originalMixtureSound", "sourceMasses", "originalRadii")), BINDING)
        if forecast:
            require(f"{scope(i)}.originalForecastSound" in audits, BINDING)
        if rectangle:
            require(f"{namespace}.selectedChild{i}" in audits
                    and all(f"{scope(i)}.{name}" in audits for name in rectangles.AUDITS), BINDING)
        if ordered:
            theorem = "originalChronologyModeOrder" if rectangle else "originalLabelledModeOrder"
            require(f"{scope(i)}.{theorem}" in audits, BINDING)
        if by_calibration is not None:
            inventory = by_calibration[label]
            checked = flow.physical.inverse.chain_receipt({"calibration_chains": inventory} if inventory else {},
                                                         audits, namespace=scope(i))
            for pin, stages in checked.get("original_calibration_chains", {}).items():
                require(chain_claims.setdefault(pin, stages) == stages, BINDING)
    require(chain_claims == finding.get("calibration_chains", {}), BINDING)
    modules = [*flow.MODULES, "SciCert.Wire.ValueEquality", *polygon.MODULES, *chronology.MODULES,
               cells.MODULE, MIXTURE, ORIGINALS, SOURCES]
    methods = [*flow.METHODS, *polygon.METHODS, *chronology.METHODS, *cells.METHODS, "SciCert.Wire.equalSome",
               MIXTURE + ".posterior_sound", SOURCES + ".all_original", SOURCES + ".row_bounds"]
    helpers = (*flow.HELPERS, flow, polygon, chronology, cells, mixture, evidence, evidence.history,
               evidence.coupled_calibration_sensitivity, evidence.calibrated_originals)
    if forecast:
        modules.extend((*forecasts.MODULES, *predictive.MODULES, *predictive.ANALYTIC_MODULES))
        methods.extend((*forecasts.METHODS, *predictive.METHODS, *predictive.ANALYTIC_METHODS))
        helpers += (forecasts, predictive)
    if rectangle:
        modules.extend((*rectangles.MODULES, JOINT_ORIGINALS, cells.JOINT_MODULE))
        methods.extend((*rectangles.METHODS, *cells.JOINT_METHODS, JOINT_ORIGINALS + ".registration_sources"))
        helpers += (rectangles, rectangles.instruments)
    if ordered and rectangle:
        methods.extend((*ordering.ORDER_METHODS, chronology.PRIOR + ".conditional_order_bounds"))
        helpers += (ordering,)
    if ordered and not rectangle:
        modules.extend(component.MODULES[1:])
        methods.extend((*component.METHODS[1:], *ordering.METHODS, chronology.PRIOR + ".conditional_order_bounds"))
        helpers += (component, ordering)
        if forecast:
            methods.extend((*forecasts.MODE_METHODS, chronology.POSTERIOR_LAW + ".reconstructed_world_mixture_target",
                            chronology.POSTERIOR_LAW + ".reconstructed_world_target_range"))
    family_claims = {}
    if "prior_family" in finding:
        require(all(f"{namespace}.{name}" in audits for name in FAMILY_AUDITS), BINDING)
        modules.append(FAMILY)
        methods.extend(FAMILY + "." + name for name in ("sound", "mixed_prior", "mixed_part_as_weights"))
        family_claims = {FAMILY_CLAIM: True, FAMILY_POSITIVE: finding["family_result_kind"] == "outer-enclosure"}
    range_claims = {}
    if attainment.FIELD in finding:
        require(all(f"{namespace}.{name}" in audits for name in RANGE_AUDITS), BINDING)
        modules.append(RANGE)
        methods.extend((RANGE + ".sound", "SciCert.UQ.ConvexEvidence.attain_between"))
        helpers += (attainment, attainment.calibration_mixture_attainment)
        range_claims = {RANGE_CLAIM: True, RANGE_EXACT: finding["probability_range"]["exact"]}
    decision_claims = {}
    if decision is not None:
        from . import calibration_probability_decision_native as grading
        from scicert.policy import probability_range_decisions
        require(bool(range_claims and family_claims), grading.BINDING)
        modules.extend((grading.MODULE, grading.CHRONOLOGY_MODULE))
        methods.extend(grading.CHRONOLOGY_METHODS)
        helpers += (grading, probability_range_decisions)
        decision_claims = grading.receipt(decision, finding, audits, budget)
    if any(f"import {flow.PRODUCT_MEAN}" == line for line in code.splitlines()):
        modules, methods = flow.with_product_proofs(modules, methods, {"original_bilinear_interaction_kernel_checked": True})
    claims = {**dict.fromkeys(CLAIMS, True), **family_claims, **range_claims,
            **decision_claims,
            **({RECTANGLE_CLAIM: True} if rectangle else {}),
            **({"original_joint_chronology_forecast_kernel_checked": True} if forecast else {}),
            **({ORDER_CLAIM: True} if ordered else {}),
            **({"original_calibration_chains_kernel_checked": True, "original_calibration_chains": chain_claims,
                "original_calibration_chains_by_calibration": by_calibration} if chain_claims else {})}
    return modules, methods, helpers, claims


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    from scicert.core import lean_imports
    from scicert.core.owned_library import ordered_imports

    require(finding["request_sha256"] == adopted_digest, BINDING)
    modules, methods, helpers, claims = proof_requirements(finding, audits, code, decision=decision, budget=budget)
    modules = ordered_imports(installation, modules, budget)
    helpers += (lean_imports,)
    native = check_owned_source(installation, modules, list(dict.fromkeys(methods)), audits, code,
                                proof_path, budget, helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)],
                                source_limit=budget.limits.bytes)
    receipt_format = JOINT_FORMAT if finding["format"] == mixture.CHRONOLOGY_JOINT_RESULT else FORMAT
    return {"format": receipt_format, "binding": binding, "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
            "module_lock_sha256": lock, "finding": finding, "native": native, **claims}
