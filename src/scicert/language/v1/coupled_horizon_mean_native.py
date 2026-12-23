"""Original-input certificates for fitted physical state means on registered windows."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibrated_history_sensitivity, coupled_history, coupled_horizon_mean as evidence
from . import coupled_horizon_mean_worlds as worlds, dissipative_window_native as display
from . import joint_identification_native as joint


FORMAT = "scicert-native-coupled-horizon-mean/1"
SUBWINDOW_FORMAT = "scicert-native-coupled-horizon-mean/2"
NAMESPACE, MODULE, BINDING, CHILD = worlds.NAMESPACE, worlds.MODULE, worlds.BINDING, worlds.CHILD
ORIGINAL_THEOREM = "originalHorizonMean"
SUBWINDOW_THEOREM = "originalSubwindowMean"
SUBWINDOW_READER = "SciCert.UQ.CoupledSubwindowOriginals"
BRACKETS, AT = worlds.BRACKETS, worlds.AT
AFFINE = "SciCert.Statistics.AffineProjection"
flow, polygon = worlds.flow, worlds.polygon


def _request(lines, audits, finding, request, budget, reader):
    syntax, claims = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(syntax)
    audits.extend(f"{NAMESPACE}.{claim}" for claim in claims)
    window = finding["window"]
    pin, target, model = (joint._string(finding[k]) for k in ("model_digest", "target_id", "physical_model"))
    chart = finding["target_coordinate"]
    require(window["time_unit"] == "s" and chart["display_unit"] == finding["unit"], BINDING)
    syntax, claims = wire_document_native.render_document("displayUnit", canonical(chart["chart"], budget.limits),
                                                         source_limit=lines.remaining)
    lines.extend(syntax)
    audits.extend(f"{NAMESPACE}.{claim}" for claim in claims)
    q = lambda x: polygon._q(x, budget)
    roster = joint._list(f"({joint._string(name)},{joint._string(law)})" for name, law in sorted(finding["registered_worlds"].items()))
    curves = joint._list(f"({joint._string(name)},{joint._string(curve)})" for name, curve in sorted(finding["calibrations"].items()))
    lines.extend([
        f"def window : {display.cases.MODULE}.Window := "
        f"⟨{q(window['lower'])},{q(window['upper'])},{joint._string(window['time_datum'])}⟩",
        f"def adopted (req : Value) := {reader}.readWindow req {pin} {target}",
        f"def scale : ℚ := {q(chart['chart']['scale'])}", f"def offset : ℚ := {q(chart['chart']['offset'])}",
        f"def chart : String × ℚ × ℚ := ({joint._string(finding['unit'])},scale,offset)",
        f"def displayChart (docs : {CHILD}.Materials) := {display.MODULE}.displayChart docs {model} {target}",
        f"def registeredWorlds : List (String × String) := {roster}",
        f"def registeredCurves : List (String × String) := {curves}",
        f"def registered (docs : {CHILD}.Materials) : Option Unit := do",
        f"  let .object wrapper ← docs.lookup {pin} | none",
        f'  Fields.literal? {model} (← Fields.field? wrapper "physical_model")',
        '  let curves ← Fields.object? (registeredCurves.map Prod.fst) (← Fields.field? wrapper "calibrations")',
        '  for (name,pin) in registeredCurves do Fields.literal? pin (← Fields.field? curves name)',
        f"  let .object model ← docs.lookup {model} | none",
        f'  let .object probes ← Fields.field? model "probes" | none',
        f'  let .object target ← Fields.field? probes "target" | none',
        f'  Fields.literal? {joint._string(finding["target_state"])} (← Fields.field? target "state")',
        f'  let .object coord ← Fields.field? model "target_coordinate" | none',
        f'  Fields.literal? {joint._string(chart["canonical_meaning"])} (← Fields.field? coord "canonical_meaning")',
        '  let sourceUnit ← SciCert.Scientific.MeasureSource.unit? 256 (← Fields.field? coord "chart")',
        '  let publishedUnit ← SciCert.Scientific.MeasureSource.unit? 256 displayUnitValue',
        '  guard (sourceUnit = publishedUnit)',
        '  let cases ← Fields.object? (registeredWorlds.map Prod.fst) (← Fields.field? model "worlds")',
        '  for (name,digest) in registeredWorlds do',
        '    let row ← Fields.object? ["dynamics"] (← Fields.field? cases name)',
        '    Fields.literal? digest (← Fields.field? row "dynamics")',
        '  return ()',
    ])
    for name, claim in (("adoptedWindow", f"adopted requestValue = some ({finding['steps']},window)"),
                        ("originalRoster", f"registered {CHILD}.originalValues = some ()"),
                        ("originalChart", f"displayChart {CHILD}.originalValues = some chart"), ("positiveScale", "0 < scale")):
        worlds.checked(lines, audits, name, claim)
    lines.append(f"theorem fitRequest : {reader}.setRequest? requestValue = some {CHILD}.requestValue := by rfl")
    worlds.audit(lines, audits, "fitRequest")


def _aggregate(lines, audits, finding, budget):
    names = sorted(finding["worlds"])
    terms = [(f"worldClaim{i} req docs", f"worldClaim{i}Checked") for i in range(len(names))]
    for phase, key, flag in (("prior", "prior_mean", "false"), ("fit", "conditioned_mean", "true")):
        rows, b = phase + "Worlds", phase + "Bounds"
        members = joint._list(f"⟨{joint._string(name)},physical{i} req docs {flag},{b}{i}⟩" for i, name in enumerate(names))
        pred = f"{BRACKETS}.possible ({rows} req docs)"
        rec = finding[key]
        worlds.brackets._bounds(lines, b, rec, budget)
        lines.append(f"def {rows} {worlds.PARAMS} : List {BRACKETS}.Named := {members}")
        at = f"({rows} {AT})"
        worlds.checked(lines, audits, b + "Union", f"{BRACKETS}.aggregate {at} = {b}")
        every = flow.union._every([f"{b}{i}Sound" for i in range(len(names))])
        lines.extend([
            f"theorem {phase}Every : {BRACKETS}.Every (fun r => {BRACKETS}.Brackets r.physical r.bounds) {at} := {every}",
            f"theorem {b}Sound : {BRACKETS}.Brackets ({BRACKETS}.possible {at}) {b} :=",
            f"  {b}Union ▸ {BRACKETS}.aggregate_checked {at} {phase}Every",
        ])
        terms.append((f"{BRACKETS}.aggregate ({rows} req docs) = {b}", b + "Union"))
        terms.extend(worlds.bracket_claim(lines, audits, phase + "Exact", rec, pred, b + "Sound"))
        hull, data = phase + "Hull", finding[key + "_hull"]
        literal = "none" if data is None else "some " + polygon._band(data, budget)
        lines.append(f"def {hull} : Option (ℚ × ℚ) := {literal}")
        claim = f"{display.MODULE}.displayHull scale offset {b}.upper = {hull}"
        worlds.checked(lines, audits, hull + "Checked", claim)
        terms.append((claim, hull + "Checked"))
        enclosure = f"∃ band, {hull} = some band ∧ {AFFINE}.inside ((y-(offset:ℝ))/(scale:ℝ)) band"
        lines.extend([
            f"theorem {phase}Displayed (y : ℝ) (hy : {BRACKETS}.possible {at} y) : {enclosure} := by",
            f"  simpa only [{hull}Checked] using {display.MODULE}.display_encloses scale offset positiveScale {b}.upper y ({b}Sound.2 y hy)",
        ])
        terms.append((f"∀ y, ({pred}) y → {enclosure}", phase + "Displayed"))
        hits = [i for i, n in enumerate(names) if phase == "prior" or finding["worlds"][n]["fit_status"] == "inhabited"]
        if hits:
            i = hits[0]
            lines.extend([
                f"theorem {phase}Inhabited : ∃ y, {BRACKETS}.possible {at} y := by",
                f"  obtain ⟨y,hy⟩ := {phase}Inhabited{i}",
                f"  exact ⟨y,_,{worlds.brackets._member(i)},hy⟩",
            ])
            worlds.audit(lines, audits, phase + "Inhabited")
            terms.append((f"∃ y, ({pred}) y", phase + "Inhabited"))
        elif finding["fit_status"] == "excluded":
            terms.append((f"¬ ∃ y, ({pred}) y", f"{BRACKETS}.empty_range {b}Sound (by decide +kernel)"))
    credited = finding["assessable_conditioned_mean_hull"]
    literal = "none" if credited is None else "some " + polygon._band(credited, budget)
    lines.extend([
        f"def statuses : List String := {joint._list(f'fitStatus{i}' for i in range(len(names)))}",
        f"def fitStatus := {joint._string(finding['fit_status'])}", f"def kind := {joint._string(finding['result_kind'])}",
        f"def creditedHull : Option (ℚ × ℚ) := {literal}",
    ])
    checks = (("statusChecked", f'{BRACKETS}.fitStatus (statuses.any (· == "inhabited")) fitBounds = fitStatus'),
              ("kindChecked", f"{BRACKETS}.kind fitBounds = kind"),
              ("creditedHullChecked", '(if fitStatus = "inhabited" then fitHull else none) = creditedHull'))
    for name, claim in checks:
        worlds.checked(lines, audits, name, claim)
        terms.append((claim, name))
    worlds.conjunction(lines, audits, "meanConclusion", terms)


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_horizon_mean"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    material = {}
    result = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=material)
    if "diagnostic" in result:
        d = result["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    child, raw = material["child"], material["raw"]
    fit = evidence.fit_request(selected.value, result["steps"], budget)
    pin = raw_digest(fit)
    registered = {name: row["dynamics"] for name, row in result["worlds"].items()}
    subwindow = result["format"] == evidence.SUBWINDOW_RESULT
    require((subwindow or result["format"] == evidence.RESULT) and result["request_sha256"] == adopted_digest and
            child["format"] == coupled_history.SET_BOUNDS_RESULT and "reading_conflict" not in child and
            child["request_sha256"] == result["fit_request_sha256"] == pin and
            raw_digest(canonical(child, budget.limits)) == result["fit_finding_sha256"] and
            registered == result["registered_worlds"] == {n: row["dynamics"] for n, row in child["worlds"].items()} and
            raw.keys() == material["projections"].keys() == material["attainment"].keys() == set(registered.values()) and
            all(child[k] == result[k] for k in ("steps", "model_digest", "target_id", "physical_model", "target_coordinate", "calibrations", "originals"))
            and result["reported_interval_units"] == "canonical-state-coordinates" and
            result["reported_hull_units"] == "registered-target-display-unit", BINDING)
    source, audits, _ = flow.render_value(selected.value, fit, pin, attachments, budget, evaluated=(child, raw))
    lines = SourceLines(budget.limits.bytes)
    reader = SUBWINDOW_READER if subwindow else MODULE
    theorem = SUBWINDOW_THEOREM if subwindow else ORIGINAL_THEOREM
    if subwindow:
        lines.extend([f"import {reader}", f"import {worlds.SUBWINDOW_MODULE}"])
    lines.extend([f"import {MODULE}", f"import {BRACKETS}", f"import {display.MODULE}", source.rstrip("\n"),
                  f"namespace {NAMESPACE}", "open SciCert.Wire", "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    _request(lines, audits, result, request, budget, reader)
    for i, (name, row) in enumerate(sorted(result["worlds"].items())):
        law = registered[name]
        require(row["state_mean"]["state"] == result["target_state"], BINDING)
        worlds.emit(lines, audits, i, name, row, child, raw[law], material["projections"][law], material["attainment"][law],
                    budget, subwindow=subwindow)
    local = []
    display._reading_errors(lines, local, result, budget)
    audits.extend(NAMESPACE + label.removeprefix(display.NAMESPACE) for label in local)
    _aggregate(lines, audits, result, budget)
    witnesses = "".join(f"apply List.Forall₂.cons ⟨rfl,{CHILD}.doc{i}Valid⟩; " for i in range(len(result["originals"])))
    lines.extend([
        f"theorem {theorem} : ∃ req fit docs, Grammar.ByteDocument requestBytes req ∧",
        "    Grammar.ByteDocument displayUnitBytes displayUnitValue ∧",
        f"    Grammar.ByteDocument {CHILD}.requestBytes fit ∧ {CHILD}.documentsMatch {CHILD}.originalBytes docs ∧",
        f"    adopted req = some ({result['steps']},window) ∧ {reader}.setRequest? req = some fit ∧",
        f"    {CHILD}.roster docs = some () ∧ registered docs = some () ∧ displayChart docs = some chart ∧",
        "    0 < scale ∧ documentedErrors fit docs ∧ meanConclusion fit docs := by",
        f"  refine ⟨requestValue,{CHILD}.requestValue,{CHILD}.originalValues,requestValid,displayUnitValid,{CHILD}.requestValid,",
        f"    ?_,adoptedWindow,fitRequest,{CHILD}.completeRoster,originalRoster,originalChart,positiveScale,",
        "    originalReadingErrors,meanConclusionChecked⟩",
        "  " + witnesses + "exact List.Forall₂.nil",
    ])
    worlds.audit(lines, audits, theorem)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, result, selected.module_lock_sha256


def dynamics_receipt(finding, audits):
    markers = (("trendWorld", "forcing_trend_model"), ("productWorld", "interaction_model"),
               ("originalProductAndMean", "mean_driver_product"), ("originalNonexpansive", "finite_horizon_error_rule"))
    traces = {}
    for i, (name, pin) in enumerate(sorted(finding["registered_worlds"].items())):
        trace = {field: True for stem, field in markers if f"{CHILD}.{stem}{i}" in audits}
        require(finding["worlds"][name]["dynamics"] == pin and
                ("interaction_model" in trace) == ("mean_driver_product" in trace) and
                (pin not in traces or traces[pin] == trace), BINDING)
        traces[pin] = trace
    return flow.dynamics_receipt(traces)


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    checked = set(audits)
    subwindow = finding["format"] == evidence.SUBWINDOW_RESULT
    theorem = SUBWINDOW_THEOREM if subwindow else ORIGINAL_THEOREM
    require((subwindow or finding["format"] == evidence.RESULT) and finding["request_sha256"] == adopted_digest and
            all(f"{NAMESPACE}.{name}" in checked for name in
                (theorem, "originalRoster", "originalChart", "priorInhabited", "originalReadingErrors", "meanConclusionChecked")) and
            f"{CHILD}.originalCoupledHistory" in checked, BINDING)
    records = [("", finding)] + [(str(i), row) for i, (_, row) in enumerate(sorted(finding["worlds"].items()))]
    for suffix, row in records:
        require((not suffix or f"{NAMESPACE}.worldClaim{suffix}Checked" in checked) and
                (f"{NAMESPACE}.fitInhabited{suffix}" in checked) == (row["fit_status"] == "inhabited") and
                (f"{NAMESPACE}.priorExact{suffix}" in checked) == row["prior_mean"]["exact"] and
                (f"{NAMESPACE}.fitExact{suffix}" in checked) == row["conditioned_mean"]["exact"], BINDING)
    dynamics = dynamics_receipt(finding, checked)
    chains = flow.physical.inverse.chain_receipt(finding, checked, namespace=CHILD)
    modules, methods, helpers = display.native_dependencies()
    modules.extend(["SciCert.UQ.CalibratedSensitivity", "SciCert.UQ.CalibratedSensitivityOriginals", worlds.brackets.ALIGN,
                    "SciCert.UQ.ProxyDiscrimination", BRACKETS, MODULE])
    semantics = worlds.SUBWINDOW_MODULE if subwindow else MODULE
    if subwindow:
        modules.extend(["SciCert.UQ.CoupledHistoryWindowAverage", semantics, SUBWINDOW_READER])
        methods.extend(["SciCert.UQ.CoupledHistoryOriginals.World.mean_coordinate_between_bound", f"{semantics}.mean_error"])
    methods.extend([BRACKETS + ".aggregate_checked", BRACKETS + ".exact_range", BRACKETS + ".empty_range",
                    *(semantics + "." + name for name in ("source_means", "possible_original_iff", "canonical_mean_continuous",
                                                       "branch_attained", "branch_inhabited", "outer_sound", "lower_sound", "inhabited_iff"))])
    modules, methods = flow.with_product_proofs(modules, methods, dynamics)
    helpers.extend([Path(__file__), Path(worlds.__file__), Path(worlds.brackets.__file__), Path(evidence.__file__),
                    Path(calibrated_history_sensitivity.__file__)])
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)),
                                audits, code, proof_path, budget, helpers=helpers, source_limit=budget.limits.bytes)
    mean_flag = "original_subwindow_mean_kernel_checked" if subwindow else "original_horizon_mean_kernel_checked"
    return {"format": SUBWINDOW_FORMAT if subwindow else FORMAT, "binding": binding,
            "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
            "module_lock_sha256": lock, "finding": finding, "native": native, **dynamics, **chains,
            mean_flag: True, "shared_reading_mean_bounds_kernel_checked": True,
            "original_mean_fit_status_kernel_checked": True, "original_dated_reading_error_bounds_kernel_checked": True,
            "registered_mean_display_chart_kernel_checked": True, "prior_mean_exact_kernel_checked": finding["prior_mean"]["exact"],
            "conditioned_mean_exact_kernel_checked": finding["conditioned_mean"]["exact"],
            "original_conditioned_mean_inhabited_kernel_checked": finding["fit_status"] == "inhabited",
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False, "stationary_sampling_law_established": False}
