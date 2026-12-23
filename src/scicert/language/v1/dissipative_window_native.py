"""Original-source finite-window means on jointly fitted dissipative ODE trajectories."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_history, dissipative_mean_criterion, dissipative_window_mean as evidence
from scicert.numerics import dissipative_window_mean as reduction
from . import calibrated_posterior_native as polygon, calibrated_projection_native as physical
from . import coupled_attainment_native as attained, coupled_history_native as flow, coupled_prior_attainment_native as prior
from . import dissipative_intervention_native as intervention, dissipative_window_cases as cases
from . import dissipative_window_report as report, joint_identification_native as joint

FORMAT = "scicert-native-dissipative-window-mean/1"
ORIGINAL_THEOREM = "originalWindowProjection"
NAMESPACE = "SciCertDissipativeWindow"
MODULE = "SciCert.UQ.DissipativeWindowProjection"
BINDING = "DISSIPATIVE_WINDOW_NATIVE_BINDING"
CHILD = flow.NAMESPACE


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, term):
    lines.append(f"theorem {name} : {term} := " + kernel_decision(term, BINDING))
    _audit(lines, audits, name)


def _request_edition(finding):
    index = evidence.RESULTS.index(finding["format"])
    return joint._string(evidence.REQUESTS[index])


def _request(lines, audits, request, finding, budget):
    syntax, claims = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(syntax)
    audits.extend(f"{NAMESPACE}.{claim}" for claim in claims)
    pin, target = (joint._string(finding[k]) for k in ("model_digest", "target_id"))
    window, steps = finding["window"], finding["steps"]
    q = lambda x: polygon._q(x, budget)
    chart = finding["target_coordinate"]["chart"]
    lines.extend([
        f"def window : {cases.MODULE}.Window := ⟨{q(window['lower'])},{q(window['upper'])},{joint._string(window['time_datum'])}⟩",
        f"def scale : ℚ := {q(chart['scale'])}", f"def offset : ℚ := {q(chart['offset'])}",
        f"def chart : String × ℚ × ℚ := ({joint._string(finding['unit'])},scale,offset)",
        f"def adopted (r : Value) := {cases.MODULE}.readWindow r {pin} {target}",
        f"def derivedFit (r : Value) := (adopted r).map fun (n,_) => {MODULE}.fitRequest {pin} {target} n",
        f"def display (docs : {CHILD}.Materials) := {MODULE}.displayChart docs {joint._string(finding['physical_model'])} {target}",
    ])
    _checked(lines, audits, "adoptedWindow", f"adopted requestValue = some ({steps},window)")
    edition = _request_edition(finding)
    _checked(lines, audits, "adoptedWindowEdition", f"{cases.MODULE}.requestEdition? requestValue = some {edition}")
    lines.append(f"theorem adoptedFit : derivedFit requestValue = some {CHILD}.requestValue := by rfl")
    _audit(lines, audits, "adoptedFit")
    _checked(lines, audits, "originalDisplay", f"display {CHILD}.originalValues = some chart")
    _checked(lines, audits, "positiveScale", "0 < scale")


def _project(lines, audits, i, name, row, material, projection, budget, *, mode="mean"):
    pin = row["dynamics"]
    prior_rows = tuple(material[0])
    ordered = sorted(projection["channels"], key=lambda k: (len(projection["channels"][k]["nominal_bands"]), k))
    query = "window"
    estimate_args = f"w hw z real.1 Y (({CHILD}.physicalEquation{i} w hw z Y).mp real.2.1)"
    if mode == "rate":
        label, key_suffix, reference, error = "Rate", "net_rate", f"rateReference{i}", f"rateError{i}"
        target = cases.RATE
        theorem = f"{MODULE}.project_observable"
        estimate = f"netRateError{i}"
        proof_arguments = lambda flag: f"_ {flag} (fun w _ Y => {target}.actualRate w window Y)"
        nonnegative = f"rateErrorNonnegative{i}"
        tree_index = f"{i}Rate"
    elif mode == "effect":
        label, key_suffix, reference, error = "Effect", "intervention_effect", f"effectReference{i}", f"effectError{i}"
        target = intervention.MODULE
        theorem = f"{MODULE}.project_observable"
        estimate = f"interventionBound{i}"
        estimate_args = "w hw z real.1"
        proof_arguments = lambda flag: (
            f"_ {flag} (fun w z _ => {target}.actualEffect w intervention window sourceState{i} effectState{i} z)"
        )
        query = f"window intervention sourceState{i} effectState{i}"
        nonnegative = f"effectErrorNonnegative{i}"
        tree_index = f"{i}Effect"
    else:
        label, key_suffix, reference, error = "Mean", "mean", f"meanReference{i}", f"transient{i}"
        target, theorem, estimate = MODULE, f"{MODULE}.project_mean", f"meanError{i}"
        proof_arguments = lambda flag: f"_ window {flag}"
        nonnegative = f"transientNonnegative{i}"
        tree_index = i
        lines.extend([
            f"def source{i} (req : Value) (docs : {CHILD}.Materials) := "
            f"{CHILD}.recoverWorld req docs {joint._string(name)} {joint._string(pin)}",
            f"theorem {nonnegative} : 0 ≤ {error} := by decide +kernel",
        ])
    for fit in (False, True):
        phase, flag, key = ("fit", "true", "conditioned") if fit else ("prior", "false", "prior")
        tree = (physical._tree(lines, tree_index, prior_rows, projection, ordered, budget) if fit else
                physical._leaf(projection["prior_projection"], budget))
        bands, cert = f"{phase}{label}Bands{i}", f"{phase}{label}Tree{i}"
        certificate = f"{phase}{label}Certificate{i}"
        lines.extend([f"def {cert} : {physical.TREE}.Tree := {tree}",
                      f"def {bands} : List (ℚ × ℚ) := {physical._bands(row[f'{key}_{key_suffix}_intervals'], budget)}"])
        stmt = (f"{CHILD}.checkedWorld{i}.bind (fun w => {MODULE}.project w {flag} {reference} {error} {cert})"
                f" = some {bands}")
        _checked(lines, audits, certificate, stmt)
        name_proof = f"{phase}{label}Sound{i}"
        lines.extend([
            f"theorem {name_proof} (v : ℝ) : {target}.possible (source{i} {CHILD}.requestValue {CHILD}.originalValues)",
            f"    {query} {flag} v → SciCert.Statistics.AffineProjection.covers v {bands} := by",
            f"  refine {theorem} {proof_arguments(flag)} {reference} {error} {cert} {bands}",
            f"    {nonnegative} {certificate} ?_ v",
            "  intro w hw z Y y real",
            f"  exact {estimate} {estimate_args}",
        ])
        _audit(lines, audits, name_proof)


def _reading_errors(lines, audits, finding, budget):
    by_law = finding["reading_error_bounds"]
    require(by_law.keys() == {r["dynamics"] for r in finding["worlds"].values()}, BINDING)
    terms, proofs, emitted = [], [], set()
    wrapper = joint._string(finding["model_digest"])

    def render(row):
        radii = [polygon._q(row[k], budget) for k in
                 ("solver_error", "chronology_error", "structural_error", "calibration_output_discrepancy")]
        fields = [*radii, polygon._band(row["reading_bounds"], budget),
                  joint._string(row["reading_digest"]), joint._string(row["calibration_digest"])]
        return "⟨" + ",".join(fields) + "⟩"

    for i, (_, row) in enumerate(sorted(finding["worlds"].items())):
        pin = row["dynamics"]
        if pin in emitted:
            continue
        emitted.add(pin)
        lines.append(f"def reportedErrors{i} : List (String × {MODULE}.ReadingError) := "
                     + polygon._quoted_map(by_law[pin], render))
        def original_errors(req, docs):
            return (f"(source{i} {req} {docs}).bind (fun w => {MODULE}.readingErrors w {docs} {wrapper})"
                    f" = some reportedErrors{i}")

        terms.append(original_errors("req", "docs"))
        proof = f"readingBudget{i}"
        _checked(lines, audits, proof, original_errors(f"{CHILD}.requestValue", f"{CHILD}.originalValues"))
        proofs.append(proof)
    lines.append(f"def documentedErrors (req : Value) (docs : {CHILD}.Materials) : Prop := " + " ∧ ".join(terms))
    proof = proofs[0] if len(proofs) == 1 else "⟨" + ",".join(proofs) + "⟩"
    lines.append(f"theorem originalReadingErrors : documentedErrors {CHILD}.requestValue {CHILD}.originalValues := {proof}")
    _audit(lines, audits, "originalReadingErrors")


def render_study(selected, request, adopted_digest, attachments, budget, *, evaluated=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.dissipative_window_mean"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    if evaluated is None:
        materials = {}
        finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=materials)
    else:
        finding, materials = evaluated
    rate = finding["format"] == evidence.RATE_RESULT
    effect = finding["format"] == evidence.INTERVENTION_RESULT
    require(finding["format"] in evidence.RESULTS and finding["request_sha256"] == adopted_digest and
            all(finding[k] == selected.value[k] for k in ("model_digest", "target_id")), BINDING)
    if "diagnostic" in finding:
        diagnostic = finding["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    child, raw = materials["child"], materials["raw"]
    value = {k: finding[k] for k in ("model_digest", "target_id")}
    fit_request = evidence.fit_request(value, finding["steps"], budget)
    fit_pin = raw_digest(fit_request)
    require(fit_pin == finding["fit_request_sha256"] == child["request_sha256"]
            and child["originals"] == finding["originals"]
            and child["format"] == coupled_history.SET_BOUNDS_RESULT
            and raw_digest(canonical(child, budget.limits)) == finding["fit_finding_sha256"], BINDING)
    child_code, audits, _ = flow.render_value(value, fit_request, fit_pin, attachments, budget, evaluated=(child, raw))
    lines = SourceLines(budget.limits.bytes)
    imports = [f"import {MODULE}", f"import {cases.TREND}"]
    if rate:
        imports.append(f"import {cases.RATE}")
    if effect:
        imports.append(f"import {intervention.MODULE}")
    lines.extend([*imports, child_code.rstrip("\n"),
                  f"namespace {NAMESPACE}", "open SciCert.Wire SciCert.UQ",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    _request(lines, audits, request, finding, budget)
    if effect:
        intervention.registration(lines, audits, finding, budget)
    axes = child["nuisance_axes"]
    require(finding["worlds"].keys() == child["worlds"].keys(), BINDING)
    for i, (name, row) in enumerate(sorted(finding["worlds"].items())):
        pin = row["dynamics"]
        require(pin == child["worlds"][name]["dynamics"] and row["reduction"]["state"] == finding["target_state"]
                and row["physical_fit_status"] == child["attainment_by_world"][name]["physical_fit_status"], BINDING)
        cases.emit_world(lines, audits, i, name, pin, axes, row["reduction"], budget, rate=row["net_rate"] if rate else None)
        _project(lines, audits, i, name, row, raw[pin], materials["projections"][pin], budget)
        if rate:
            _project(lines, audits, i, name, row, raw[pin], materials["extra_projections"][pin], budget, mode="rate")
        if effect:
            intervention.emit_world(lines, audits, i, row, axes, finding, budget)
            _project(lines, audits, i, name, row, raw[pin], materials["extra_projections"][pin], budget, mode="effect")
    _reading_errors(lines, audits, finding, budget)
    report.emit(lines, audits, finding, child, budget, extra="Rate" if rate else "Effect" if effect else "")
    intervention_claim = f"{intervention.MODULE}.read? req = some intervention ∧ " if effect else ""
    intervention_proof = "originalIntervention," if effect else ""
    witnesses = "".join(f"apply List.Forall₂.cons ⟨rfl,{CHILD}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
    lines.extend([
        "theorem originalWindowProjection : ∃ req fit docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {CHILD}.requestBytes fit ∧ {CHILD}.documentsMatch {CHILD}.originalBytes docs ∧",
        f"    adopted req = some ({finding['steps']},window) ∧ derivedFit req = some fit ∧",
        f"    {cases.MODULE}.requestEdition? req = some {_request_edition(finding)} ∧ {intervention_claim}{CHILD}.roster docs = some () ∧",
        "    display docs = some chart ∧ documentedErrors fit docs ∧ conclusion fit docs window := by",
        f"  refine ⟨requestValue,{CHILD}.requestValue,{CHILD}.originalValues,requestValid,{CHILD}.requestValid,",
        f"    ?_,adoptedWindow,adoptedFit,adoptedWindowEdition,{intervention_proof}{CHILD}.completeRoster,originalDisplay,originalReadingErrors,originalConclusion⟩",
        "  " + witnesses + "exact List.Forall₂.nil",
    ])
    _audit(lines, audits, "originalWindowProjection")
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def mean_claims(finding, audits):
    inhabited = finding["conditioned_fit_status"] == "inhabited"
    require(f"{NAMESPACE}.{ORIGINAL_THEOREM}" in audits
            and f"{NAMESPACE}.priorInhabited" in audits and (f"{NAMESPACE}.fitInhabited" in audits) == inhabited, BINDING)
    chains = flow.physical.inverse.chain_receipt(finding, audits, namespace=CHILD)
    steady_only = all(row["reduction"]["dynamics_format"] == cases.DISSIPATIVE_FORMAT
                      for row in finding["worlds"].values())
    extra_claims = {}
    if finding["format"] in (evidence.RATE_RESULT, dissipative_mean_criterion.RATE_RESULT):
        require(f"{NAMESPACE}.originalNetRate" in audits, BINDING)
        if finding["conditioned_fit_status"] in ("inhabited", "excluded"):
            witnessed = "fitRateInhabited" if inhabited else "fitRateExcluded"
            require(f"{NAMESPACE}.{witnessed}" in audits, BINDING)
        extra_claims["original_window_net_rate_kernel_checked"] = True
    if finding["format"] in (evidence.INTERVENTION_RESULT, dissipative_mean_criterion.INTERVENTION_RESULT):
        require(f"{NAMESPACE}.originalIntervention" in audits and f"{NAMESPACE}.originalEffect" in audits, BINDING)
        if finding["conditioned_fit_status"] in ("inhabited", "excluded"):
            witnessed = "fitEffectInhabited" if inhabited else "fitEffectExcluded"
            require(f"{NAMESPACE}.{witnessed}" in audits, BINDING)
        extra_claims["original_forcing_intervention_kernel_checked"] = True
    return {**chains, **extra_claims, "original_equilibrium_and_transient_kernel_checked": steady_only,
            "original_mean_reference_and_transient_kernel_checked": True, "original_window_mean_projection_kernel_checked": True,
            "original_dated_reading_error_bounds_kernel_checked": True, "registered_mean_display_chart_kernel_checked": True,
            "original_prior_mean_inhabited_kernel_checked": True, "original_mean_fit_status_kernel_checked": True,
            "original_joint_reading_mean_enclosure_kernel_checked": True, "original_conditioned_mean_inhabited_kernel_checked": inhabited}


def native_dependencies(*, include_rate=False, include_intervention=False):
    modules = list(dict.fromkeys((*flow.MODULES, *attained.MODULES, *prior.MODULES, *cases.MODULES,
                                  "SciCert.UQ.CoupledHistoryErrors", MODULE)))
    methods = list(dict.fromkeys((*flow.METHODS, *attained.METHODS, *prior.METHODS, *cases.METHODS,
                                  MODULE + ".project_mean", MODULE + ".display_encloses")))
    if include_rate:
        modules.append(cases.RATE)
        methods.extend((MODULE + ".project_observable", cases.RATE + ".mean_original_rhs",
                        cases.RATE + ".steady_bound", cases.RATE + ".trend_bound"))
    helpers = (*flow.HELPERS, flow, flow.coupled_history_attainment, attained, prior, cases, report, evidence,
               evidence.coupled_calibration_sensitivity, reduction)
    if include_intervention:
        modules.append(intervention.MODULE)
        methods.extend((MODULE + ".project_observable", *intervention.METHODS))
        helpers += (intervention,)
    return modules, methods, [Path(__file__), *(Path(m.__file__) for m in helpers)]


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    require(finding["format"] in evidence.RESULTS, BINDING)
    claims = mean_claims(finding, audits)
    modules, methods, helpers = native_dependencies(
        include_rate=finding["format"] == evidence.RATE_RESULT,
        include_intervention=finding["format"] == evidence.INTERVENTION_RESULT)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native, **claims,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "empirical_qualification_established": False, "stationary_sampling_law_established": False}
