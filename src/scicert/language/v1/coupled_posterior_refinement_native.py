"""Prove joined posterior bounds from both original chronology mesh replays."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_posterior_refinement as evidence, coupled_history
from scicert.packages.evidence import original_bytes
from . import calibrated_posterior_native as polygon, coupled_chronology_native as chronology
from . import coupled_history_native as flow, coupled_mesh_refinement_native as mesh
from . import coupled_mesh_refinement_bounds as audit, joint_identification_native as joint


FORMAT = "scicert-native-refined-coupled-history-posterior/1"
MODULE = "SciCert.UQ.CoupledPosteriorRefinement"
NAMESPACE = "SciCertRefinedCoupledPosterior"
ORIGINAL_THEOREM = "originalRefinedChronologyPosterior"
_CHILDREN = mesh.CHILDREN
_COARSE, _FINE = audit.COARSE, audit.FINE
_MIXTURE = chronology.MODULE
_BINDING = "COUPLED_POSTERIOR_REFINEMENT_NATIVE_BINDING"
CLAIMS = ("original_posterior_mesh_pair_kernel_checked", "same_fitted_physical_likelihood_kernel_checked",
          "refined_world_mass_intersections_kernel_checked", "refined_named_posterior_bounds_kernel_checked")


def _children(lines, names, children, selected, docs, budget, audits):
    shared = {pin: (f"{NAMESPACE}.{stem}", docs[pin]) for pin, stem in names.items()}
    value = {key: selected.value[key] for key in ("model_digest", "target_id")}
    for phase, (request, child) in children.items():
        code, claims, _ = chronology.render_value(
            value, request, raw_digest(request), docs, budget, include_imports=False,
            shared_documents=shared, evaluated=child)
        scope = phase.title()
        lines.extend([f"namespace {scope}", code.rstrip("\n"), f"end {scope}"])
        audits.extend(f"{NAMESPACE}.{scope}.{claim}" for claim in claims)


def _checked(lines, audits, label, proposition):
    lines.extend([f"theorem {label} : {proposition} := " + kernel_decision(proposition, _BINDING),
                  f"#print axioms {label}"])
    audits.append(f"{NAMESPACE}.{label}")


def _registered(lines, audits, finding):
    model, target = (joint._string(finding[k]) for k in ("model_digest", "target_id"))
    coarse, fine = (finding["mesh_inputs"][phase]["steps"] for phase in _CHILDREN)
    lines.extend([
        f"abbrev Materials := {_COARSE}.Materials",
        f"def requested (r : Value) := {MODULE}.requests r {model} {target}",
        f"def refinedRows := {MODULE}.refinedRows {_COARSE}.worldMasses {_FINE}.worldMasses",
        f"def publishedFineSteps : Nat := {fine}",
    ])
    _checked(lines, audits, "meshPair", f"requested requestValue = some ({_COARSE}.requestValue,{_FINE}.requestValue)")
    _checked(lines, audits, "meshRegistration",
             f"{_COARSE}.publishedPrior.steps = {coarse} ∧ "
             f"{_FINE}.publishedPrior = {{ {_COARSE}.publishedPrior with steps := publishedFineSteps }}")
    _checked(lines, audits, "sameOriginalInputs",
             f"{MODULE}.pairChecks {_COARSE}.publishedPrior ({_COARSE}.mixtureWorld {_COARSE}.requestValue {_COARSE}.originalValues) "
             f"({_FINE}.mixtureWorld {_FINE}.requestValue {_COARSE}.originalValues) {_COARSE}.worldMasses {_FINE}.worldMasses = true")
    _checked(lines, audits, "registeredPriors", f"{_MIXTURE}.reportInputsOK {_COARSE}.publishedPrior refinedRows = true")


def _reports(lines, audits, finding, budget):
    def world(row):
        bands = ",".join(polygon._band(row[key], budget) for key in ("evidence", "event_mass", "complement_mass"))
        return f"⟨{bands}⟩"

    lines.append(f"def publishedRefinedMasses : List (String × {chronology.WINDOW}.Bands) := "
                 + polygon._quoted_map(finding["histories"], world))
    chronology.publish_reports(lines, finding, finding["histories"].keys(), budget)
    lines.append(f"def refinedReports := {_MIXTURE}.report {_COARSE}.publishedPrior refinedRows")
    _checked(lines, audits, "refinedMasses",
             f"{MODULE}.refinedBands {_COARSE}.worldMasses {_FINE}.worldMasses = publishedRefinedMasses")
    _checked(lines, audits, "refinedScenarios", "refinedReports = publishedScenarios")
    _checked(lines, audits, "refinedTargetHull", f"{_MIXTURE}.hull refinedReports = publishedTarget")
    _checked(lines, audits, "refinedWorldHulls", f"{_MIXTURE}.worldHulls {_COARSE}.publishedPrior refinedReports = publishedWorlds")
    _checked(lines, audits, "refinedKind", f"{_MIXTURE}.kind refinedReports = {joint._string(finding['result_kind'])}")


def _original(lines, audits, finding):
    lines.extend([
        "def physicalRefinement (coarse : Value) (docs : Materials) : Prop :=",
        f"  ∀ q, {_COARSE}.declaredPrior coarse docs = some q →",
        f"    {MODULE}.Sound q ({_COARSE}.mixtureWorld coarse docs) {_COARSE}.worldMasses {_FINE}.worldMasses",
        f"theorem physicalRefinementChecked : physicalRefinement {_COARSE}.requestValue {_COARSE}.originalValues := by",
        "  intro q registered",
        f"  have eq := Option.some.inj ({_COARSE}.sourcePrior.symm.trans registered)",
        "  subst q",
        f"  have fine : {_FINE}.declaredPrior {_FINE}.requestValue {_COARSE}.originalValues =",
        f"      some {{ {_COARSE}.publishedPrior with steps := publishedFineSteps }} := by",
        f"    simpa only [meshRegistration.2] using {_FINE}.sourcePrior",
        f"  exact {MODULE}.reconstructed_refinement {_COARSE}.publishedPrior publishedFineSteps _ _",
        f"    {_COARSE}.worldMasses {_FINE}.worldMasses sameOriginalInputs registeredPriors",
        f"    ({_COARSE}.originalMixtureSound _ {_COARSE}.sourcePrior).1 ({_FINE}.originalMixtureSound _ fine).1",
        f"theorem {ORIGINAL_THEOREM} : ∃ req coarse fine docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {_COARSE}.requestBytes coarse ∧ Grammar.ByteDocument {_FINE}.requestBytes fine ∧",
        f"    {_COARSE}.documentsMatch {_COARSE}.originalBytes docs ∧ {_FINE}.originalBytes = {_COARSE}.originalBytes ∧",
        f"    requested req = some (coarse,fine) ∧ {_COARSE}.declaredPrior coarse docs = some {_COARSE}.publishedPrior ∧",
        f"    {_FINE}.declaredPrior fine docs = some {_FINE}.publishedPrior ∧",
        f"    {_COARSE}.physicalMixture coarse docs ∧ {_FINE}.physicalMixture fine docs ∧ physicalRefinement coarse docs ∧",
        f"    {MODULE}.refinedBands {_COARSE}.worldMasses {_FINE}.worldMasses = publishedRefinedMasses ∧",
        f"    refinedReports = publishedScenarios ∧ {_MIXTURE}.hull refinedReports = publishedTarget ∧",
        f"    {_MIXTURE}.worldHulls {_COARSE}.publishedPrior refinedReports = publishedWorlds ∧",
        f"    {_MIXTURE}.kind refinedReports = {joint._string(finding['result_kind'])} := by",
        f"  refine ⟨requestValue,{_COARSE}.requestValue,{_FINE}.requestValue,{_COARSE}.originalValues,",
        f"    requestValid,{_COARSE}.requestValid,{_FINE}.requestValid,?_,rfl,meshPair,{_COARSE}.sourcePrior,{_FINE}.sourcePrior,",
        f"    {_COARSE}.originalMixtureSound,{_FINE}.originalMixtureSound,physicalRefinementChecked,",
        "    refinedMasses,refinedScenarios,refinedTargetHull,refinedWorldHulls,refinedKind⟩",
    ])
    docs = "".join(f"apply List.Forall₂.cons ⟨rfl,{_COARSE}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
    lines.append("  " + docs + "exact List.Forall₂.nil")
    for label in ("physicalRefinementChecked", ORIGINAL_THEOREM):
        lines.append(f"#print axioms {label}")
        audits.append(f"{NAMESPACE}.{label}")


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference." + evidence.OPERATOR
            and type(request) is bytes and raw_digest(request) == adopted_digest, _BINDING)
    materials = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=materials)
    if "diagnostic" in finding:
        problem = finding["diagnostic"]
        raise VerificationError(problem["code"], problem["message"], problem["path"])
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest
            and materials.keys() == finding["mesh_inputs"].keys() == _CHILDREN.keys(), _BINDING)
    for phase, (raw, child) in materials.items():
        require(child["format"] == coupled_history.CHRONOLOGY_RESULT and "diagnostic" not in child
                and child["request_sha256"] == raw_digest(raw) and finding["originals"] == child["originals"]
                and all(child[k] == finding[k] for k in evidence._SHARED)
                and finding["mesh_inputs"][phase] == evidence.mesh_report(child, canonical(child, budget.limits)),
                _BINDING)
        require(child["histories"].keys() == finding["histories"].keys() and all(
            row["dynamics"] == finding["histories"][name]["dynamics"] for name, row in child["histories"].items()), _BINDING)
    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"import {wire_document_native.MODULE}", f"import {MODULE}", f"import {chronology.POSTERIOR_LAW}",
                  f"import {flow.MEAN_RATE}", f"import {flow.SIGNALS}", f"import {flow.TREND_ORIGINALS}",
                  *flow.product_imports(child["ode_traces"] for _, child in materials.values()),
                  f"import {flow.union.MODULE}", f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    docs = {pin: original_bytes(attachments, pin, error_code=_BINDING, nonempty=True) for pin in finding["originals"]}
    names = flow.window_history_native.capture(lines, audits, NAMESPACE, request, docs, budget)
    _children(lines, names, materials, selected, docs, budget, audits)
    _registered(lines, audits, finding)
    _reports(lines, audits, finding, budget)
    _original(lines, audits, finding)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    own = ("meshPair", "meshRegistration", "sameOriginalInputs", "registeredPriors", "refinedMasses",
           "refinedScenarios", "refinedTargetHull", "refinedWorldHulls", "refinedKind", "physicalRefinementChecked",
           ORIGINAL_THEOREM)
    scopes = {phase: f"{NAMESPACE}.{name}" for phase, name in _CHILDREN.items()}
    required = [f"{NAMESPACE}.{name}" for name in own]
    required.extend(f"{ns}.{name}" for ns in scopes.values() for name in
                    ("originalChronologyPosterior", "sourcePrior", "originalMixtureSound", "sourceMasses", "originalRadii"))
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest
            and all(name in audits for name in required), _BINDING)
    claims = mesh.dynamics_receipt(finding, audits, children=scopes, roster="histories")
    for ns in scopes.values():
        claims.update(flow.physical.inverse.chain_receipt(finding, audits, namespace=ns))
    modules = [*flow.MODULES, *polygon.MODULES, *chronology.MODULES, audit.ALIGN, MODULE]
    methods = [*flow.METHODS, *polygon.METHODS, *chronology.METHODS,
               MODULE + ".reconstructed_refinement", MODULE + ".transport_masses", MODULE + ".paired",
               chronology.MODULE + ".reports_reconstructed"]
    modules, methods = flow.with_product_proofs(modules, methods, claims)
    helpers = (*flow.HELPERS, flow, polygon, chronology, evidence, evidence.chronology, evidence.physical,
               mesh, audit)
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)),
                                audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(item.__file__) for item in helpers)],
                                source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding,
            "native": native, **dict.fromkeys(CLAIMS, True), **claims}
