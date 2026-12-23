"""Certify the shared physical targets admitted by two registered Euler meshes."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibrated_history_sensitivity, coupled_history, coupled_mesh_refinement as evidence
from scicert.packages.evidence import original_bytes
from . import coupled_attainment_native as attainment, coupled_history_native as flow
from . import coupled_mesh_refinement_bounds as bounds, coupled_mesh_refinement_effects as effects
from . import coupled_mesh_refinement_errors as errors
from . import coupled_prior_attainment_native as prior, joint_identification_native as joint


FORMAT = "scicert-native-refined-coupled-history-set/1"
NAMESPACE = bounds.NAMESPACE
ORIGINAL_THEOREM = "originalMeshRefinement"
MODULE, BINDING = bounds.MODULE, bounds.BINDING
COARSE, FINE = bounds.COARSE, bounds.FINE
CHILDREN = {phase: f"{NAMESPACE}.{ns}" for phase, ns in bounds.CHILDREN.items()}
METHODS = [bounds.ALIGN + ".aligned_realizable", *(MODULE + "." + m for m in
           ("paired", "paired_inhabited", "aggregate_checked", "exact_range", "empty_range"))]


def _document(lines, audits, name, raw):
    source, claims = wire_document_native.render_document(name, raw, source_limit=lines.remaining)
    lines.extend(source)
    audits.extend(f"{NAMESPACE}.{claim}" for claim in claims)


def _registered(lines, audits, finding):
    pin, physical, target = (joint._string(finding[k]) for k in ("model_digest", "physical_model", "target_id"))
    inventory = {name: row["dynamics"] for name, row in finding["worlds"].items()}
    require(finding["registered_worlds"] == inventory, BINDING)
    worlds, curves = sorted(inventory.items()), sorted(finding["calibrations"].items())
    strings = lambda pairs: joint._list(f"({joint._string(k)},{joint._string(v)})" for k, v in pairs)
    lines.extend([
        "open SciCert.Wire.Fields",
        f"def requested (req : Value) := {MODULE}.requests req {pin} {target}",
        'def steps (req : Value) : Option Nat := do',
        '  let .object fields := req | none',
        '  natural? 4096 (← field? fields "steps")',
        f"def registeredWorlds : List (String × String) := {strings(worlds)}",
        f"def registeredCalibrations : List (String × String) := {strings(curves)}",
        "def coordinate (v : Value) : Option (String × String × SciCert.Scientific.Measures.Unit) := do",
        '  let coord ← object? ["canonical_meaning","display_unit","chart"] v',
        '  let .string meaning ← field? coord "canonical_meaning" | none',
        '  let .string unit ← field? coord "display_unit" | none',
        '  return (meaning,unit,← SciCert.Scientific.MeasureSource.unit? 256 (← field? coord "chart"))',
        f"def registeredContext (docs : {COARSE}.Materials) : Option Unit := do",
        f"  let .object wrapper ← docs.lookup {pin} | none",
        f'  literal? {physical} (← field? wrapper "physical_model")',
        '  let curves ← object? (registeredCalibrations.map Prod.fst) (← field? wrapper "calibrations")',
        '  for (name,digest) in registeredCalibrations do literal? digest (← field? curves name)',
        f"  let .object model ← docs.lookup {physical} | none",
        f'  literal? {target} (← field? model "target_id")',
        '  let sourceChart ← coordinate (← field? model "target_coordinate")',
        '  let publishedChart ← coordinate chartValue',
        '  guard (sourceChart = publishedChart)',
        '  let worlds ← object? (registeredWorlds.map Prod.fst) (← field? model "worlds")',
        '  for (name,digest) in registeredWorlds do',
        '    let registered ← object? ["dynamics"] (← field? worlds name)',
        '    literal? digest (← field? registered "dynamics")',
        '  return ()',
    ])
    # The child wire values are reconstructed in canonical field order by the parent decoder.
    lines.append(f"theorem meshPair : requested requestValue = some ({COARSE}.requestValue,{FINE}.requestValue) := by rfl")
    bounds.audit(lines, audits, "meshPair")
    bounds.checked(lines, audits, "meshCounts", f"steps {COARSE}.requestValue = some {finding['coarse_steps']} ∧ "
                   f"steps {FINE}.requestValue = some {finding['fine_steps']}")
    bounds.checked(lines, audits, "originalRegisteredContext", f"registeredContext {COARSE}.originalValues = some ()")


def _children(lines, audits, findings, materials, selected, attachments, shared, budget):
    model = {key: selected.value[key] for key in ("model_digest", "target_id")}
    for phase, child in findings.items():
        request, _, raw = materials[phase]
        code, proofs, _ = flow.render_value(model, request, raw_digest(request), attachments, budget,
                                           include_imports=False, shared_documents=shared, evaluated=(child, raw))
        scope = phase.title()
        lines.extend([f"namespace {scope}", code.rstrip("\n"), f"end {scope}"])
        audits.extend(f"{NAMESPACE}.{scope}.{proof}" for proof in proofs)


def _original(lines, audits, finding):
    docs = "".join(f"apply List.Forall₂.cons ⟨rfl,{COARSE}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
    lines.extend([
        f"theorem {ORIGINAL_THEOREM} : ∃ req coarse fine docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {COARSE}.requestBytes coarse ∧ Grammar.ByteDocument {FINE}.requestBytes fine ∧",
        f"    {COARSE}.documentsMatch {COARSE}.originalBytes docs ∧ {FINE}.originalBytes = {COARSE}.originalBytes ∧",
        f"    requested req = some (coarse,fine) ∧ (steps coarse = some {finding['coarse_steps']} ∧ "
        f"steps fine = some {finding['fine_steps']}) ∧ registeredContext docs = some () ∧",
        f"    {COARSE}.roster docs = some () ∧ {FINE}.roster docs = some () ∧",
        "    documentedMeshErrors coarse fine docs ∧ refinedBounds coarse fine docs ∧ meshEffects coarse docs := by",
        f"  refine ⟨requestValue,{COARSE}.requestValue,{FINE}.requestValue,{COARSE}.originalValues,",
        f"    requestValid,{COARSE}.requestValid,{FINE}.requestValid,?_,rfl,meshPair,meshCounts,originalRegisteredContext,",
        f"    {COARSE}.completeRoster,{FINE}.completeRoster,originalMeshErrors,refinedBoundsChecked,originalMeshEffects⟩",
        "  " + docs + "exact List.Forall₂.nil",
    ])
    bounds.audit(lines, audits, ORIGINAL_THEOREM)


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.refined_coupled_history_set"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    materials = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=materials)
    if "diagnostic" in finding:
        d = finding["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest and
            all(finding[k] == selected.value[k] for k in ("model_digest", "target_id")) and
            materials.keys() == finding["meshes"].keys() == bounds.CHILDREN.keys(), BINDING)
    findings = {}
    for phase in bounds.CHILDREN:
        request_bytes, child, _ = materials[phase]
        mesh = finding["meshes"][phase]
        require(child["format"] == coupled_history.SET_BOUNDS_RESULT and "reading_conflict" not in child and
                all(child[k] == finding[k] for k in ("model_digest", "target_id", "physical_model", "target_coordinate",
                                                      "calibrations", "originals")) and
                mesh["steps"] == finding[phase + "_steps"] == child["steps"] and
                mesh["request_sha256"] == child["request_sha256"] == raw_digest(request_bytes) and
                mesh["finding_sha256"] == raw_digest(canonical(child, budget.limits)), BINDING)
        findings[phase] = child

    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"import {wire_document_native.MODULE}", f"import {MODULE}", f"import {errors.MODULE}", f"import {effects.MODULE}",
                  f"import {flow.MEAN_RATE}", f"import {flow.SIGNALS}", f"import {flow.TREND_ORIGINALS}",
                  *flow.product_imports(c["ode_traces"] for c in findings.values()), f"import {flow.conflict.MODULE}",
                  f"import {attainment.MODULE}", f"import {prior.MODULE}", f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    docs = {pin: original_bytes(attachments, pin, error_code=BINDING, nonempty=True) for pin in finding["originals"]}
    names = flow.window_history_native.capture(lines, audits, NAMESPACE, request, docs, budget)
    shared = {pin: (f"{NAMESPACE}.{name}", docs[pin]) for pin, name in names.items()}
    _document(lines, audits, "chart", canonical(finding["target_coordinate"], budget.limits))
    _children(lines, audits, findings, materials, selected, attachments, shared, budget)
    _registered(lines, audits, finding)
    errors.emit(lines, audits, finding, NAMESPACE, CHILDREN, budget)
    bounds.emit(lines, audits, finding, findings, budget)
    effects.emit(lines, audits, finding, CHILDREN, budget)
    _original(lines, audits, finding)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def dynamics_receipt(finding, audits, *, children=CHILDREN, roster="worlds"):
    """Retain the input-specific dynamics claims carried by both original child proofs."""
    markers = (("trendWorld", "forcing_trend_model"), ("productWorld", "interaction_model"),
               ("originalProductAndMean", "mean_driver_product"),
               ("originalNonexpansive", "finite_horizon_error_rule"))
    traces = {}
    for i, (_, world) in enumerate(sorted(finding[roster].items())):
        pin, trace = world["dynamics"], {}
        for stem, field in markers:
            present = [f"{ns}.{stem}{i}" in audits for ns in children.values()]
            require(present[0] == present[1], BINDING)
            if present[0]:
                trace[field] = True
        require(("interaction_model" in trace) == ("mean_driver_product" in trace) and
                (pin not in traces or traces[pin] == trace), BINDING)
        traces[pin] = trace
    return flow.dynamics_receipt(traces)


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    required = [f"{NAMESPACE}.{n}" for n in ("meshPair", "originalRegisteredContext", "originalMeshErrors", "originalMeshEffects",
                                              "refinedBoundsChecked", ORIGINAL_THEOREM)]
    required += [f"{ns}.originalCoupledHistory" for ns in CHILDREN.values()]
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest and
            all(name in audits for name in required), BINDING)
    claims = dynamics_receipt(finding, set(audits))
    for namespace in CHILDREN.values():
        claims.update(flow.physical.inverse.chain_receipt(finding, audits, namespace=namespace))
    modules = [*flow.MODULES, *attainment.MODULES, *prior.MODULES, "SciCert.UQ.CalibratedSensitivity",
               "SciCert.UQ.CalibratedSensitivityOriginals", bounds.ALIGN, effects.MODULE, MODULE, errors.MODULE]
    methods = [*flow.METHODS, *attainment.METHODS, *prior.METHODS, *METHODS, *errors.METHODS, *effects.METHODS]
    modules, methods = flow.with_product_proofs(modules, methods, claims)
    helpers = [*flow.HELPERS, flow, flow.coupled_history_attainment, attainment, prior, evidence,
               evidence.coupled_calibration_sensitivity, calibrated_history_sensitivity, bounds, errors, effects]
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)),
                                audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(h.__file__) for h in helpers)], source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native, **claims,
            "original_mesh_pair_kernel_checked": True, "same_physical_worlds_kernel_checked": True,
            "per_world_refined_bounds_kernel_checked": True, "refined_fit_status_kernel_checked": True,
            "refined_prior_target_exact_kernel_checked": finding["prior_target"]["exact"],
            "refined_conditioned_target_exact_kernel_checked": finding["conditioned_target"]["exact"],
            "mesh_error_components_kernel_checked": True, "mesh_refinement_effects_kernel_checked": True,
            "source_binding": "host scientific language admission",
            "digest_computation": "host SHA-256", "empirical_qualification_established": False,
            "causal_identification_established": False}
