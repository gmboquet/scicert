"""Generate original-input proofs of preregistered proxy support and released target updates."""
from pathlib import Path

from scicert.core import measures, wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_worlds, calibrated_proxy_history, continuous_forward_worlds, finite_world_measurements
from scicert.evidence import forward_worlds, history_discrimination, measurement_context, prospective_proxy
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.packages import evidence, measurement_inference
from scicert.packages.evidence import original_bytes
from scicert.numerics import affine_feasibility, affine_projection, calibrated_history_projection
from scicert.numerics import closed_intervals, continuous_forward, proxy_calibration
from . import calibrated_projection_aggregate as aggregate
from . import calibrated_projection_native as physical
from . import joint_identification_native as joint
from . import prospective_discrimination_native as discrimination
from . import prospective_proxy_chains, prospective_proxy_world, proxy_calibration_native
from .scientific import bind_source


NAMESPACE = "SciCertProspectiveProxy"
MODEL = "SciCert.UQ.ProspectiveProxyOriginals"
GRAPH = prospective_proxy_world.GRAPH
IMAGE = "SciCert.UQ.ProxyPrediction"
FORMAT = "scicert-native-prospective-proxy/1"
METHODS = [*physical.METHODS, IMAGE + ".image_iff", IMAGE + ".prediction_iff", MODEL + ".reading_exact",
           MODEL + ".reading_enclosed", MODEL + ".forecast_domain", MODEL + ".update_subset",
           MODEL + ".released_center_iff_target",
           GRAPH + ".chain_reading_iff", GRAPH + ".original_reading_iff", GRAPH + ".original_forecast_domain",
           GRAPH + ".original_reading_exact", GRAPH + ".original_reading_enclosed",
           GRAPH + ".original_released_center_iff_target",
           aggregate.MODULE + ".restrict_worlds", aggregate.MODULE + ".contained_sound", *discrimination.METHODS]
MODULES = [*physical.MODULES, IMAGE, MODEL, GRAPH, discrimination.MODULE]


def _resolved(report):
    if report["result_kind"] == "unresolved":
        error = report["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    require(report["result_kind"] in (prospective_proxy.EXACT, prospective_proxy.OUTER), "PROSPECTIVE_NATIVE_FINDING")


def _originals(lines, audits, store, request, finding, selected_release, budget):
    pins = set(finding["originals"])
    # The collection artifact is an opaque custody commitment; its contents have no numerical interpretation.
    collection = finding["collection"]
    pins.remove(collection)
    def raw(pin):
        return original_bytes(store, pin, error_code="PROSPECTIVE_NATIVE_ORIGINAL", nonempty=True)
    documents = {pin: raw(pin) for pin in sorted(pins)}
    names = {pin: f"doc{i}" for i, pin in enumerate(documents)}
    sources = [("request", request), *((names[p], blob) for p, blob in documents.items())]
    if selected_release is not None:
        sources.append(("released", raw(selected_release)))
    require(sum(len(doc) for _, doc in sources) <= lines.remaining, "KERNEL_SOURCE_BYTE_LIMIT")
    for label, blob in sources:
        budget.tick()
        declarations, claims = wire_document_native.render_document(label, blob, source_limit=lines.remaining)
        lines.extend(declarations)
        audits.extend(f"{NAMESPACE}.{claim}" for claim in claims)
    for name, suffix, value_type in (("originalBytes", "Bytes", "List UInt8"), ("originalValues", "Value", "Value")):
        entries = joint._list(f"({joint._string(p)},{l}{suffix})" for p, l in names.items())
        lines.append(f"def {name} : List (String × {value_type}) := {entries}")
    return documents, names


def _study(lines, finding, wrapper, model, laws):
    axes = sorted(model["nuisance_bounds"])
    constraints = sorted(model["nuisance_constraints"])
    channels = sorted(model["channels"])
    inventories = " ".join(joint._list(map(joint._string, fields)) for fields in (axes, constraints, channels))
    wrapper_pin = finding["model_digest"]
    acquisition = finding["acquisition_digest"]
    curve = finding["calibration_digest"]
    target = finding["target_id"]
    physical_pin = wrapper["physical_model"]
    roles = (("wrapper", wrapper_pin), ("model", physical_pin), ("survey", acquisition), ("curve", curve))
    lines.extend(["abbrev Materials := List (String × Value)",
                  "def selectOriginals (docs : Materials) (pins : List String) : Option Materials :=",
                  "  pins.mapM fun pin => do return (pin, ← docs.lookup pin)",
                  f"def study (req : Value) (docs : Materials) (lawPin world : String) : Option ({MODEL}.Case {len(axes)}) := do"])
    for label, pin in roles:
        lines.append(f"  let {label} ← docs.lookup {joint._string(pin)}")
    lines.append("  let law ← docs.lookup lawPin")
    for label, pins in (("curves", wrapper["calibrations"].values()),
                        ("readings", [model["channels"][k]["source"] for k in channels])):
        literal = joint._list(map(joint._string, sorted(set(pins))))
        lines.append(f"  let {label} ← selectOriginals docs {literal}")
    lines.extend([f"  {MODEL}.reconstruct wrapper model law req survey curve curves readings",
                  f"    {joint._string(wrapper_pin)} {joint._string(physical_pin)} lawPin "
                  f"{joint._string(acquisition)} {joint._string(curve)} {joint._string(target)} world {inventories}"])
    roster = joint._list(map(joint._string, laws))
    lines.extend(["def completeRoster (docs : Materials) : Option Unit := do",
                  f"  let .object fields ← docs.lookup {joint._string(physical_pin)} | none",
                  f'  let _ ← Fields.object? {roster} (← Fields.field? fields "worlds")',
                  "  return ()"])
    proposition = "completeRoster originalValues = some ()"
    lines.append("theorem worldRoster : " + proposition + " := " + kernel_decision(proposition, "PROSPECTIVE_NATIVE_ROSTER"))
    for i, (name, pin) in enumerate(laws.items()):
        lines.append(f"def recovered{i} := study requestValue originalValues {joint._string(pin)} {joint._string(name)}")
    return len(axes)


def _aggregate(lines, audits, phase, cases, bands, kind, budget):
    specs = [{"world_id": name, "index": i, "exact": case["result_kind"] == prospective_proxy.EXACT}
             for i, (name, case) in enumerate(sorted(cases.items()))]
    require(bool(specs) and all(s["exact"] for s in specs) == (kind == prospective_proxy.EXACT),
            "PROSPECTIVE_NATIVE_SCOPE")
    aggregate.render_union(lines, audits, NAMESPACE, phase, phase + "Physical", specs, bands, budget)


def _lost_value(before, after):
    """Find a point removed from a normalized closed interval union in linear time."""
    j = 0
    for lo, hi in before:
        while j < len(after) and after[j][1] < lo:
            j += 1
        if j == len(after) or lo < after[j][0]:
            return lo
        if hi > after[j][1]:
            if j + 1 == len(after) or hi < after[j + 1][0]:
                return hi
            return (after[j][1] + after[j + 1][0]) / 2
    return None


def _narrowing(lines, audits, count, before, after, status, exact, budget):
    def claim(name, statement, proof):
        lines.extend([f"theorem {name} : {statement} := {proof}", f"#print axioms {name}"])
        audits.append(f"{NAMESPACE}.{name}")

    pairs = "".join(f"List.Forall₂.cons updateSubset{i} (" for i in range(count)) + "List.Forall₂.nil" + ")" * count
    claim("releasedSubset", f"∀ y, {aggregate.MODULE}.possible updateWorlds y → {aggregate.MODULE}.possible baselineWorlds y",
          f"{aggregate.MODULE}.restrict_worlds ({pairs})")
    inclusion = f"{aggregate.MODULE}.contained updatePublished baselinePublished = true"
    claim("containedUpdate", inclusion, kernel_decision(inclusion, "PROSPECTIVE_NATIVE_NARROWING"))
    claim("reportedSubset", f"∀ y, {projection.MODULE}.covers y updatePublished → {projection.MODULE}.covers y baselinePublished",
          f"{aggregate.MODULE}.contained_sound _ _ containedUpdate")
    lost = _lost_value(closed_intervals.components(before), closed_intervals.components(after))
    require(status == prospective_proxy._narrowing(before, after, exact), "PROSPECTIVE_NATIVE_NARROWING")
    if lost is None:
        equality = "baselinePublished = updatePublished"
        claim("sameTargetComponents", equality, kernel_decision(equality, "PROSPECTIVE_NATIVE_NARROWING"))
        return
    q = feasibility._rational(lost, budget)
    lines.append(f"def removedValue : ℚ := {q}")
    check = f"{discrimination.MODULE}.contains removedValue baselinePublished = true ∧ " + (
        f"{discrimination.MODULE}.contains removedValue updatePublished = false")
    claim("removedTargetChecked", check, kernel_decision(check, "PROSPECTIVE_NATIVE_NARROWING"))
    witness = (f"{projection.MODULE}.covers (removedValue : ℝ) baselinePublished ∧ "
               f"¬ {projection.MODULE}.covers (removedValue : ℝ) updatePublished")
    claim("removedTarget", witness, f"by\n  refine ⟨({discrimination.MODULE}.contains_iff _ _).mp removedTargetChecked.1, ?_⟩\n"
          f"  intro h\n  have yes := ({discrimination.MODULE}.contains_iff removedValue updatePublished).mpr h\n"
          "  simp [removedTargetChecked.2] at yes")
    if exact:
        actual = (f"{aggregate.MODULE}.possible baselineWorlds (removedValue : ℝ) ∧ "
                  f"¬ {aggregate.MODULE}.possible updateWorlds (removedValue : ℝ)")
        claim("removedPhysicalTarget", actual, "⟨(baselineProjection _).mpr removedTarget.1, "
              "fun h => removedTarget.2 ((updateProjection _).mp h)⟩")


def _original_claim(lines, audits, names, laws, stages, released, chain_claims):
    for phase, _ in stages:
        predicates = []
        for world, law in laws.items():
            args = f"study req docs {joint._string(law)} {joint._string(world)}"
            if phase == "update":
                body = f"∃ c w, {args} = some c ∧ c.withReading observation = some w ∧ w.realizable true y"
            else:
                predicate = "c.base.realizable true y" if phase == "baseline" else f"{GRAPH}.originalReadingPossible c y"
                body = f"∃ c, {args} = some c ∧ {predicate}"
            predicates.append(f"(fun y : ℝ => {body})")
        observation = " (observation : Value)" if phase == "update" else ""
        lines.extend([f"def {phase}FromOriginals (req : Value) (docs : Materials){observation} : ℝ → Prop :=",
                      f"  {aggregate.MODULE}.anyPhysical {joint._list(predicates)}"])
    lines.extend(["def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
                  "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)"])
    material_proof = "".join(f"apply List.Forall₂.cons ⟨rfl, {label}Valid⟩; " for label in names.values())
    observed = " observation" if released else ""
    claims = []
    for phase, exact in stages:
        term = f"{phase}FromOriginals req docs" + (" observation" if phase == "update" else "")
        claims.append(f"({term} y {'↔' if exact else '→'} {projection.MODULE}.covers y {phase}Published)")
    if released:
        claims.append("(updateFromOriginals req docs observation y → baselineFromOriginals req docs y)")
    theorem = "originalForecastAndUpdate" if released else "originalForecast"
    lines.extend([f"theorem {theorem} : ∃ req docs{observed}, Grammar.ByteDocument requestBytes req ∧",
                  "    documentsMatch originalBytes docs ∧ completeRoster docs = some () ∧",
                  *(["    Grammar.ByteDocument releasedBytes observation ∧"] if released else []),
                  *(f"    {claim} ∧" for _, claim in chain_claims),
                  "    ∀ y : ℝ, " + " ∧ ".join(claims) + " := by",
                  "  refine ⟨requestValue, originalValues, " + ("releasedValue, " if released else "")
                  + "requestValid, ?_, worldRoster, " + ("releasedValid, " if released else "")
                  + "".join(f"{proof}, " for proof, _ in chain_claims) + "?_⟩",
                  "  · " + material_proof + "exact List.Forall₂.nil", "  · intro y"])
    proofs = []
    for phase, exact in stages:
        link = f"({aggregate.MODULE}.possible_iff {phase}Worlds y)"
        proofs.append(f"{link}.symm.trans ({phase}Projection y)" if exact else f"fun h => {phase}Projection y ({link}.mpr h)")
    if released:
        proofs.append(f"fun h => ({aggregate.MODULE}.possible_iff baselineWorlds y).mp "
                      f"(releasedSubset y (({aggregate.MODULE}.possible_iff updateWorlds y).mpr h))")
    lines.append("    exact ⟨" + ", ".join(proofs) + "⟩")
    lines.extend(["#print axioms worldRoster", f"#print axioms {theorem}"])
    audits.extend((NAMESPACE + ".worldRoster", NAMESPACE + "." + theorem))


def render_study(selected, request, adopted_digest, attachments, budget, *, released=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.prospective_proxy"
            and type(request) is bytes and raw_digest(request) == adopted_digest, "PROSPECTIVE_NATIVE_BINDING")
    raw_issue, raw_update, raw_baseline = {}, {}, {}
    finding = prospective_proxy.evaluate_source(selected.value, attachments, request, released=released, budget=budget,
                                                raw_projections=raw_issue, raw_followup=raw_update if released else None,
                                                raw_baseline=raw_baseline)
    _resolved(finding)
    update = finding.get("followup")
    if released is not None:
        require(update is not None and update["released"] == released, "PROSPECTIVE_NATIVE_RELEASE")
        _resolved(update)
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"import {GRAPH}", f"import {discrimination.MODULE}", f"import {aggregate.MODULE}", f"import {wire_document_native.MODULE}",
                  f"namespace {NAMESPACE}", "open SciCert.Wire", "set_option maxRecDepth 40000",
                  "set_option maxHeartbeats 10000000"])
    audits = []
    docs, names = _originals(lines, audits, attachments, request, finding, released, budget)
    wrapper = decode(docs[finding["model_digest"]], budget.limits)
    model = decode(docs[wrapper["physical_model"]], budget.limits)
    laws = {k: spec["dynamics"] for k, spec in sorted(model["worlds"].items())}
    prediction = finding["prediction"]
    require(set(laws.values()) == set(raw_issue) and set(laws) == set(prediction["worlds"])
            and (update is None or set(raw_update) == set(raw_issue) and set(update["worlds"]) == set(laws)),
            "PROSPECTIVE_NATIVE_ROSTER")
    n = _study(lines, finding, wrapper, model, laws)
    baseline = finding["baseline_finding"]
    require(set(raw_baseline) == set(raw_issue) and set(baseline["worlds"]) == set(laws), "PROSPECTIVE_NATIVE_ROSTER")
    for i, (name, pin) in enumerate(laws.items()):
        issued = prediction["worlds"][name]
        followup = update["worlds"][name] if update else None
        require(issued["dynamics"] == pin and (followup is None or followup["dynamics"] == pin),
                "PROSPECTIVE_NATIVE_ROSTER")
        prospective_proxy_world.render(lines, audits, i, name, pin, n, issued, raw_issue[pin], budget,
                                       finding=finding, baseline=baseline["worlds"][name], baseline_data=raw_baseline[pin],
                                       followup=followup, update_data=raw_update.get(pin))
    baseline_exact = baseline["result_kind"] == prospective_proxy.EXACT
    before = baseline["identified_target_intervals" if baseline_exact else "target_enclosure_intervals"]
    _aggregate(lines, audits, "baseline", baseline["worlds"], before, baseline["result_kind"], budget)
    stages = [("baseline", baseline_exact), ("issued", finding["result_kind"] == prospective_proxy.EXACT)]
    discrimination.render(lines, audits, laws, prediction, budget)
    _aggregate(lines, audits, "issued", prediction["worlds"], prediction["reading_center_support"], finding["result_kind"], budget)
    if update:
        exact = update["result_kind"] == prospective_proxy.EXACT
        intervals = update["identified_target_intervals" if exact else "target_enclosure_intervals"]
        _aggregate(lines, audits, "update", update["worlds"], intervals, update["result_kind"], budget)
        stages.append(("update", exact))
        require(update["baseline_target_intervals"] == before, "PROSPECTIVE_NATIVE_BASELINE")
        _narrowing(lines, audits, len(laws), before, intervals, update["narrowing"], exact, budget)
    chain_claims = prospective_proxy_chains.render(lines, audits, docs, finding, wrapper, laws, n, budget)
    _original_claim(lines, audits, names, laws, stages, released is not None, chain_claims)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    helpers = (joint, physical, aggregate, discrimination, prospective_proxy_world, prospective_proxy_chains,
               proxy_calibration_native, *proxy_calibration_native.CHAIN_HELPERS,
               prospective_proxy, calibrated_proxy_history, continuous_forward_worlds, finite_world_measurements,
               affine_worlds, forward_worlds, history_discrimination, measurement_context, evidence, measurement_inference,
               affine_feasibility, affine_projection, calibrated_history_projection, closed_intervals, continuous_forward,
               proxy_calibration, feasibility, projection, measures, wire_document_native)
    chains = prospective_proxy_chains.receipt(finding, audits)
    native = check_owned_source(installation, MODULES, METHODS, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)], source_limit=budget.limits.bytes)
    update = finding.get("followup")
    return {"format": FORMAT, "source_sha256": raw_digest(source), "binding": binding, "module_lock_sha256": lock,
            "adopted_request_sha256": adopted_digest, "finding": finding,
            "registered_acquisition_metadata_kernel_checked": True,
            "original_future_reading_projection_kernel_checked": True, "fitted_calibration_domain_kernel_checked": True,
            "original_calibration_graph_reading_projection_kernel_checked": True,
            "baseline_fitted_target_kernel_checked": True, "future_reading_discrimination_kernel_checked": True,
            "physical_target_narrowing_kernel_checked": update is not None,
            "future_reading_attainment_kernel_checked": finding["result_kind"] == prospective_proxy.EXACT,
            "released_target_projection_kernel_checked": update is not None,
            "released_observation_and_world_status_kernel_checked": update is not None,
            "released_reading_target_existence_equivalence_kernel_checked": update is not None,
            "released_target_attainment_kernel_checked": update is not None and update["result_kind"] == prospective_proxy.EXACT,
            **({"release_sha256": update["released"]} if update else {}), **chains,
            "source_binding": "host scientific language admission", "digest_computation": "host SHA-256",
            "independent_acquisition_established": False, "scientific_qualification_established": False, "native": native}


def certify_release(source, request, *, binding, adopted_digest, attachments, released, installation, proof_path, dependencies=(), budget=None):
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    require(type(source) is bytes and type(released) is str, "PROSPECTIVE_NATIVE_RELEASE")
    budget = budget or Budget(Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192))
    selected = bind_source(source, dependencies=dependencies).binding(binding)
    code, audits, finding, lock = render_study(selected, request, adopted_digest, attachments, budget, released=released)
    return certify_rendered(source, binding=binding, adopted_digest=adopted_digest, installation=installation,
                            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
