"""Bind calibrated target projections to reconstructed original worlds in the Lean kernel."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import affine_worlds, calibrated_proxy_history, finite_world_measurements, forward_worlds
from scicert.numerics import affine_feasibility, affine_projection, calibrated_history_projection, closed_intervals
from scicert.numerics import continuous_forward, proxy_calibration
from scicert.packages import measurement_inference

from . import joint_identification_native as joint, proxy_calibration_native as inverse
from . import calibrated_projection_aggregate as aggregate
from .scientific import bind_source


FORMAT = "scicert-native-calibrated-projection/1"
NAMESPACE = "SciCertCalibratedProjection"
TREE = "SciCert.UQ.CalibratedProjection"
ORIGINALS = "SciCert.UQ.CalibratedHistoryOriginals"
MODULES = [*inverse.MODULES, "SciCert.Wire.StableSort", "SciCert.Statistics.ContinuousForwardOriginals", "SciCert.UQ.Transport",
           "SciCert.UQ.TriangularHistoryEnvelope", TREE, ORIGINALS, aggregate.MODULE]
METHODS = list(dict.fromkeys([*inverse.METHODS, *feasibility.METHODS, *projection.METHODS,
                              "List.stableSort_eq_mergeSort",
                              TREE + ".check_iff", ORIGINALS + ".world_exact", ORIGINALS + ".world_enclosed",
                              ORIGINALS + ".World.channel_covered", ORIGINALS + ".response_encloses",
                              *aggregate.METHODS]))


def _endpoint(item, budget):
    value, point, weights = item
    return ("⟨" + feasibility._rational(value, budget) + "," + feasibility._numbers(point, budget) +
            "," + feasibility._numbers(weights, budget) + "⟩")


def _leaf(cert, budget):
    return ".leaf " + _endpoint(cert["lower"], budget) + " " + _endpoint(cert["upper"], budget)


def _tree(lines, i, prior, raw, ordered, budget):
    """Index only recorded paths; a Farkas certificate closes its entire subtree."""
    counts = [len(raw["channels"][k]["nominal_bands"]) for k in ordered]
    trie = {}
    for field in ("branches", "exclusions"):
        for item in raw[field]:
            names = list(item["bands"])
            depth = len(names)
            require(names == ordered[:depth] and (field == "exclusions" or depth == len(ordered)),
                    "CALIBRATED_NATIVE_BRANCH_PATH")
            labels = (*prior, *(("channel", k, side) for k in names for side in ("lower", "upper")))
            require(item["row_labels"] == labels, "CALIBRATED_NATIVE_BRANCH_ROWS")
            node = trie
            for d, k in enumerate(names):
                budget.tick()
                j = item["bands"][k]
                require(type(j) is int and 0 <= j < counts[d] and None not in node,
                        "CALIBRATED_NATIVE_BRANCH_PATH")
                node = node.setdefault(j, {})
            require(not node, "CALIBRATED_NATIVE_DUPLICATE_BRANCH")
            node[None] = (field, item)

    serial = 0

    def visit(node, depth):
        nonlocal serial
        budget.tick()
        if None in node:
            field, item = node[None]
            term = (_leaf(item["projection"], budget) if field == "branches" else
                    ".exclude " + feasibility._numbers(item["multipliers"], budget))
        else:
            require(depth < len(counts) and len(node) == counts[depth]
                    and all(j in node for j in range(counts[depth])), "CALIBRATED_NATIVE_INCOMPLETE_BRANCHES")
            term = ".split " + joint._list(visit(node[j], depth + 1) for j in range(counts[depth]))
        name = f"world{i}Tree{serial}"
        serial += 1
        lines.append(f"def {name} : {TREE}.Tree := {term}")
        return name

    return visit(trie, 0)


def _proved(lines, audits, name, statement, code):
    lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, code))
    _audit(lines, audits, name)


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _bands(pairs, budget):
    return joint._list(inverse._band(pair, budget) for pair in pairs)


def _original_docs(names, pins):
    return joint._list(f"({joint._string(pin)},{names[pin]}Value)" for pin in sorted(set(pins)))


def _profile_detail(stem, fields, budget):
    values = [closed_intervals.endpoint(v) for v in
              (*fields["age_bounds"], fields["reduction_error"], fields["structural_error"])]
    return (f"[{stem}.ageLower,{stem}.ageUpper,{stem}.reduction,{stem}.structural]",
            feasibility._numbers(values, budget))


def sensor_coverage(lines, audits, i, world, dimension, ordered, raw, published, budget, *, prove, audit):
    for j, channel in enumerate(ordered):
        sensor = published["channels"][channel]
        original, claimed = _profile_detail("c.response", sensor, budget)
        leaf = _leaf(raw["channels"][channel]["prior_projection"], budget)
        check = f"sensorCheck{i}_{j}"
        leaf_name = f"sensorTree{i}_{j}"
        domain = inverse._band(sensor["calibration_domain"], budget)
        extent = inverse._band(sensor["prior_input_enclosure"], budget)
        covered = f"{check} = some (({joint._string(channel)},{_bands(sensor['nominal_input_bands'], budget)},{claimed}),"
        covered += f"(some {domain},some [{extent}]))"
        evaluated = (f"{TREE}.check {dimension} w.prior c.response.base c.response.coefficients "
                     f"c.response.radius [] {leaf_name}")
        lines.extend([
            f"def {leaf_name} : {TREE}.Tree := {leaf}",
            f"def {check} : Option ((String × List (ℚ × ℚ) × List ℚ) × "
            "(Option (ℚ × ℚ) × Option (List (ℚ × ℚ)))) := do",
            f"  let w ← {world}",
            f"  let c ← w.channels[{j}]?",
            f"  return ((c.name,c.sensor.bands,{original}),({ORIGINALS}.curveDomain? c.calibration.knots,{evaluated}))"])
        prove(lines, audits, f"sensorCoverage{i}_{j}", covered, "CALIBRATED_NATIVE_SENSOR_COVERAGE")
        theorem = f"physicalCalibrationCoverage{i}_{j}"
        lines.extend([
            f"theorem {theorem} (w : {ORIGINALS}.World {dimension}) (hw : {world} = some w)",
            f"    (c : {ORIGINALS}.Channel w.box w.centered) (hc : w.channels[{j}]? = some c)",
            f"    (x : Fin {dimension} → ℝ) (hx : {feasibility.MODULE}.Fits {dimension} w.prior x)",
            "    (d : ℝ) (hd : |d| ≤ (c.probe.profile.structural : ℝ)) :",
            f"    ∃ s ∈ c.calibration.segments, {inverse.CALIBRATION}.inside (s.x0,s.x1) (c.probe.profile.reference x d) := by",
            f"  have facts : ({ORIGINALS}.curveDomain? c.calibration.knots,{evaluated}) = "
            f"(some {domain},some [{extent}]) := by",
            f"    simpa [{check}, hw, hc] using congrArg (Option.map Prod.snd) sensorCoverage{i}_{j}",
            f"  exact w.channel_covered c {leaf_name} {extent} {domain} (congrArg Prod.snd facts) "
            "(congrArg Prod.fst facts) (by decide +kernel) (by decide +kernel) x hx d hd"])
        audit(lines, audits, theorem)


def _chain_channels(lines, audits, i, dimension, ordered, finding):
    claims = []
    chain_pins = finding.get("calibration_chains", {})
    channels = sorted(finding["calibrations"])
    for j, channel in enumerate(ordered):
        if finding["calibrations"][channel] not in chain_pins:
            continue
        stages = f"{inverse.NAMESPACE}.chainAt{channels.index(channel)}Stages"
        claim = f"channelChain{i}_{j}"
        registration = f"channelStages{i}_{j}"
        lookup = (f"(checkedWorld{i}.bind fun w => w.channels[{j}]?.bind "
                  f"(fun c => c.calibration.chainStages))")
        _proved(lines, audits, registration, f"{lookup} = some {stages}", "CALIBRATED_NATIVE_CHAIN_STAGES")
        lines.extend([
            f"def {claim} (source : Option ({ORIGINALS}.World {dimension})) : Prop := ∀ w, source = some w →",
            f"  ∀ c, w.channels[{j}]? = some c → c.calibration.chainStages = some {stages} ∧",
            f"    (∀ x : ℝ, c.readingAt x ↔ ∃ y : ℝ, {inverse.ORIGINALS}.chainGraph {stages} x y ∧",
            f"      ∃ v : ℝ, {inverse.CALIBRATION}.inside c.calibration.readingBand v ∧ "
            "|v-y| ≤ (c.calibration.discrepancy : ℝ))",
            f"theorem {claim}Sound : {claim} checkedWorld{i} := by",
            "  intro w hw c hc",
            f"  have stageMatch : c.calibration.chainStages = some {stages} := by",
            f"    simpa [hw, hc] using {registration}",
            "  refine ⟨stageMatch,?_⟩",
            "  intro x",
            f"  exact ({inverse.ORIGINALS}.components_reading_iff c.calibration x).symm.trans",
            f"    ({inverse.ORIGINALS}.components_chain_reading_iff c.calibration {stages} stageMatch x)"])
        _audit(lines, audits, claim + "Sound")
        claims.append(claim)
    return claims


def _world(lines, audits, i, name, pin, names, finding, model, readings, data, budget):
    prior, target, channels, raw, observations, curve_docs = data
    axes = tuple(sorted(model["nuisance_bounds"]))
    ordered = sorted(channels, key=lambda k: (len(raw["channels"][k]["nominal_bands"]), k))
    published = finding["worlds"][name]
    replay = calibrated_proxy_history._report_world(raw, prior, axes, target, channels, observations, curve_docs, budget)
    require(published == {"dynamics": pin, **replay}, "CALIBRATED_NATIVE_PUBLISHED_WORLD")
    exact = published["result_kind"] == "exact-attainable-set"
    prior_set = published["prior_target_intervals" if exact else "prior_target_enclosure_intervals"]
    fit_set = published["identified_target_intervals" if exact else "target_enclosure_intervals"]
    wrapper, physical = finding["model_digest"], finding["physical_model"]
    ids = " ".join(map(joint._string, (wrapper, physical, pin, finding["target_id"], name)))
    inventories = " ".join(joint._list(map(joint._string, keys)) for keys in
                           (axes, sorted(model["nuisance_constraints"]), sorted(readings)))
    lines.extend([
        f"def recoverWorld{i} (wrapper model request : Value) (curves readings laws : List (String × Value)) := do",
        f"  let law ← laws.lookup {joint._string(pin)}",
        f"  {ORIGINALS}.reconstruct wrapper model law request curves readings {ids} {inventories}",
        f"def checkedWorld{i} := recoverWorld{i} {names[wrapper]}Value {names[physical]}Value requestValue "
        "curveValues readingValues lawValues",
        f"def priorSet{i} : List (ℚ × ℚ) := {_bands(prior_set, budget)}",
        f"def fitSet{i} : List (ℚ × ℚ) := {_bands(fit_set, budget)}",
    ])
    _proved(lines, audits, f"worldKind{i}", f"checkedWorld{i}.map (fun w => w.exact) = some {str(exact).lower()}",
            "CALIBRATED_NATIVE_WORLD_KIND")

    original, claimed = _profile_detail("w.target", published["target"], budget)
    _proved(lines, audits, f"targetProfile{i}", f"checkedWorld{i}.map (fun w => {original}) = some {claimed}",
            "CALIBRATED_NATIVE_TARGET_PROFILE")
    sensor_coverage(lines, audits, i, f"checkedWorld{i}", len(axes), ordered, raw, published, budget,
                    prove=_proved, audit=_audit)
    chain_claims = _chain_channels(lines, audits, i, len(axes), ordered, finding)
    tree = _tree(lines, i, tuple(prior), raw, ordered, budget)
    for fit in (False, True):
        mode = "fit" if fit else "prior"
        entries = "w.sensors" if fit else "[]"
        flag = str(fit).lower()
        cert = tree if fit else "(" + _leaf(raw["prior_projection"], budget) + ")"
        check = f"{TREE}.check {len(axes)} w.prior w.target.base w.target.coefficients w.target.radius {entries} {cert}"
        decl = f"{mode}Checked{i}"
        ranges = f"{mode}Set{i}"
        pred = f"physical{mode.title()}{i}"
        lines.append(f"def {decl} := checkedWorld{i}.bind fun w => {check}")
        _proved(lines, audits, f"{mode}Certificate{i}", f"{decl} = some {ranges}", "CALIBRATED_NATIVE_PROJECTION")
        rel = "↔" if exact else "→"
        lines.extend([
            f"def {pred} (y : ℝ) : Prop := ∃ w, checkedWorld{i} = some w ∧ w.realizable {flag} y",
            f"theorem {mode}Range{i} (y : ℝ) : {pred} y {rel} {projection.MODULE}.covers y {ranges} := by",
            f"  have hc := {mode}Certificate{i}",
            f"  cases hw : checkedWorld{i} with",
            f"  | none => simp [{decl}, hw] at hc",
            "  | some w =>",
            f"    have good : {check} = some {ranges} := by simpa [{decl}, hw] using hc",
            f"    have projected : w.possible {flag} y ↔ {projection.MODULE}.covers y {ranges} :=",
            f"      ({TREE}.check_iff good w.target_radius_nonneg y).symm"])
        if exact:
            lines.extend([f"    have hx : w.exact = true := by simpa [hw] using worldKind{i}",
                          f"    simpa [{pred}, hw] using (({ORIGINALS}.world_exact w {flag} y hx).trans projected)"])
        else:
            lines.extend([f"    intro h", f"    have hp : w.realizable {flag} y := by simpa [{pred}, hw] using h",
                          f"    exact projected.mp ({ORIGINALS}.world_enclosed w {flag} y hp)"])
        _audit(lines, audits, f"{mode}Range{i}")
    return {"world_id": name, "index": i, "prior": prior_set, "conditioned": fit_set, "exact": exact,
            "chain_claims": chain_claims}


def render(source, request, *, binding, adopted_digest, attachments, dependencies=(), budget=None):
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(type(source) is bytes and type(request) is bytes and raw_digest(request) == adopted_digest,
            "JOINT_IDENTIFICATION_REQUEST_DIGEST")
    selected = bind_source(source, dependencies=dependencies).binding(binding)
    return render_study(selected, request, adopted_digest, attachments, budget)


def render_study(selected, request, adopted_digest, attachments, budget):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibrated_history_set",
            "PROXY_NATIVE_SOURCE")
    code, audits, finding = render_value(selected.value, request, adopted_digest, attachments, budget)
    return code, audits, finding, selected.module_lock_sha256


def render_value(value, request, adopted_digest, attachments, budget, *, imports=True, shared_documents=None, evaluated=None):
    finding, raw = (None, {}) if evaluated is None else evaluated
    (originals, audits, finding), materials = inverse.render_value(
        value, request, adopted_digest, attachments, budget, raw_projections=raw,
        imports=imports, shared_documents=shared_documents, finding=finding)
    docs, physical, curves, readings, worlds = materials
    require(set(raw) == set(worlds.values()), "CALIBRATED_NATIVE_PUBLISHED_WORLD")
    model = decode(docs[physical], budget.limits)
    names = {pin: f"doc{i}" for i, pin in enumerate(docs)}
    lines = SourceLines(budget.limits.bytes)
    if imports:
        lines.extend([f"import {ORIGINALS}", f"import {aggregate.MODULE}"])
    lines.extend([originals.rstrip("\n"), f"namespace {NAMESPACE}",
                  f"open SciCert.Wire {inverse.NAMESPACE}", "set_option maxRecDepth 40000",
                  "set_option maxHeartbeats 10000000"])
    captures = []
    for role, pins in (("curve", curves.values()), ("reading", readings.values()), ("law", worlds.values())):
        original_pins = sorted(set(pins))
        blobs = joint._list(f"({joint._string(p)},{names[p]}Bytes)" for p in original_pins)
        lines.append(f"def {role}Bytes : List (String × List UInt8) := {blobs}")
        lines.append(f"def {role}Values : List (String × Value) := {_original_docs(names, original_pins)}")
        captures.append("  · " + "".join(f"apply List.Forall₂.cons ⟨rfl, {names[p]}Valid⟩; " for p in original_pins)
                        + "exact List.Forall₂.nil")
    specs = []
    for i, (world, pin) in enumerate(sorted(worlds.items())):
        budget.tick()
        specs.append(_world(lines, audits, i, world, pin, names, finding, model, readings, raw[pin], budget))
    exact = all(s["exact"] for s in specs)
    require(finding["result_kind"] == ("exact-attainable-set" if exact else "outer-enclosure"),
            "CALIBRATED_NATIVE_PUBLISHED_RESULT_KIND")
    for field, key in (("prior", "prior_target_intervals" if exact else "prior_target_enclosure_intervals"),
                       ("conditioned", "identified_target_intervals" if exact else "target_enclosure_intervals")):
        pieces = closed_intervals.union(p for s in specs for p in closed_intervals.components(s[field]))
        require(finding[key] == forward_worlds.wire_intervals(pieces, budget), "CALIBRATED_NATIVE_PUBLISHED_UNION")
    aggregate.render(lines, audits, specs, finding, budget)
    # The final claim quantifies over the interpretations of every original byte document.
    # The physical membership predicate is independent of witness and interval literals.
    predicates = joint._list(
        f"(fun y : ℝ => ∃ w, recoverWorld{s['index']} wrapper model request curves readings laws = some w ∧ "
        "w.realizable conditioned y)" for s in specs)
    lines.extend([
        "def fromOriginals (wrapper model request : Value) (curves readings laws : List (String × Value))",
        f"    (conditioned : Bool) := {aggregate.MODULE}.anyPhysical {predicates}",
        "def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) => "
        "b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)"])
    relation = "↔" if exact else "→"
    name = "original_target_sets" if exact else "original_target_enclosures"
    roster = joint._list(map(joint._string, sorted(worlds)))
    wrapper = names[finding["model_digest"]]
    model_name = names[physical]
    chain_claims = [(s["index"], claim) for s in specs for claim in s["chain_claims"]]
    if chain_claims:
        chain_terms = " ∧ ".join(f"{claim} (recoverWorld{i} wrapper model request curves readings laws)"
                                 for i, claim in chain_claims)
        chain_proofs = ", ".join(claim + "Sound" for _, claim in chain_claims)
        lines.extend([
            "theorem originalProjectionChains : ∃ wrapper model request curves readings laws,",
            f"    Grammar.ByteDocument {wrapper}Bytes wrapper ∧ Grammar.ByteDocument {model_name}Bytes model ∧",
            "    Grammar.ByteDocument requestBytes request ∧ documentsMatch curveBytes curves ∧",
            "    documentsMatch readingBytes readings ∧ documentsMatch lawBytes laws ∧",
            f'    roster model "worlds" {roster} = some () ∧ {chain_terms} := by',
            f"  refine ⟨{wrapper}Value, {model_name}Value, requestValue, curveValues, readingValues, lawValues,",
            f"    {wrapper}Valid, {model_name}Valid, requestValid, ?_, ?_, ?_, worldsComplete, {chain_proofs}⟩",
            *captures])
        _audit(lines, audits, "originalProjectionChains")
    lines.extend([
        f"theorem {name} : ∃ wrapper model request curves readings laws,",
        f"    Grammar.ByteDocument {wrapper}Bytes wrapper ∧ Grammar.ByteDocument {model_name}Bytes model ∧",
        "    Grammar.ByteDocument requestBytes request ∧ documentsMatch curveBytes curves ∧",
        "    documentsMatch readingBytes readings ∧ documentsMatch lawBytes laws ∧",
        f'    roster model "worlds" {roster} = some () ∧',
        f"    ∀ y : ℝ, (fromOriginals wrapper model request curves readings laws false y {relation} "
        f"{projection.MODULE}.covers y priorPublished) ∧",
        f"      (fromOriginals wrapper model request curves readings laws true y {relation} "
        f"{projection.MODULE}.covers y fitPublished) := by",
        f"  refine ⟨{wrapper}Value, {model_name}Value, requestValue, curveValues, readingValues, lawValues,",
        f"    {wrapper}Valid, {model_name}Valid, requestValid, ?_, ?_, ?_, worldsComplete, ?_⟩",
        *captures, "  · intro y", "    constructor"])
    for phase in ("prior", "fit"):
        proof = (f"({aggregate.MODULE}.possible_iff {phase}Worlds y).symm.trans ({phase}Projection y)" if exact else
                 f"fun h => {phase}Projection y (({aggregate.MODULE}.possible_iff {phase}Worlds y).mpr h)")
        lines.append("    · exact " + proof)
    _audit(lines, audits, name)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock):
    chains = inverse.chain_receipt(finding, audits, namespace=inverse.NAMESPACE)
    if chains:
        require(f"{NAMESPACE}.originalProjectionChains" in audits, "CALIBRATED_NATIVE_CHAIN_AUDITS")
    helpers = (joint, inverse, aggregate, measurement_inference, calibrated_proxy_history, calibrated_history_projection,
               proxy_calibration, affine_worlds, finite_world_measurements, forward_worlds, continuous_forward,
               affine_projection, affine_feasibility, closed_intervals, feasibility, projection, wire_document_native,
               *(inverse.CHAIN_HELPERS if chains else ()))
    native = check_owned_source(installation, MODULES, METHODS, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in dict.fromkeys(helpers))],
                                source_limit=budget.limits.bytes)
    exact = finding["result_kind"] == "exact-attainable-set"
    return {"format": FORMAT, "source_sha256": raw_digest(source), "module_lock_sha256": lock, "binding": binding,
            "adopted_request_sha256": adopted_digest, "finding": finding, "native": native,
            "calibration_inverse_sets_kernel_checked": True, "simulation_input_charts_kernel_checked": True,
            "calibration_original_bytes_kernel_checked": True, "simulation_response_kernel_checked": True,
            "prior_calibration_domain_coverage_kernel_checked": True, "branch_projections_kernel_checked": True,
            "original_physical_target_projection_kernel_checked": True,
            "per_world_and_aggregate_ranges_kernel_checked": True, "prior_target_set_kernel_checked": exact,
            "identified_target_set_kernel_checked": exact, "target_enclosure_kernel_checked": not exact,
            "published_witness_binding": "host named-row comparison to kernel-checked ordered certificates",
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "independent_acquisition_established": False, "scientific_qualification_established": False, **chains}


def certify(source, request, *, binding, adopted_digest, attachments, installation, proof_path, dependencies=(), budget=None):
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192))
    code, audits, finding, lock = render(source, request, binding=binding, adopted_digest=adopted_digest,
                                         attachments=attachments, dependencies=dependencies, budget=budget)
    return certify_rendered(source, binding=binding, adopted_digest=adopted_digest, installation=installation,
                            proof_path=proof_path, budget=budget, code=code, audits=audits, finding=finding, lock=lock)
