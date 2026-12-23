"""Certify per-channel proxy calibration inverses from original scientific evidence."""
from pathlib import Path
import re

from scicert.core import measures, wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.evidence import calibrated_originals, calibrated_proxy_history
from scicert.numerics import closed_intervals, proxy_calibration
from scicert.packages import measurement_inference
from scicert.packages.evidence import original_bytes

from . import joint_identification_native as joint
from .scientific import bind_source


FORMAT = "scicert-native-proxy-calibration/1"
NAMESPACE = "SciCertCalibratedReadings"
CALIBRATION = "SciCert.UQ.ProxyCalibration"
COMPOSITION = "SciCert.UQ.ProxyCalibrationComposition"
ORIGINALS = "SciCert.UQ.ProxyCalibrationOriginals"
CHAIN_METHODS = [ORIGINALS + "." + name for name in ("Chain.graph_iff", "Transfer.chain_graph_iff",
                                                   "Result.chain_graph_iff", "components_chain_reading_iff")]
CHAIN_HELPERS = (calibrated_originals, measures, proxy_calibration)
MODULES = [*joint.WIRE, wire_document_native.MODULE, *joint.MEASURES, feasibility.MODULE,
           projection.MODULE, joint.ORIGINALS, CALIBRATION, COMPOSITION, ORIGINALS]
METHODS = [wire_document_native.METHOD, projection.MODULE + ".covers_normalize",
           CALIBRATION + ".inverse_segment_iff", CALIBRATION + ".curve_inverse_iff",
           COMPOSITION + ".checked_graph_iff", COMPOSITION + ".checked_total", ORIGINALS + ".components_iff", ORIGINALS + ".components_reading_iff",
           ORIGINALS + ".components_original_reading_iff", ORIGINALS + ".admitInputChart_iff", *CHAIN_METHODS]

_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_CHAIN_MARKER = re.compile(r"([A-Za-z][A-Za-z0-9_]*)ChainIdentity([1-9][0-9]*)_([0-9a-f]{64})_([0-9a-f]{64})")


def _chart(chart, budget):
    (kind, dimension, origin), scale, offset = chart
    ty = "." + kind + " ⟨" + ",".join(map(str, dimension)) + "⟩"
    if kind == "point":
        ty += " " + joint._string(origin)
    return f"⟨{ty},{feasibility._rational(scale, budget)},{feasibility._rational(offset, budget)}⟩"


def _chain_stages(lines, stem, pin, doc, tables, budget):
    cached = tables.get(pin) if tables is not None else None
    if cached is not None:
        original, declaration, stage_pins = cached
        require(doc == original, "PROXY_NATIVE_DOCUMENT_BYTES")
        lines.append(f"abbrev {stem}Stages := {declaration}")
        return stage_pins
    stage_pins = calibrated_originals.calibration_chains((pin,), lambda _: doc, budget)[pin]
    previous = measures.unit(doc["input_unit"], budget)
    stages = []
    for index, stage in enumerate(doc["stages"]):
        output = measures.unit(stage["output_unit"], budget)
        knots = proxy_calibration._read_knots(stage["knots"], previous, output, budget)
        pairs = joint._list(f"({feasibility._rational(x, budget)},{feasibility._rational(y, budget)})" for x, y in knots)
        name = f"{stem}Stage{index}"
        lines.append(f"def {name} : {ORIGINALS}.ChainStage := ⟨{_chart(previous, budget)},{_chart(output, budget)},{pairs}⟩")
        stages.append(name)
        previous = output
    require(previous == measures.unit(doc["output_unit"], budget), "PROXY_NATIVE_TERMINAL_CHART")
    declaration = stem + "Stages"
    lines.append(f"def {declaration} : List {ORIGINALS}.ChainStage := {joint._list(stages)}")
    if tables is not None:
        tables[pin] = (doc, declaration, stage_pins)
    return stage_pins


def emit_chain(lines, stem, curve_pin, doc, recovered, budget, *, transfer=False, tables=None):
    """Emit one ordered instrument proof. The caller prints and audits the returned relative names.

    `recovered` is an owned Lean expression of type Option Result, or Option Transfer for a forecast.
    A shared table dictionary belongs to one generated namespace. Each use still checks its original recovery.
    """
    if doc["format"] != proxy_calibration.CHAIN_FORMAT:
        return []
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", stem) and _DIGEST.fullmatch(curve_pin), "PROXY_NATIVE_CHAIN")
    pins = _chain_stages(lines, stem, curve_pin, doc, tables, budget)
    stage_order = raw_digest(canonical(pins, budget.limits)).removeprefix("sha256:")
    marker = f"{stem}ChainIdentity{len(pins)}_{curve_pin[7:]}_{stage_order}"
    stages, checked, claim, proof = (stem + suffix for suffix in ("Stages", "StagesChecked", "Claim", "Original"))
    kind = "Transfer" if transfer else "Result"
    registered = f"({recovered}).bind {ORIGINALS}.{kind}.chainStages = some {stages}"
    terms = [f"r.chainStages = some {stages}",
             f"(∀ x y : ℝ, {COMPOSITION}.graph ({ORIGINALS}.segmentsOf r.knots) x y ↔ {ORIGINALS}.chainGraph {stages} x y)"]
    facts = ["registration", f"{ORIGINALS}.{kind}.chain_graph_iff r {stages} registration"]
    if not transfer:
        terms.append(f"(∀ x : ℝ, {projection.MODULE}.covers x r.components ↔ ∃ y : ℝ, {ORIGINALS}.chainGraph {stages} x y ∧ "
                     f"∃ v : ℝ, {CALIBRATION}.inside r.readingBand v ∧ |v-y| ≤ (r.discrepancy : ℝ))")
        facts.append(f"{ORIGINALS}.components_chain_reading_iff r {stages} registration")
    lines.extend([
        f"theorem {checked} : {registered} := " + kernel_decision(registered, "PROXY_NATIVE_CHAIN_STAGES"),
        f"def {claim} (source : Option {ORIGINALS}.{kind}) : Prop := ∃ r, source = some r ∧ " + " ∧ ".join(terms),
        f"theorem {proof} : {claim} ({recovered}) := by",
        f"  obtain ⟨r,hr,registration⟩ := Option.bind_eq_some_iff.mp {checked}",
        "  exact ⟨r,hr," + ",".join(facts) + "⟩",
        f"theorem {marker} : {stages}.length = {len(pins)} ∧ {claim} ({recovered}) := ⟨rfl,{proof}⟩",
    ])
    return [checked, proof, marker]


def chain_receipt(finding, audits, *, namespace=None):
    """Match every published chain and its stage order to an audited original recovery."""
    reported = finding.get("calibration_chains", {})
    require(type(reported) is dict, "PROXY_NATIVE_CHAIN_ROSTER")
    expected = {}
    for pin, stages in reported.items():
        require(type(pin) is str and _DIGEST.fullmatch(pin) and type(stages) is list
                and 1 <= len(stages) <= proxy_calibration.MAX_STAGES
                and all(type(s) is str and _DIGEST.fullmatch(s) for s in stages), "PROXY_NATIVE_CHAIN_ROSTER")
        expected[pin] = (len(stages), raw_digest(canonical(stages)))
    names, found = set(audits), set()
    for name in names:
        scope, _, local = name.rpartition(".")
        if namespace is not None and scope != namespace:
            continue
        marker = _CHAIN_MARKER.fullmatch(local)
        if marker is None:
            continue
        stem, count, pin_hex, order_hex = marker.groups()
        pin = "sha256:" + pin_hex
        require(expected.get(pin) == (int(count), "sha256:" + order_hex)
                and f"{scope}.{stem}StagesChecked" in names and f"{scope}.{stem}Original" in names,
                "PROXY_NATIVE_CHAIN_AUDITS")
        found.add(pin)
    require(found == reported.keys(), "PROXY_NATIVE_CHAIN_ROSTER")
    return {"original_calibration_chains_kernel_checked": True, "original_calibration_chains": reported} if found else {}


def _materials(finding, wrapper_pin, attachments, budget):
    def original(pin):
        budget.tick()
        return original_bytes(attachments, pin, error_code="PROXY_NATIVE_ORIGINAL", nonempty=True)

    wrapper = decode(original(wrapper_pin), budget.limits)
    physical_pin = wrapper["physical_model"]
    model = decode(original(physical_pin), budget.limits)
    worlds = {k: v["dynamics"] for k, v in model["worlds"].items()}
    readings = {k: v["source"] for k, v in model["channels"].items()}
    curves = wrapper["calibrations"]
    pins = {wrapper_pin, physical_pin, *worlds.values(), *readings.values(), *curves.values()}
    require(finding["physical_model"] == physical_pin and finding["calibrations"] == curves
            and finding["simulation_digests"] == sorted(set(worlds.values()))
            and finding["measurement_digests"] == sorted(readings.values())
            and finding["originals"] == sorted(pins) and set(finding["worlds"]) == set(worlds)
            and all(finding["worlds"][w]["dynamics"] == p and set(finding["worlds"][w]["channels"]) == set(readings)
                    for w, p in worlds.items()), "PROXY_NATIVE_PUBLISHED_ROSTER")
    documents = {pin: original(pin) for pin in sorted(pins)}
    return documents, physical_pin, curves, readings, worlds


def _band(pair, budget):
    require(type(pair) is list and len(pair) == 2, "PROXY_NATIVE_PUBLISHED_INTERVALS")
    lo, hi = (feasibility._rational(closed_intervals.endpoint(v), budget) for v in pair)
    return f"({lo},{hi})"


def _channel(lines, i, documents, pins, target, channel, published, curve_doc, tables, budget):
    wrapper, model, curve, reading = (documents[p] for p in pins)
    roles = (wrapper, model, curve, reading, "request")
    parameters = " ".join(map(joint._string, (*pins, target, channel)))
    values = " ".join(d + "Value" for d in roles)
    variables = ("w", "m", "c", "o", "q")
    captures = " ∧ ".join(f"Grammar.ByteDocument {d}Bytes {v}" for d, v in zip(roles, variables, strict=True))
    witnesses = ", ".join([*(d + "Value" for d in roles), "r", *(d + "Valid" for d in roles), "hr"])
    comparison = f"recovered{i}.map {ORIGINALS}.Result.components = some published{i}"
    # Keep all supplied components in their original order. Equality to the
    # kernel's normalized inverse checks both the gaps and the presentation.
    intervals = published["calibration_preimage"]
    require(type(intervals) is list, "PROXY_NATIVE_PUBLISHED_INTERVALS")
    bands = joint._list(_band(pair, budget) for pair in intervals)
    discrepancy = feasibility._rational(closed_intervals.endpoint(published["calibration_output_discrepancy"]), budget)
    metadata = (f"recovered{i}.map (fun r => (r.readingBand,r.ageBand,r.discrepancy)) = some "
                f"({_band(published['reading_bounds'], budget)},{_band(published['reading_age_bounds'], budget)},"
                f"{discrepancy})")
    lines.extend([
        f"def recover{i} (w m c o q : Value) := {ORIGINALS}.reconstruct w m c o q {parameters}",
        f"def recovered{i} := recover{i} {values}",
        f"def published{i} : List (ℚ × ℚ) := {bands}",
        f"theorem components{i} : {comparison} := " + kernel_decision(comparison, "PROXY_NATIVE_COMPONENTS"),
        f"theorem observedBounds{i} : {metadata} := " + kernel_decision(metadata, "PROXY_NATIVE_READING_BOUNDS"),
        f"theorem originalReading{i} : ∃ (w m c o q : Value) (r : {ORIGINALS}.Result),",
        f"    {captures} ∧ recover{i} w m c o q = some r ∧",
        f"    ∀ x : ℝ, {projection.MODULE}.covers x published{i} ↔ ∃ y : ℝ,",
        "      r.originalGraph x y ∧ ∃ v : ℝ,",
        f"      {CALIBRATION}.inside r.readingBand v ∧ |v-y| ≤ (r.discrepancy : ℝ) := by",
        f"  have matched := components{i}",
        f"  cases hr : recovered{i} with",
        "  | none => simp [hr] at matched",
        "  | some r =>",
        f"    have eqBands : r.components = published{i} := by simpa [hr] using matched",
        f"    refine ⟨{witnesses}, ?_⟩",
        "    intro x",
        "    rw [← eqBands]",
        f"    exact {ORIGINALS}.components_original_reading_iff r x",
    ])
    audits = [f"components{i}", f"observedBounds{i}", f"originalReading{i}"]
    stem = f"chainAt{i}"
    chain = emit_chain(lines, stem, pins[2], curve_doc, f"recovered{i}", budget, tables=tables)
    if chain:
        theorem = f"originalChainReading{i}"
        lines.extend([
            f"theorem {theorem} : ∃ (w m c o q : Value) (r : {ORIGINALS}.Result),",
            f"    {captures} ∧ recover{i} w m c o q = some r ∧ r.chainStages = some {stem}Stages ∧",
            f"    ∀ x : ℝ, {projection.MODULE}.covers x published{i} ↔ ∃ y : ℝ,",
            f"      {ORIGINALS}.chainGraph {stem}Stages x y ∧ ∃ v : ℝ,",
            f"      {CALIBRATION}.inside r.readingBand v ∧ |v-y| ≤ (r.discrepancy : ℝ) := by",
            f"  obtain ⟨r,hr,registration,_,inverse⟩ := {stem}Original",
            f"  have matched : r.components = published{i} := by simpa [hr] using components{i}",
            f"  refine ⟨{witnesses}, registration, ?_⟩",
            "  intro x",
            "  rw [← matched]",
            "  exact inverse x"])
        audits.extend([*chain, theorem])
    return audits


def render(source, request, *, binding, adopted_digest, attachments, budget, dependencies=(), raw_projections=None):
    require(type(source) is bytes and type(request) is bytes and raw_digest(request) == adopted_digest,
            "PROXY_NATIVE_REQUEST_DIGEST")
    selected = bind_source(source, dependencies=dependencies).binding(binding)
    rendered, _ = render_study(selected, request, adopted_digest, attachments, budget, raw_projections)
    return rendered


def render_study(selected, request, adopted_digest, attachments, budget, raw_projections=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.calibrated_history_set",
            "PROXY_NATIVE_SOURCE")
    (code, audits, finding), materials = render_value(
        selected.value, request, adopted_digest, attachments, budget, raw_projections=raw_projections)
    return (code, audits, finding, selected.module_lock_sha256), materials


def _document_alias(name, original, entry):
    require(type(entry) is tuple and len(entry) == 2 and type(entry[1]) is bytes and entry[1] == original,
            "PROXY_NATIVE_DOCUMENT_BYTES")
    shared = entry[0]
    require(type(shared) is str and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)+", shared),
            "PROXY_NATIVE_DOCUMENT_NAME")
    shared = "_root_." + shared
    return [
        f"def {name}Bytes : List UInt8 := {shared}Bytes",
        f"def {name}Value : SciCert.Wire.Value := {shared}Value",
        f"theorem {name}Valid : SciCert.Wire.Grammar.ByteDocument {name}Bytes {name}Value := {shared}Valid",
        f"#print axioms {name}Valid",
    ], [name + "Valid"]


def render_value(value, request, adopted_digest, attachments, budget, *, raw_projections=None, imports=True,
                 shared_documents=None, finding=None):
    """Render a calibrated invocation whose arguments and request were selected by its caller."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest, "PROXY_NATIVE_REQUEST_DIGEST")
    if finding is None:
        finding = calibrated_proxy_history.evaluate_source(value, attachments, request, budget=budget,
                                                          raw_projections=raw_projections)
    if finding["result_kind"] == "unresolved":
        diagnostic = finding["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    wrapper = value["model_digest"]
    require(finding["result_kind"] in ("exact-attainable-set", "outer-enclosure")
            and finding["model_digest"] == wrapper and finding["target_id"] == value["target_id"]
            and finding["request_sha256"] == adopted_digest, "PROXY_NATIVE_FINDING")
    materials = _materials(finding, wrapper, attachments, budget)
    docs, model, curves, readings, worlds = materials
    names = {pin: f"doc{i}" for i, pin in enumerate(docs)}
    lines = SourceLines(budget.limits.bytes)
    originals = [("request", adopted_digest, request), *((names[k], k, blob) for k, blob in docs.items())]
    unshared_size = sum(len(raw) for _, pin, raw in originals if shared_documents is None or pin not in shared_documents)
    require(unshared_size <= lines.remaining, "KERNEL_SOURCE_BYTE_LIMIT")
    if imports:
        lines.extend([f"import {wire_document_native.MODULE}", f"import {ORIGINALS}"])
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire", "set_option maxRecDepth 40000",
                  "set_option maxHeartbeats 10000000"])
    original_audits = []
    for name, pin, raw in originals:
        budget.tick()
        if shared_documents is not None and pin in shared_documents:
            declarations, document_audits = _document_alias(name, raw, shared_documents[pin])
        else:
            declarations, document_audits = wire_document_native.render_document(name, raw, source_limit=lines.remaining)
        lines.extend(declarations)
        original_audits.extend(document_audits)
    audits = []
    lines.extend(["def roster (v : Value) (key : String) (names : List String) : Option Unit := do",
                  "  let .object fs := v | none",
                  "  let _ ← Fields.object? names (← Fields.field? fs key)",
                  "  pure ()"])
    for key, inventory in (("channels", readings), ("worlds", worlds)):
        labels = joint._list(map(joint._string, sorted(inventory)))
        stmt = f"roster {names[model]}Value {joint._string(key)} {labels} = some ()"
        lines.append(f"theorem {key}Complete : {stmt} := " + kernel_decision(stmt, "PROXY_NATIVE_ROSTER"))
        audits.append(key + "Complete")
    curve_docs = {pin: decode(docs[pin], budget.limits) for pin in set(curves.values())}
    tables = {}
    for i, channel in enumerate(sorted(readings)):
        records = [w["channels"][channel] for w in finding["worlds"].values()]
        shared = ("calibration_preimage", "reading_bounds", "reading_age_bounds", "calibration_output_discrepancy")
        require(all(r["curve"] == curves[channel] and all(r[k] == records[0][k] for k in shared) for r in records),
                "PROXY_NATIVE_PUBLISHED_INTERVALS")
        pins = (wrapper, model, curves[channel], readings[channel])
        audits.extend(_channel(lines, i, names, pins, value["target_id"], channel, records[0],
                               curve_docs[pins[2]], tables, budget))
        for j, (world, pin) in enumerate(sorted(worlds.items())):
            budget.tick()
            check = (f"recovered{i}.map (fun r => {ORIGINALS}.admitInputChart "
                     f"{names[model]}Value {names[pin]}Value r {joint._string(world)} {joint._string(pin)}) = some true")
            theorem = f"inputChart{i}_{j}"
            lines.append(f"theorem {theorem} : {check} := " + kernel_decision(check, "PROXY_NATIVE_INPUT_CHART"))
            audits.append(theorem)
    lines.extend(f"#print axioms {name}" for name in audits)
    lines.append(f"end {NAMESPACE}")
    names_to_audit = [f"{NAMESPACE}.{name}" for name in (*original_audits, *audits)]
    chain_receipt(finding, names_to_audit, namespace=NAMESPACE)
    return (lines.source(), names_to_audit, finding), materials


def certify(source, request, *, binding, adopted_digest, attachments, installation, proof_path, dependencies=(), budget=None):
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout, input_integer_bits=256, arithmetic_bits=8192))
    code, audits, finding, lock = render(source, request, binding=binding, adopted_digest=adopted_digest,
                                         attachments=attachments, dependencies=dependencies, budget=budget)
    chains = chain_receipt(finding, audits, namespace=NAMESPACE)
    modules = (joint, measurement_inference, calibrated_proxy_history, proxy_calibration, closed_intervals,
               feasibility, wire_document_native, *(CHAIN_HELPERS if chains else ()))
    helpers = [Path(m.__file__) for m in dict.fromkeys(modules)]
    native = check_owned_source(installation, MODULES, METHODS, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *helpers], source_limit=budget.limits.bytes)
    return {"format": FORMAT, "source_sha256": raw_digest(source), "module_lock_sha256": lock,
            "binding": binding, "adopted_request_sha256": adopted_digest, "finding": finding,
            "calibration_inverse_sets_kernel_checked": True, "simulation_input_charts_kernel_checked": True,
            "calibration_original_bytes_kernel_checked": True, "identified_target_set_kernel_checked": False,
            "target_enclosure_kernel_checked": False, "simulation_response_kernel_checked": False,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "scientific_qualification_established": False, **chains, "native": native}


def replay(source, request, *, receipt, binding, adopted_digest, attachments, installation, proof_path,
           dependencies=(), budget=None):
    """Rebuild the inverse from the original source and compare the entire retained certificate."""
    from .certificates import decode_diagnostic_document
    from .joint_identification_replay import _claim

    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    require(all(type(blob) is bytes for blob in (source, request, receipt)), "PROXY_NATIVE_REPLAY_INPUTS")
    retained = decode_diagnostic_document(receipt)
    expected = _claim(retained)
    require(retained.get("format") == FORMAT and retained.get("source_sha256") == raw_digest(source)
            and retained.get("binding") == binding and retained.get("adopted_request_sha256") == adopted_digest
            and adopted_digest == raw_digest(request)
            and retained["native"]["proof_environment"]["manifest_sha256"] == installation.proof_environment.identity,
            "PROXY_NATIVE_REPLAY_INPUTS")
    fresh = certify(source, request, binding=binding, adopted_digest=adopted_digest, attachments=attachments,
                    installation=installation, proof_path=proof_path, dependencies=dependencies, budget=budget)
    require(_claim(fresh) == expected, "PROXY_NATIVE_REPLAY_MISMATCH")
    return fresh
