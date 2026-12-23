"""Project each preregistered calibrated alternative from its own original documents."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.evidence import affine_projection_native as projection, calibrated_proxy_history, forward_worlds
from scicert.numerics import closed_intervals, continuous_forward
from scicert.packages.evidence import original_bytes

from . import calibrated_projection_aggregate as aggregate, calibrated_projection_native as physical
from . import joint_identification_native as joint, proxy_calibration_native as inverse


NAMESPACE = "SciCertHistorySensitivity"
INVARIANT = "SciCert.UQ.CalibratedReductionInvariant"
MODULES = [*physical.MODULES, INVARIANT]
METHODS = [*physical.METHODS, *(f"{INVARIANT}.{name}" for name in
           ("realizable_iff", "reconstructed_iff", "world_union_equivalent"))]


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _membership(index):
    proof = "List.mem_cons.mpr (Or.inl rfl)"
    for _ in range(index):
        proof = f"List.mem_cons_of_mem _ ({proof})"
    return proof


def _request_object(fields):
    return joint._list(f"({joint._string(k)}, Value.string {joint._string(fields[k])})" for k in sorted(fields))


def _world_links(lines, audits, i, j, name, p):
    sub = f"{i}_{j}"
    world_name = joint._string(name)
    lines.extend([
        f"theorem worldSelectedAt{sub} : worldEntryAt{sub} ∈ {p}.fitWorlds := {_membership(j)}",
        f"theorem worldMemberAt{sub} (y : ℝ) (h : worldFitAt{sub} y) : fitAt{i} y :=",
        f"  (possibleFitAt{i} y).mp ⟨worldEntryAt{sub},worldSelectedAt{sub},h⟩",
        f"theorem worldNamedAt{sub} (y : ℝ) (h : worldFitAt{sub} y) : ∃ w ∈ {p}.fitWorlds,",
        f"    w.name = {world_name} ∧ w.possible y := ⟨worldEntryAt{sub},worldSelectedAt{sub},rfl,h⟩",
    ])
    for stem in ("worldSelected", "worldMember", "worldNamed"):
        _audit(lines, audits, f"{stem}At{sub}")


def render_case(i, model_digest, target_id, reduction, attachments, expected, budget, *,
                shared_documents=None, evaluated=None):
    """Emit a top-level, import-free Lean fragment for a numeric scenario index.

    `expected` is the independently published row for this scenario. A caller
    may reuse its fitted findings and row certificates as `evaluated`; the
    calibrated checker still reconstructs every world from the original bytes.
    Shared document stems refer to earlier declarations in the same Lean file.
    """
    require(type(i) is int and i >= 0, "SENSITIVITY_NATIVE_CASE_INDEX")
    value = {"model_digest": model_digest, "target_id": target_id}
    fields = {"format": calibrated_proxy_history.REQUEST, **value, "trajectory_reduction": reduction}
    request = canonical(fields, budget.limits)
    request_pin = raw_digest(request)
    child, child_audits, finding = physical.render_value(
        value, request, request_pin, attachments, budget, imports=False, shared_documents=shared_documents,
        evaluated=evaluated)
    finding_pin = raw_digest(canonical(finding, budget.limits))
    require(finding_pin == expected["finding_sha256"] and expected["model_digest"] == model_digest
            and expected["trajectory_reduction"] == reduction and expected["result_kind"] == finding["result_kind"]
            and expected["physical_model"] == finding["physical_model"], "SENSITIVITY_NATIVE_CASE_FINDING")
    exact = finding["result_kind"] == "exact-attainable-set"
    require(expected["attainable_upper_bound"] == finding["identified_target_intervals" if exact else "target_enclosure_intervals"],
            "SENSITIVITY_NATIVE_CASE_UPPER")
    physical_pin = finding["physical_model"]
    model = decode(original_bytes(attachments, physical_pin, error_code="SENSITIVITY_NATIVE_ORIGINAL", nonempty=True),
                   budget.limits)
    world_names = sorted(finding["worlds"])
    exact_worlds = [j for j, name in enumerate(world_names) if finding["worlds"][name]["result_kind"] == "exact-attainable-set"]
    lower = closed_intervals.union(pair for j in exact_worlds for pair in closed_intervals.components(
        finding["worlds"][world_names[j]]["identified_target_intervals"]))
    require(forward_worlds.wire_intervals(lower, budget) == expected["attainable_lower_bound"],
            "SENSITIVITY_NATIVE_ATTAINABLE_LOWER")

    scope = f"Case{i}"
    p = scope + "." + physical.NAMESPACE
    inv = scope + "." + inverse.NAMESPACE
    docs = {pin: f"{inv}.doc{j}" for j, pin in enumerate(sorted(finding["originals"]))}
    request_value = f"{inv}.requestValue"
    union = aggregate.MODULE
    rel = "↔" if exact else "→"
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"namespace {NAMESPACE}", f"namespace {scope}", child.rstrip("\n"), f"end {scope}",
                  "open SciCert.Wire", "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    audits = [f"{NAMESPACE}.{scope}.{a}" for a in child_audits]
    values = _request_object(fields)
    lines.extend([
        f"theorem requestFieldsAt{i} : {request_value} = Value.object {values} := by rfl",
        f"def fitAt{i} (y : ℝ) : Prop := {p}.fromOriginals {docs[model_digest]}Value {docs[physical_pin]}Value",
        f"  {request_value} {p}.curveValues {p}.readingValues {p}.lawValues true y",
        f"def setAt{i} : List (ℚ × ℚ) := {p}.fitPublished",
        f"theorem originalFitAt{i} (y : ℝ) : {p}.fromOriginals {docs[model_digest]}Value {docs[physical_pin]}Value",
        f"    {request_value} {p}.curveValues {p}.readingValues {p}.lawValues true y ↔ fitAt{i} y := Iff.rfl",
        f"theorem possibleFitAt{i} (y : ℝ) : {union}.possible {p}.fitWorlds y ↔ fitAt{i} y :=",
        f"  {union}.possible_iff {p}.fitWorlds y",
        f"theorem rangeAt{i} (y : ℝ) : fitAt{i} y {rel} {projection.MODULE}.covers y setAt{i} :=",
        (f"  (possibleFitAt{i} y).symm.trans ({p}.fitProjection y)" if exact else
         f"  fun hy => {p}.fitProjection y ((possibleFitAt{i} y).mpr hy)"),
    ])
    for stem in ("requestFields", "originalFit", "possibleFit", "range"):
        _audit(lines, audits, f"{stem}At{i}")
    for j, name in enumerate(world_names):
        budget.tick()
        sub = f"{i}_{j}"
        world_name = joint._string(name)
        rel = "↔" if j in exact_worlds else "→"
        lines.extend([
            f"def worldEntryAt{sub} : {union}.World := ⟨{world_name},{p}.physicalFit{j},{p}.fitSet{j}⟩",
            f"def worldFitAt{sub} : ℝ → Prop := {p}.physicalFit{j}",
            f"def worldSetAt{sub} : List (ℚ × ℚ) := {p}.fitSet{j}",
            f"theorem worldRangeAt{sub} (y : ℝ) : worldFitAt{sub} y {rel} {projection.MODULE}.covers y worldSetAt{sub} :=",
            f"  {p}.fitRange{j} y",
        ])
        _audit(lines, audits, f"worldRangeAt{sub}")
        _world_links(lines, audits, i, j, name, p)

    selected = joint._list(f"worldEntryAt{i}_{j}" for j in exact_worlds)
    literal = physical._bands(expected["attainable_lower_bound"], budget)
    belongs = aggregate._every([f"worldSelectedAt{i}_{j}" for j in exact_worlds])
    attained = aggregate._every([f"fun y => (worldRangeAt{i}_{j} y).mpr" for j in exact_worlds])
    equality = f"{union}.intervals lowerWorldsAt{i} = lowerAt{i}"
    lines.extend([
        f"def lowerWorldsAt{i} : List {union}.World := {selected}",
        f"def lowerAt{i} : List (ℚ × ℚ) := {literal}",
        f"theorem lowerUnionAt{i} : {equality} := " + kernel_decision(equality, "SENSITIVITY_NATIVE_LOWER_UNION"),
        f"theorem lowerRangeAt{i} (y : ℝ) (h : {projection.MODULE}.covers y lowerAt{i}) : fitAt{i} y := by",
        f"  have member : {union}.Every (fun w => w ∈ {p}.fitWorlds) lowerWorldsAt{i} := {belongs}",
        f"  have reached : {union}.Every {union}.Attained lowerWorldsAt{i} := {attained}",
        f"  rw [← lowerUnionAt{i}] at h",
        f"  obtain ⟨w, hw, inside⟩ := ({union}.covers_intervals lowerWorldsAt{i} y).mp h",
        f"  exact (possibleFitAt{i} y).mp ⟨w, {union}.Every.member member hw, ({union}.Every.member reached hw) y inside⟩",
    ])
    _audit(lines, audits, f"lowerUnionAt{i}")
    _audit(lines, audits, f"lowerRangeAt{i}")
    bound_exact = expected["attainable_upper_bound"] == expected["attainable_lower_bound"]
    require(expected["exact"] is bound_exact, "SENSITIVITY_NATIVE_CASE_EXACT")
    if bound_exact:
        forward = f"(rangeAt{i} y).mp" if exact else f"rangeAt{i} y"
        lines.append(f"theorem boundedExactAt{i} (y : ℝ) : fitAt{i} y ↔ {projection.MODULE}.covers y setAt{i} :="
                     f" ⟨{forward}, lowerRangeAt{i} y⟩")
        _audit(lines, audits, f"boundedExactAt{i}")
    lines.append(f"end {NAMESPACE}")
    original_theorem = "original_target_sets" if exact else "original_target_enclosures"
    metadata = {
        "exact": exact, "bounds_exact": bound_exact, "has_upper": True, "exact_worlds": exact_worlds, "index": i,
        "target_id": target_id,
        "request": request, "request_sha256": request_pin, "request_value": f"{NAMESPACE}.{request_value}",
        "finding_sha256": finding_pin, "original_theorem": f"{NAMESPACE}.{p}.{original_theorem}",
        "documents": {pin: f"{NAMESPACE}.{stem}" for pin, stem in docs.items()}, "wrapper_pin": model_digest,
        "physical_pin": physical_pin, "curves": finding["calibrations"],
        "readings": {name: spec["source"] for name, spec in model["channels"].items()},
        "laws": {name: spec["dynamics"] for name, spec in model["worlds"].items()},
        "world_indices": {name: j for j, name in enumerate(world_names)},
        "projection_namespace": f"{NAMESPACE}.{p}",
    }
    return lines.source(), audits, metadata


def reuse_case(i, previous, metadata, budget):
    """Expose a previously reconstructed selection at another protocol roster position."""
    require(type(previous) is int and type(i) is int and 0 <= previous < i and metadata["index"] == previous,
            "SENSITIVITY_NATIVE_CASE_INDEX")
    source = f"_root_.{NAMESPACE}.Case{previous}"
    inv = f"Case{i}.{inverse.NAMESPACE}"
    p = f"Case{i}.{physical.NAMESPACE}"
    original_theorem = "original_target_sets" if metadata["exact"] else "original_target_enclosures"
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"namespace {NAMESPACE}", f"namespace {inv}"])
    docs = {pin: f"doc{j}" for j, pin in enumerate(sorted(metadata["documents"]))}
    for stem in ("request", *docs.values()):
        budget.tick()
        for suffix in ("Bytes", "Value", "Valid"):
            name = stem + suffix
            lines.append(f"abbrev {name} := {source}.{inverse.NAMESPACE}.{name}")
    for name in ("roster", "worldsComplete", "channelsComplete"):
        lines.append(f"abbrev {name} := {source}.{inverse.NAMESPACE}.{name}")
    lines.extend([f"end {inv}", f"namespace {p}"])
    declarations = ["fromOriginals", "documentsMatch", "fitWorlds", "fitPublished", "lawValues", "curveValues",
                    "readingValues", "lawBytes", "curveBytes", "readingBytes", original_theorem]
    for j in metadata["world_indices"].values():
        declarations.extend(stem + str(j) for stem in ("recoverWorld", "checkedWorld", "physicalFit", "fitRange", "fitSet"))
    for name in declarations:
        lines.append(f"abbrev {name} := {source}.{physical.NAMESPACE}.{name}")
    lines.append(f"end {p}")

    audits = []
    for stem in ("fit", "set", "lower", "lowerWorlds"):
        lines.append(f"abbrev {stem}At{i} := {stem}At{previous}")
    statements = ["originalFit", "possibleFit", "requestFields", "range", "lowerUnion", "lowerRange"]
    if metadata["bounds_exact"]:
        statements.append("boundedExact")
    for stem in statements:
        name = f"{stem}At{i}"
        lines.append(f"abbrev {name} := {stem}At{previous}")
        _audit(lines, audits, name)
    for j in metadata["world_indices"].values():
        budget.tick()
        for stem in ("worldEntry", "worldFit", "worldSet", "worldSelected", "worldRange", "worldMember", "worldNamed"):
            name = f"{stem}At{i}_{j}"
            lines.append(f"abbrev {name} := {stem}At{previous}_{j}")
            if stem in ("worldRange", "worldMember", "worldNamed"):
                _audit(lines, audits, name)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, {
        **metadata, "index": i, "request_value": f"{NAMESPACE}.{inv}.requestValue",
        "original_theorem": f"{NAMESPACE}.{p}.{original_theorem}",
        "documents": {pin: f"{NAMESPACE}.{inv}.{stem}" for pin, stem in docs.items()},
        "projection_namespace": f"{NAMESPACE}.{p}",
    }


def render_unbounded_case(i, representative_index, representative_metadata, model_digest, target_id,
                          reduction, attachments, expected, budget, *, shared_documents=None, evaluated=None):
    """Recover the registered physical histories when one method cannot cover a sensor's prior.

    The sibling provides its original documents and parameterized world parser.
    The parser is applied afresh to this method's own child request.
    """
    rep = representative_metadata
    require(type(i) is int and type(representative_index) is int and i >= 0 and representative_index >= 0
            and i != representative_index and rep["index"] == representative_index and rep["has_upper"]
            and rep["wrapper_pin"] == model_digest and rep["target_id"] == target_id,
            "SENSITIVITY_NATIVE_COVERAGE_SIBLING")
    value = {"model_digest": model_digest, "target_id": target_id}
    fields = {"format": calibrated_proxy_history.REQUEST, **value, "trajectory_reduction": reduction}
    request = canonical(fields, budget.limits)
    request_pin = raw_digest(request)
    require(reduction in (continuous_forward.CENTERED_REDUCTION, continuous_forward.ORIGIN_REDUCTION)
            and request_pin != rep["request_sha256"], "SENSITIVITY_NATIVE_COVERAGE_REDUCTION")
    finding = (calibrated_proxy_history.evaluate_source(value, attachments, request, budget=budget)
               if evaluated is None else evaluated)
    finding_pin = raw_digest(canonical(finding, budget.limits))
    diagnostic = finding.get("diagnostic", {})
    messages = {f"Calibration domain does not cover the prior input enclosure for {name}" for name in rep["readings"]}
    require(finding["result_kind"] == "unresolved" and finding["status"] == "OPEN"
            and diagnostic.get("code") == "UNRESOLVED_OBLIGATION" and diagnostic.get("message") in messages
            and finding["request_sha256"] == request_pin and finding["model_digest"] == model_digest
            and finding["target_id"] == target_id and finding["trajectory_reduction"] == reduction
            and set(finding["originals"]).issubset(rep["documents"])
            and expected["finding_sha256"] == finding_pin and expected["diagnostic"] == diagnostic
            and expected["result_kind"] == "unresolved" and expected["verification_status"] == "OPEN"
            and expected["physical_model"] == rep["physical_pin"] and expected["model_digest"] == model_digest
            and expected["trajectory_reduction"] == reduction and expected["attainable_lower_bound"] == []
            and expected["attainable_upper_bound"] is None and expected["exact"] is False,
            "SENSITIVITY_NATIVE_UNRESOLVED_COVERAGE")

    lines = SourceLines(budget.limits.bytes)
    audits = []
    inv = f"Case{i}.{inverse.NAMESPACE}"
    p = f"Case{i}.{physical.NAMESPACE}"
    origin = f"_root_.{NAMESPACE}.Case{representative_index}"
    original_p = origin + "." + physical.NAMESPACE
    original_inv = origin + "." + inverse.NAMESPACE
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire", "set_option maxRecDepth 40000",
                  "set_option maxHeartbeats 10000000", f"namespace {inv}"])
    if shared_documents is not None and request_pin in shared_documents:
        code, names = inverse._document_alias("request", request, shared_documents[request_pin])
    else:
        code, names = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(code)
    audits.extend(f"{NAMESPACE}.{inv}.{name}" for name in names)
    lines.extend([f"end {inv}", f"namespace {p}"])
    for name in ("fromOriginals", "curveValues", "readingValues", "lawValues"):
        lines.append(f"abbrev {name} := {original_p}.{name}")
    # The representative's declarations already capture and parse each of these same original bytes.
    docs = {pin: f"_root_.{NAMESPACE}.Case{representative_index}.{inverse.NAMESPACE}.doc{k}"
            for k, pin in enumerate(sorted(rep["documents"]))}
    raw_inputs = f"{docs[model_digest]}Value {docs[rep['physical_pin']]}Value _root_.{NAMESPACE}.{inv}.requestValue"
    entries = []
    for name, k in sorted(rep["world_indices"].items()):
        budget.tick()
        lines.extend([f"abbrev recoverWorld{k} := {original_p}.recoverWorld{k}",
                      f"def checkedWorld{k} := recoverWorld{k} {raw_inputs} curveValues readingValues lawValues",
                      f"def physicalFit{k} (y : ℝ) : Prop := ∃ w, checkedWorld{k} = some w ∧ w.realizable true y"])
        checked = f"checkedWorld{k}.isSome = true"
        lines.append(f"theorem reconstructed{k} : {checked} := " + kernel_decision(checked, "SENSITIVITY_NATIVE_PHYSICAL_WORLD"))
        lines.append(f"#print axioms reconstructed{k}")
        audits.append(f"{NAMESPACE}.{p}.reconstructed{k}")
        entries.append(f"⟨{joint._string(name)},physicalFit{k},[]⟩")
    union = aggregate.MODULE
    # Only membership of these predicates is used. The empty list is an attained lower bound.
    lines.extend([f"def fitWorlds : List {union}.World := {joint._list(entries)}", f"end {p}"])
    raw = f"{p}.fromOriginals {raw_inputs} {p}.curveValues {p}.readingValues {p}.lawValues true y"
    original_roster = f'{original_inv}.roster {docs[rep["physical_pin"]]}Value "worlds" ({p}.fitWorlds.map {union}.World.name) = some ()'
    lines.extend([f"theorem requestFieldsAt{i} : {inv}.requestValue = Value.object {_request_object(fields)} := rfl",
                  f"def fitAt{i} (y : ℝ) : Prop := {raw}",
                  f"theorem originalFitAt{i} (y : ℝ) : {raw} ↔ fitAt{i} y := Iff.rfl",
                  f"theorem possibleFitAt{i} (y : ℝ) : {union}.possible {p}.fitWorlds y ↔ fitAt{i} y :=",
                  f"  {union}.possible_iff {p}.fitWorlds y",
                  f"theorem originalPhysicalFitAt{i} : Grammar.ByteDocument {inv}.requestBytes {inv}.requestValue ∧",
                  f"    ({original_roster}) ∧ (∀ y : ℝ, {raw} ↔ fitAt{i} y) :=",
                  f"  ⟨{inv}.requestValid,{original_inv}.worldsComplete,originalFitAt{i}⟩",
                  f"def lowerAt{i} : List (ℚ × ℚ) := []",
                  f"theorem lowerRangeAt{i} (y : ℝ) (h : {projection.MODULE}.covers y lowerAt{i}) : fitAt{i} y := False.elim h"])
    for stem in ("requestFields", "originalFit", "possibleFit", "originalPhysicalFit", "lowerRange"):
        _audit(lines, audits, f"{stem}At{i}")
    for name, k in sorted(rep["world_indices"].items()):
        lines.extend([f"def worldEntryAt{i}_{k} : {union}.World := ⟨{joint._string(name)},{p}.physicalFit{k},[]⟩",
                      f"def worldFitAt{i}_{k} : ℝ → Prop := {p}.physicalFit{k}"])
        _world_links(lines, audits, i, k, name, p)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, {
        **rep, "index": i, "has_upper": False, "exact": False, "bounds_exact": False, "exact_worlds": [],
        "request": request, "request_sha256": request_pin, "request_value": f"{NAMESPACE}.{inv}.requestValue",
        "finding_sha256": finding_pin, "original_theorem": f"{NAMESPACE}.originalPhysicalFitAt{i}",
        "projection_namespace": f"{NAMESPACE}.{p}",
    }


def render_equivalence(i, j, first, second, budget):
    """Identify the physical histories of two reductions of one original wrapper."""
    require(type(i) is int and type(j) is int and i >= 0 and j >= 0 and i != j and
            first["index"] == i and second["index"] == j, "SENSITIVITY_NATIVE_CASE_INDEX")
    original_roles = ("wrapper_pin", "physical_pin", "target_id", "curves", "readings", "laws", "world_indices")
    require(all(first[role] == second[role] for role in original_roles), "SENSITIVITY_NATIVE_PHYSICAL_ORIGINALS")
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"namespace {NAMESPACE}", "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000"])
    audits = []
    a, b = (f"Case{case}.{physical.NAMESPACE}" for case in (i, j))
    world_proofs = []
    for k in sorted(first["world_indices"].values()):
        budget.tick()
        left, right = f"{a}.checkedWorld{k}", f"{b}.checkedWorld{k}"
        same = f"sameSignatureAt{i}_{j}_{k}"
        equivalent = f"sameWorldFitAt{i}_{j}_{k}"
        statement = f"{left}.map {INVARIANT}.signature = {right}.map {INVARIANT}.signature"
        proof = ("rfl" if first["request_sha256"] == second["request_sha256"] else
                 kernel_decision(statement, "SENSITIVITY_NATIVE_PHYSICAL_SIGNATURE"))
        lines.extend([f"theorem {same} : {statement} := {proof}",
                      f"theorem {equivalent} (y : ℝ) : worldFitAt{i}_{k} y ↔ worldFitAt{j}_{k} y :=",
                      f"  {INVARIANT}.reconstructed_iff {left} {right} {same} true y"])
        _audit(lines, audits, same)
        _audit(lines, audits, equivalent)
        world_proofs.append(equivalent)
    roster = "".join(f"List.Forall₂.cons {p} (" for p in world_proofs) + "List.Forall₂.nil" + ")" * len(world_proofs)
    name = f"sameFitAt{i}_{j}"
    lines.extend([f"theorem {name} (y : ℝ) : fitAt{i} y ↔ fitAt{j} y := by",
                  f"  have worlds : List.Forall₂ (fun l r : {aggregate.MODULE}.World => ∀ v, l.possible v ↔ r.possible v)",
                  f"      {a}.fitWorlds {b}.fitWorlds := {roster}",
                  f"  exact (possibleFitAt{i} y).symm.trans (({INVARIANT}.world_union_equivalent worlds y).trans (possibleFitAt{j} y))"])
    _audit(lines, audits, name)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits
