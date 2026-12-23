"""Original coupled-history set certificates for registered calibration alternatives."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.evidence import coupled_history
from scicert.packages.evidence import original_bytes

from . import calibrated_projection_aggregate as union, calibrated_sensitivity_cases as scalar
from . import coupled_attainment_native as attained, coupled_history_native as flow
from . import coupled_prior_attainment_native as prior, joint_identification_native as joint


NAMESPACE = scalar.NAMESPACE
INVARIANT = "SciCert.UQ.CoupledCalibrationSensitivity"
COVERS = attained.COVERS
BINDING = "COUPLED_CALIBRATION_SENSITIVITY_CASE"
MODULES = list(dict.fromkeys([*flow.MODULES, *attained.MODULES, *prior.MODULES, flow.PRODUCT_ORIGINALS,
                              flow.AVERAGE, flow.PRODUCT_MEAN, scalar.INVARIANT, "SciCert.UQ.CalibratedSensitivity",
                              "SciCert.UQ.CalibratedSensitivityOriginals", INVARIANT]))
METHODS = list(dict.fromkeys([*flow.METHODS, *attained.METHODS, *prior.METHODS, flow.PRODUCT_ORIGINALS + ".certify",
                              flow.ORIGINALS + ".World.mean_coordinate_bound", flow.PRODUCT_MEAN + ".certify",
                              scalar.INVARIANT + ".world_union_equivalent", INVARIANT + ".aligned_realizable"]))
IMPORTS = (wire_document_native.MODULE, flow.MEAN_RATE, flow.SIGNALS, flow.TREND_ORIGINALS, flow.PRODUCT_MEAN,
           union.MODULE, flow.conflict.MODULE, attained.MODULE, prior.MODULE, scalar.INVARIANT, INVARIANT)
HELPERS = (*flow.HELPERS, flow, attained, prior, scalar, flow.coupled_history_attainment)


def _request(pin, target, steps, budget):
    require(type(steps) is int and 1 <= steps <= 4096, BINDING)
    fields = {"format": coupled_history.SET_BOUNDS_REQUEST, "model_digest": pin, "target_id": target, "steps": steps}
    pairs = []
    for k, v in sorted(fields.items()):
        value = f"Value.integer {steps}" if k == "steps" else f"Value.string {joint._string(v)}"
        pairs.append(f"({joint._string(k)},{value})")
    return canonical(fields, budget.limits), "Value.object " + joint._list(pairs)


def _scope(i):
    require(type(i) is int and i >= 0, BINDING)
    return f"Case{i}.{flow.NAMESPACE}"


def _metadata(i, facts, docs, request, finding_pin, steps, exact, tight, certified):
    p = f"{NAMESPACE}.{_scope(i)}"
    return {**facts, "index": i, "request": request, "request_sha256": raw_digest(request),
            "request_value": p + ".requestValue", "physical_request_value": p + ".physicsRequest",
            "documents": {pin: f"{p}.doc{j}" for j, pin in enumerate(sorted(docs))},
            "projection_namespace": p, "original_theorem": p + ".originalCoupledHistory",
            "steps": steps, "finding_sha256": finding_pin, "has_upper": True, "exact": exact,
            "bounds_exact": tight, "certified_index": certified}


def _links(lines, audits, i, p, literal):
    lines.extend([
        f"theorem requestFieldsAt{i} : {p}.requestValue = {literal} := rfl",
        f"def fitAt{i} (y : ℝ) : Prop := {p}.physicalSet {p}.physicsRequest {p}.originalValues true y",
        f"theorem originalFitAt{i} (y : ℝ) : {p}.physicalSet {p}.physicsRequest {p}.originalValues true y "
        f"↔ fitAt{i} y := Iff.rfl",
        f"theorem possibleFitAt{i} (y : ℝ) : {union.MODULE}.possible {p}.fitWorlds y ↔ fitAt{i} y :=",
        f"  {union.MODULE}.possible_iff {p}.fitWorlds y",
    ])
    for stem in ("requestFields", "originalFit", "possibleFit"):
        scalar._audit(lines, audits, f"{stem}At{i}")


def render_case(i, model_digest, target_id, steps, attachments, expected, budget, *,
                shared_documents=None, evaluated=None):
    """Render one source-bound physical fit and its per-world attained and enclosing sets."""
    p = _scope(i)
    request, literal = _request(model_digest, target_id, steps, budget)
    request_pin = raw_digest(request)
    value = {"model_digest": model_digest, "target_id": target_id}
    code, claims, finding = flow.render_value(value, request, request_pin, attachments, budget, include_imports=False,
                                              shared_documents=shared_documents, evaluated=evaluated)
    finding_pin = raw_digest(canonical(finding, budget.limits))
    bounds = finding["conditioned_target"]
    require(finding["format"] == coupled_history.SET_BOUNDS_RESULT and "reading_conflict" not in finding
            and finding["steps"] == expected["steps"] == steps and finding_pin == expected["finding_sha256"]
            and expected["physical_model"] == finding["physical_model"] and expected["model_digest"] == model_digest
            and finding["status"] == expected["verification_status"] and finding["result_kind"] == expected["result_kind"]
            and all(expected[k] == bounds[k] for k in ("attainable_lower_bound", "attainable_upper_bound"))
            and expected["exact"] is bounds["exact"], BINDING)
    exact, tight = finding["result_kind"] == "exact-attainable-set", bounds["exact"]
    model = decode(original_bytes(attachments, finding["physical_model"], error_code=BINDING, nonempty=True), budget.limits)
    worlds = {name: j for j, name in enumerate(sorted(model["worlds"]))}
    exact_worlds = [j for name, j in worlds.items() if finding["worlds"][name]["result_kind"] == "exact-attainable-set"]
    lines = SourceLines(budget.limits.bytes)
    lines.extend([f"namespace {NAMESPACE}", f"namespace Case{i}", code.rstrip("\n"), f"namespace {flow.NAMESPACE}",
                  "abbrev physicsRequest := requestValue", f"end {flow.NAMESPACE}", f"end Case{i}", "open SciCert.Wire"])
    audits = [f"{NAMESPACE}.Case{i}.{name}" for name in claims]
    _links(lines, audits, i, p, literal)
    lines.extend([f"abbrev setAt{i} := {p}.attainedUpper", f"abbrev lowerAt{i} := {p}.attainedLower",
                  f"theorem lowerRangeAt{i} (y : ℝ) : {COVERS} y lowerAt{i} → fitAt{i} y := {p}.lowerAttained y"])
    if exact:
        lines.extend([f"theorem rangeAt{i} (y : ℝ) : fitAt{i} y ↔ {COVERS} y setAt{i} := by",
                      f"  rw [show setAt{i} = {p}.fitPublished from {p}.attainedUnion.2.1.symm]",
                      f"  exact {p}.fitOriginal y"])
    else:
        lines.append(f"theorem rangeAt{i} (y : ℝ) : fitAt{i} y → {COVERS} y setAt{i} := {p}.conditionedEnclosed y")
    for stem in ("range", "lowerRange"):
        scalar._audit(lines, audits, f"{stem}At{i}")
    if tight:
        lines.extend([f"theorem boundedExactAt{i} (y : ℝ) : fitAt{i} y ↔ {COVERS} y setAt{i} := by",
                      f"  have eq := of_decide_eq_true {p}.attainedUnion.2.2",
                      f"  exact ⟨{p}.conditionedEnclosed y,fun hy => lowerRangeAt{i} y (eq.symm ▸ hy)⟩"])
        scalar._audit(lines, audits, f"boundedExactAt{i}")
    for name, j in worlds.items():
        budget.tick()
        sub = f"{i}_{j}"
        relation = "↔" if j in exact_worlds else "→"
        lines.extend([
            f"def worldEntryAt{sub} : {union.MODULE}.World := ⟨{joint._string(name)},{p}.physicalFit{j},{p}.fitSet{j}⟩",
            f"abbrev worldFitAt{sub} := {p}.physicalFit{j}", f"abbrev worldSetAt{sub} := {p}.fitSet{j}",
            f"abbrev worldLowerAt{sub} := {p}.attainedSet{j}",
            f"theorem worldRangeAt{sub} (y : ℝ) : worldFitAt{sub} y {relation} {COVERS} y worldSetAt{sub} := {p}.fitRange{j} y",
            f"theorem worldAttainedAt{sub} (y : ℝ) : {COVERS} y worldLowerAt{sub} → worldFitAt{sub} y := {p}.attainedRange{j} y",
        ])
        for stem in ("worldRange", "worldAttained"):
            scalar._audit(lines, audits, stem + "At" + sub)
        scalar._world_links(lines, audits, i, j, name, p)
    lines.append(f"end {NAMESPACE}")
    facts = {"wrapper_pin": model_digest, "physical_pin": finding["physical_model"], "target_id": target_id,
             "physical_steps": steps, "physical_request_sha256": request_pin, "exact_worlds": exact_worlds,
             "curves": finding["calibrations"], "world_indices": worlds,
             "readings": {k: v["source"] for k, v in model["channels"].items()},
             "laws": {k: v["dynamics"] for k, v in model["worlds"].items()}}
    return lines.source(), audits, _metadata(i, facts, finding["originals"], request, finding_pin, steps, exact, tight, i)


def _represented(lines, source, meta, *, own_request):
    """Reuse the proved physical representation and its original materials."""
    names = ["physicalSet", "roster", "completeRoster", "originalBytes", "originalValues", "documentsMatch",
             "selectPins", "recoverWorld", "fitWorlds", "physicsRequest"]
    if not own_request:
        names.extend(["requestBytes", "requestValue", "requestValid", "originalCoupledHistory"])
    for j in range(len(meta["documents"])):
        names.extend(f"doc{j}{suffix}" for suffix in ("Bytes", "Value", "Valid"))
    for j in meta["world_indices"].values():
        names.extend(f"{stem}{j}" for stem in ("checkedWorld", "physicalFit", "fitSet"))
    lines.extend(f"abbrev {name} := {source}.{name}" for name in names)


def reuse_case(i, previous, metadata, budget):
    """Reuse a complete wrapper/steps selection at a second named registration."""
    require(previous < i and metadata["index"] == previous and metadata["has_upper"], BINDING)
    p, before = _scope(i), f"_root_.{metadata['projection_namespace']}"
    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"namespace {NAMESPACE}", f"namespace {p}"])
    _represented(lines, before, metadata, own_request=False)
    lines.append(f"end {p}")
    aliases = ["fit", "set", "lower", "requestFields", "originalFit", "possibleFit", "range", "lowerRange"]
    if metadata["bounds_exact"]:
        aliases.append("boundedExact")
    for stem in aliases:
        lines.append(f"abbrev {stem}At{i} := {stem}At{previous}")
        if stem not in ("fit", "set", "lower"):
            scalar._audit(lines, audits, f"{stem}At{i}")
    for j in metadata["world_indices"].values():
        budget.tick()
        for stem in ("worldEntry", "worldFit", "worldSet", "worldLower", "worldRange", "worldAttained",
                     "worldSelected", "worldMember", "worldNamed"):
            lines.append(f"abbrev {stem}At{i}_{j} := {stem}At{previous}_{j}")
            if stem in ("worldRange", "worldAttained", "worldMember", "worldNamed"):
                scalar._audit(lines, audits, f"{stem}At{i}_{j}")
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, _metadata(i, metadata, metadata["documents"], metadata["request"], metadata["finding_sha256"],
                                            metadata["steps"], metadata["exact"], metadata["bounds_exact"], metadata["certified_index"])


def render_unbounded_case(i, representative_index, representative_metadata, model_digest, target_id, steps,
                          attachments, expected, budget, *, shared_documents=None, evaluated=None):
    """Bind an unresolved mesh to its registered request and a successful representation of the same original law."""
    rep, p = representative_metadata, _scope(i)
    require(i != representative_index and rep["index"] == representative_index and rep["has_upper"]
            and rep["wrapper_pin"] == model_digest and rep["target_id"] == target_id and rep["steps"] != steps, BINDING)
    request, literal = _request(model_digest, target_id, steps, budget)
    pin = raw_digest(request)
    finding = coupled_history.evaluate_source({"model_digest": model_digest, "target_id": target_id}, attachments, request,
                                              budget=budget) if evaluated is None else evaluated
    finding_pin = raw_digest(canonical(finding, budget.limits))
    require(finding["format"] == coupled_history.SET_BOUNDS_RESULT and finding["result_kind"] == expected["result_kind"] == "unresolved"
            and finding["status"] == expected["verification_status"] == "OPEN"
            and finding["diagnostic"]["code"] == "UNRESOLVED_OBLIGATION" and finding["diagnostic"] == expected["diagnostic"]
            and finding["request_sha256"] == pin and finding["target_id"] == target_id
            and finding["model_digest"] == expected["model_digest"] == model_digest and finding["steps"] == expected["steps"] == steps
            and finding_pin == expected["finding_sha256"] and set(finding["originals"]).issubset(rep["documents"])
            and expected["physical_model"] == rep["physical_pin"] and expected["attainable_lower_bound"] == []
            and expected["attainable_upper_bound"] is None and expected["exact"] is False, BINDING)
    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire", f"namespace {p}"])
    if shared_documents is not None and pin in shared_documents:
        declarations, claims = flow.physical.inverse._document_alias("request", request, shared_documents[pin])
    else:
        declarations, claims = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(declarations)
    audits.extend(f"{NAMESPACE}.{p}.{claim}" for claim in claims)
    _represented(lines, f"_root_.{rep['projection_namespace']}", rep, own_request=True)
    lines.append(f"end {p}")
    _links(lines, audits, i, p, literal)
    lines.extend([
        f"def lowerAt{i} : List (ℚ × ℚ) := []",
        f"theorem lowerRangeAt{i} (y : ℝ) (h : {COVERS} y lowerAt{i}) : fitAt{i} y := False.elim h",
        f"theorem originalPhysicalFitAt{i} : Grammar.ByteDocument {p}.requestBytes {p}.requestValue ∧",
        f"    {p}.roster {p}.originalValues = some () ∧ ∀ y, {p}.physicalSet {p}.physicsRequest {p}.originalValues true y ↔ fitAt{i} y :=",
        f"  ⟨{p}.requestValid,{p}.completeRoster,originalFitAt{i}⟩",
    ])
    for stem in ("lowerRange", "originalPhysicalFit"):
        scalar._audit(lines, audits, f"{stem}At{i}")
    for name, j in rep["world_indices"].items():
        sub = f"{i}_{j}"
        lines.extend([f"abbrev worldEntryAt{sub} := worldEntryAt{representative_index}_{j}",
                      f"abbrev worldFitAt{sub} := {p}.physicalFit{j}"])
        scalar._world_links(lines, audits, i, j, name, p)
    lines.append(f"end {NAMESPACE}")
    meta = _metadata(i, rep, rep["documents"], request, finding_pin, steps, False, False, rep["certified_index"])
    meta.update(has_upper=False, exact_worlds=[], original_theorem=f"{NAMESPACE}.originalPhysicalFitAt{i}")
    return lines.source(), audits, meta


def render_equivalence(i, j, first, second, budget):
    """Relate original realizability across numerical meshes in the same calibrated wrapper."""
    roles = ("wrapper_pin", "physical_pin", "target_id", "curves", "readings", "laws", "world_indices")
    require(i != j and first["index"] == i and second["index"] == j and all(first[k] == second[k] for k in roles), BINDING)
    a, b = _scope(i), _scope(j)
    lines, audits = SourceLines(budget.limits.bytes), []
    lines.extend([f"namespace {NAMESPACE}", "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    proofs = []
    for k in sorted(first["world_indices"].values()):
        budget.tick()
        name = f"sameWorldFitAt{i}_{j}_{k}"
        claim = f"theorem {name} (y : ℝ) : worldFitAt{i}_{k} y ↔ worldFitAt{j}_{k} y :="
        if first["certified_index"] == second["certified_index"]:
            lines.append(claim + " Iff.rfl")
        else:
            alignment = f"alignedAt{i}_{j}_{k}"
            term = f"{INVARIANT}.aligned {a}.checkedWorld{k} {b}.checkedWorld{k} = true"
            lines.append(f"theorem {alignment} : {term} := " + kernel_decision(term, BINDING))
            scalar._audit(lines, audits, alignment)
            lines.append(claim + f" {INVARIANT}.aligned_realizable {alignment} true y")
        scalar._audit(lines, audits, name)
        proofs.append(name)
    roster = "".join(f"List.Forall₂.cons {v} (" for v in proofs) + "List.Forall₂.nil" + ")" * len(proofs)
    name = f"sameFitAt{i}_{j}"
    lines.extend([f"theorem {name} (y : ℝ) : fitAt{i} y ↔ fitAt{j} y := by",
                  f"  have worlds : List.Forall₂ (fun l r : {union.MODULE}.World => ∀ t, l.possible t ↔ r.possible t)",
                  f"      {a}.fitWorlds {b}.fitWorlds := {roster}",
                  f"  exact (possibleFitAt{i} y).symm.trans (({scalar.INVARIANT}.world_union_equivalent worlds y).trans (possibleFitAt{j} y))"])
    scalar._audit(lines, audits, name)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits
