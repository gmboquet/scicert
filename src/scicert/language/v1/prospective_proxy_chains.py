"""Bind fitted, prospective and released calibration chains to their original channels."""
from scicert.core.codec import decode
from scicert.core.errors import require
from scicert.evidence import affine_projection_native as projection, prospective_proxy
from scicert.numerics import proxy_calibration
from . import joint_identification_native as joint
from . import prospective_proxy_world as world, proxy_calibration_native as inverse


def _instrument(lines, audits, claims, stem, pin, doc, source_args, concrete_args, budget, tables, *, transfer=False):
    source = stem + "Source"
    names = inverse.emit_chain(lines, stem, pin, doc, f"{source} {concrete_args}", budget,
                               transfer=transfer, tables=tables)
    for name in names:
        world._audit(lines, audits, name)
    claims.append((stem + "Original", f"{stem}Claim ({source} {source_args})"))


def _reading_range(lines, audits, claims, i, n, study, stem, exact, released):
    possible = stem + "Possible"
    stages = stem + "Stages"
    registered = stem + "Registered"
    meaning = stem + "Meaning"
    graph = world.GRAPH
    case = f"{world.ORIGINALS}.Case {n}"
    lines.extend([
        f"private theorem {registered} (c : {case}) (hc : recovered{i} = some c) : c.curve.chainStages = some {stages} := by",
        f"  have found : {stem}Source requestValue originalValues = some c.curve := by",
        f"    change (recovered{i}.map (fun a => a.curve)) = some c.curve",
        "    rw [hc]",
        f"  simpa [found] using {stem}StagesChecked",
        f"def {possible} (req : Value) (docs : Materials) (y : ℝ) : Prop :=",
        f"  ∃ c, {study} = some c ∧ {graph}.chainReadingPossible c {stages} y",
        f"theorem {meaning} (y : ℝ) : {possible} requestValue originalValues y ↔ issuedPhysical{i} y := by",
        "  constructor",
        "  · rintro ⟨c,hc,h⟩",
        f"    exact ⟨c,hc,({graph}.chain_reading_iff c {stages} ({registered} c hc) y).mp h⟩",
        "  · rintro ⟨c,hc,h⟩",
        f"    exact ⟨c,hc,({graph}.chain_reading_iff c {stages} ({registered} c hc) y).mpr h⟩",
    ])
    world._audit(lines, audits, meaning)
    conclusion = f"{'↔' if exact else '→'} {projection.MODULE}.covers y issuedSet{i}"
    range_name = stem + "Range"
    proof = f"({meaning} y).trans (issuedRange{i} y)" if exact else f"fun h => issuedRange{i} y (({meaning} y).mp h)"
    lines.append(f"theorem {range_name} (y : ℝ) : {possible} requestValue originalValues y {conclusion} := {proof}")
    world._audit(lines, audits, range_name)
    claims.append((range_name, f"(∀ y : ℝ, {possible} req docs y {conclusion})"))
    if released:
        center = f"(releasedCenter{i} : ℝ)"
        theorem = stem + "ReleasedCenter"
        lines.append(f"theorem {theorem} : {possible} requestValue originalValues {center} ↔ "
                     f"∃ y, updatePhysical{i} y := ({meaning} _).trans releasedCenterIffTarget{i}")
        world._audit(lines, audits, theorem)
        claims.append((theorem, f"({possible} req docs {center} ↔ ∃ y c w, {study} = some c ∧ "
                               "c.withReading observation = some w ∧ w.realizable true y)"))


def render(lines, audits, documents, finding, wrapper, laws, dimension, budget):
    fitted = wrapper["calibrations"]
    baseline = finding["baseline_finding"]
    require(fitted == baseline["calibrations"], "PROSPECTIVE_NATIVE_CHAIN_ROSTER")
    future = finding["calibration_digest"]
    curves = {pin: decode(documents[pin], budget.limits) for pin in set(fitted.values()) | {future}}
    is_chain = {pin for pin, doc in curves.items() if doc["format"] == proxy_calibration.CHAIN_FORMAT}
    require(baseline.get("calibration_chains", {}).keys() == is_chain.intersection(fitted.values())
            and finding.get("calibration_chains", {}).keys() == is_chain, "PROSPECTIVE_NATIVE_CHAIN_ROSTER")
    if not is_chain:
        return []
    claims, tables = [], {}
    released = "followup" in finding
    for i, (name, law) in enumerate(laws.items()):
        study = f"study req docs {joint._string(law)} {joint._string(name)}"
        for j, (channel, pin) in enumerate(sorted(fitted.items())):
            if pin not in is_chain:
                continue
            stem = f"fittedChain{i}_{j}"
            lines.extend([
                f"def {stem}Source (req : Value) (docs : Materials) : Option {inverse.ORIGINALS}.Result := do",
                f"  let c ← {study}",
                f"  let s ← c.base.channels.find? (fun ch => ch.name == {joint._string(channel)})",
                "  return s.calibration",
            ])
            _instrument(lines, audits, claims, stem, pin, curves[pin], "req docs", "requestValue originalValues",
                        budget, tables)
        if future not in is_chain:
            continue
        stem = f"futureChain{i}"
        lines.append(f"def {stem}Source (req : Value) (docs : Materials) := ({study}).map (fun c => c.curve)")
        _instrument(lines, audits, claims, stem, future, curves[future], "req docs", "requestValue originalValues",
                    budget, tables, transfer=True)
        exact = finding["prediction"]["worlds"][name]["result_kind"] == prospective_proxy.EXACT
        _reading_range(lines, audits, claims, i, dimension, study, stem, exact, released)
        if released:
            stem = f"releasedChain{i}"
            lines.extend([
                f"def {stem}Source (req : Value) (docs : Materials) (observation : Value) : Option {inverse.ORIGINALS}.Result := do",
                f"  let c ← {study}",
                "  let s ← c.acquiredChannel observation",
                "  return s.calibration",
            ])
            _instrument(lines, audits, claims, stem, future, curves[future], "req docs observation",
                        "requestValue originalValues releasedValue", budget, tables)
    return claims


def receipt(finding, audits):
    scope = world.NAMESPACE
    result = inverse.chain_receipt(finding, audits, namespace=scope)
    baseline = finding["baseline_finding"]
    fitted_audits = [a for a in audits if a.startswith(scope + ".fittedChain")]
    inverse.chain_receipt(baseline, fitted_audits, namespace=scope)
    if not result:
        return result
    pins = result["original_calibration_chains"]
    names = set(audits)
    markers = {}
    for audit in audits:
        qualified_stem, separator, _ = audit.partition("ChainIdentity")
        if separator:
            markers.setdefault(qualified_stem, []).append(audit)

    def instrument(stem, pin):
        qualified = f"{scope}.{stem}"
        role = [name for name in (qualified + "Original", qualified + "StagesChecked") if name in names]
        inverse.chain_receipt({"calibration_chains": {pin: pins[pin]}},
                              role + markers.get(qualified, []), namespace=scope)

    future = finding["calibration_digest"]
    for i, _ in enumerate(sorted(finding["prediction"]["worlds"])):
        for j, (_, pin) in enumerate(sorted(baseline["calibrations"].items())):
            if pin in pins:
                instrument(f"fittedChain{i}_{j}", pin)
        if future in pins:
            instrument(f"futureChain{i}", future)
            required = [f"futureChain{i}Range", f"registeredMetadata{i}"]
            if "followup" in finding:
                instrument(f"releasedChain{i}", future)
                required.extend((f"futureChain{i}ReleasedCenter", f"releaseAttributionCertificate{i}"))
            require(all(f"{scope}.{name}" in names for name in required), "PROSPECTIVE_NATIVE_CHAIN_AUDITS")
    if future in pins:
        result["future_calibration_chain_projection_kernel_checked"] = True
        if "followup" in finding:
            result["released_calibration_chain_preimage_kernel_checked"] = True
    return result
