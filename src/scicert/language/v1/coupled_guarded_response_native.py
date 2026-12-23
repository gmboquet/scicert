"""Original-byte guarded response from a single retained first-passage fit."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import coupled_guarded_response as evidence
from scicert.numerics.closed_intervals import endpoint
from . import coupled_threshold_native as passage
from . import joint_identification_native as joint

FORMAT = "scicert-native-coupled-guarded-response/1"
NAMESPACE = "SciCertCoupledGuardedResponse"
ORIGINAL_THEOREM = "originalGuardedResponse"
BINDING = "COUPLED_GUARDED_RESPONSE_NATIVE_BINDING"
MODULE = "SciCert.UQ.CoupledGuardedResponse"
ORIGINALS = "SciCert.UQ.CoupledGuardedOriginals"
T, CHILD = passage.NAMESPACE, passage.CHILD
HIT, AT = passage.worlds.MATH, passage.worlds.AT
AFFINE = passage.mean.AFFINE
polygon = passage.polygon
dynamics_receipt = passage.dynamics_receipt


def _audit(lines, audits, name):
    lines.append(f"#print axioms {name}")
    audits.append(f"{NAMESPACE}.{name}")


def _checked(lines, audits, name, statement):
    lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, BINDING))
    _audit(lines, audits, name)


def _age_names(finding):
    if "prior_constrained_reading_ages" not in finding:
        return []
    names = finding["prior_constrained_reading_ages"]
    require(type(names) is list and names and all(type(s) is str for s in names)
            and names == sorted(set(names)), BINDING)
    return names


def _age_marker(finding):
    roster, ages = finding.get("registered_worlds"), finding.get("reading_age_bounds")
    names = finding["prior_constrained_reading_ages"]
    require(type(roster) is dict and roster and all(type(pin) is str for pin in roster.values())
            and type(ages) is dict and ages.keys() == set(roster.values())
            and all(type(rows) is dict and set(names) <= rows.keys() for rows in ages.values()), BINDING)
    dates = {pin: raw_digest(canonical(rows)) for pin, rows in ages.items()}
    scope = [names, roster, dates]
    return "priorAgeInputs_" + raw_digest(canonical(scope))[7:]


def prior_age_claims(finding, audits):
    """Authenticate the selected clock names, their reported bands and every original world."""
    names = _age_names(finding)
    audited = set(audits)
    markers = {a for a in audited if a.startswith(f"{NAMESPACE}.priorAgeInputs_")}
    projections = {a for a in audited if a.startswith(f"{NAMESPACE}.priorAgeProjection")}
    if not names:
        require(not markers and not projections and f"{NAMESPACE}.registeredAgeLabels" not in audited, BINDING)
        return {}
    require(markers == {f"{NAMESPACE}.{_age_marker(finding)}"}
            and all(f"{NAMESPACE}.{suffix}" in audited for suffix in (ORIGINAL_THEOREM, "allReadingDates",
                                                                       "registeredAgeLabels"))
            and projections == {f"{NAMESPACE}.priorAgeProjection{i}" for i in range(len(finding["registered_worlds"]))},
            BINDING)
    return {"original_prior_constrained_reading_ages_kernel_checked": True,
            "original_prior_constrained_reading_ages": names}


def checked_prior_age_receipt(receipt, finding, audits):
    require(type(receipt) is dict, BINDING)
    claims = prior_age_claims(finding, audits)
    flag = "original_prior_constrained_reading_ages_kernel_checked"
    labels = "original_prior_constrained_reading_ages"
    if claims:
        require(receipt.get(flag) is True and receipt.get(labels) == claims[labels], BINDING)
    else:
        require(flag not in receipt and labels not in receipt, BINDING)
    return claims


def _traces(finding, material):
    child, fit = material["passage_finding"], material["child"]
    shared = ("model_digest", "target_id", "physical_model", "target_coordinate", "target_state", "unit",
              "time_unit", "time_datum", "steps", "window", "guard", "registered_worlds", "calibrations", "originals",
              "fit_request_sha256", "fit_finding_sha256", "reading_error_bounds", "fit_status", "passage_status")
    require(all(finding[k] == child[k] for k in shared)
            and finding.get("calibration_chains") == child.get("calibration_chains")
            and finding["worlds"].keys() == child["worlds"].keys() == finding["registered_worlds"].keys(), BINDING)
    laws = {}
    for name, row in sorted(finding["worlds"].items()):
        pin = row["dynamics"]
        require(pin == finding["registered_worlds"][name] and all(row[k] == child["worlds"][name][k]
                for k in ("dynamics", "fit_status", "passage_status")), BINDING)
        if pin not in laws:
            laws[pin] = len(laws)
    require(laws.keys() == finding["branches_by_law"].keys() == finding["reading_age_bounds"].keys()
            == fit["ode_traces"].keys(), BINDING)
    constrained = _age_names(finding)
    projections = material.get("prior_age_projections", {})
    require(type(projections) is dict and projections.keys() == set(constrained), BINDING)
    cutoff = endpoint(finding["window"]["lower"]) if constrained else None
    for pin in laws:
        traces = fit["ode_traces"][pin]["channels"]
        ages = finding["reading_age_bounds"][pin]
        require(ages.keys() == traces.keys(), BINDING)
        if cutoff is not None:
            require(constrained == sorted(name for name, row in traces.items() if endpoint(row["age_bounds"][1]) > cutoff),
                    BINDING)
        for name, row in traces.items():
            if name in projections:
                cert = projections[name]
                require(cert.keys() == {"lower", "upper"} and len(ages[name]) == 2
                        and tuple(map(endpoint, ages[name])) == (cert["lower"][0], cert["upper"][0]), BINDING)
            else:
                require(ages[name] == row["age_bounds"], BINDING)
    return laws


def _request(lines, audits, request, finding, budget):
    syntax, names = wire_document_native.render_document("request", request, source_limit=lines.remaining)
    lines.extend(syntax)
    audits.extend(f"{NAMESPACE}.{name}" for name in names)
    reset = finding["response"]
    require(reset["unit"] == finding["unit"] and reset["time_unit"] == "s", BINDING)
    params = ",".join(polygon._q(reset[k], budget) for k in ("reset_scale", "reset_offset", "rate_per_second"))
    lines.extend([f"def responseLaw : {MODULE}.Law := ⟨{params}⟩",
                  f"theorem passageRequest : {ORIGINALS}.passageRequest requestValue = some {T}.requestValue := by rfl"])
    _audit(lines, audits, "passageRequest")
    _checked(lines, audits, "registeredResponse", f"{ORIGINALS}.response requestValue {T}.chart.1 = some responseLaw")


def _branches(lines, audits, finding, laws, budget):
    for pin, j in laws.items():
        budget.tick()
        row = finding["branches_by_law"][pin]
        require(row.keys() == {"immediate", "delayed", "no_hit"}, BINDING)
        bands = ",".join(polygon._optional(row[k], lambda b: polygon._band(b, budget))
                         for k in ("immediate", "delayed", "no_hit"))
        ages = polygon._quoted_map(finding["reading_age_bounds"][pin], lambda b: polygon._band(b, budget))
        lines.extend([f"def branches{j} : {MODULE}.Branches := ⟨{bands}⟩",
                      f"def readingAges{j} : List (String × (ℚ × ℚ)) := {ages}"])
        _checked(lines, audits, f"branchValues{j}", f"{MODULE}.compute {T}.window {T}.above {T}.guardRecord.threshold "
                 f"{T}.scale responseLaw {T}.rows{j} = branches{j}")
    lines.append(f"def allBranches : List {MODULE}.Branches := " + joint._list(f"branches{j}" for j in laws.values()))


def _age_trees(lines, audits, names, projections, budget):
    projection = passage.worlds.projection
    trees, rows = {}, []
    for name in names:
        budget.tick()
        certificate = projections[name]
        key = certificate["lower"], certificate["upper"]
        if key not in trees:
            trees[key] = tree = f"priorAgeTree{len(trees)}"
            lines.append(f"def {tree} : {projection.TREE}.Tree := {projection._leaf(certificate,budget)}")
        rows.append(f"({joint._string(name)},{trees[key]})")
    lines.extend(["def priorConstrainedChannels : List String := " + joint._list(map(joint._string, names)),
                  f"def priorAgeTrees : List (String × {projection.TREE}.Tree) := {joint._list(rows)}"])
    keys = "priorAgeTrees.map Prod.fst = priorConstrainedChannels"
    _checked(lines, audits, "registeredAgeLabels", keys)
    return keys, "registeredAgeLabels"


def _published(lines, audits, suffix, bs, record, fit, budget):
    regions = record["terminal_regions"]
    require((record["terminal_bounds"] is not None) == (regions is not None) == (record["fit_status"] == "inhabited")
            and (regions is None or len(regions) > 0), BINDING)
    bands = polygon._optional(regions, lambda intervals: joint._list(polygon._band(v, budget) for v in intervals))
    hull = polygon._optional(record["terminal_bounds"], lambda b: polygon._band(b, budget))
    lines.extend([f"def terminalRegions{suffix} : Option (List (ℚ × ℚ)) := {bands}",
                  f"def terminalHull{suffix} : Option (ℚ × ℚ) := {hull}"])
    _checked(lines, audits, f"published{suffix}",
             f"{ORIGINALS}.publishedRegions {fit} {bs} = terminalRegions{suffix} ∧ "
             f"{ORIGINALS}.publishedHull {fit} {bs} = terminalHull{suffix}")


def _world(lines, audits, i, j, row, dimension, state, budget, *, constrained):
    world = f"{passage.flow.ORIGINALS}.World {dimension}"
    hw = f"(w : {world}) (hw : {CHILD}.checkedWorld{i} = some w)"
    fit = f"{T}.report{i}.fit"
    _published(lines, audits, i, f"[branches{j}]", row, fit, budget)
    if constrained:
        args = f"w {T}.window readingAges{j} priorAgeTrees"
        age_claim = f"{ORIGINALS}.AgeBounds {args}"
        _checked(lines, audits, f"datedAges{i}", f"{CHILD}.checkedWorld{i}.map (fun w => {ORIGINALS}.checkedAges {args}) = some true")
        lines.extend([f"theorem pretrigger{i} {hw} : {ORIGINALS}.Pretrigger w {T}.window ∧ {age_claim} := by",
                      f"  apply {ORIGINALS}.checked_pretrigger", f"  simpa [hw] using datedAges{i}",
                      f"theorem priorAgeProjection{i} {hw} : {age_claim} := (pretrigger{i} w hw).2"])
        _audit(lines, audits, f"priorAgeProjection{i}")
    else:
        age_claim = f"{ORIGINALS}.readingAges w = readingAges{j}"
        _checked(lines, audits, f"datedAges{i}", f"{CHILD}.checkedWorld{i}.map (fun w => decide "
                 f"({ORIGINALS}.before w {T}.window = true ∧ {age_claim})) = some true")
        lines.extend([f"theorem pretrigger{i} {hw} : {ORIGINALS}.Pretrigger w {T}.window ∧ {age_claim} := by",
                      f"  have dated : {ORIGINALS}.before w {T}.window = true ∧ {age_claim} := by",
                      f"    simpa [hw] using datedAges{i}", f"  exact ⟨{ORIGINALS}.pretrigger w _ dated.1,dated.2⟩"])
    lines.append(f"theorem branchSound{i} {hw} : sound w branches{j} := by")
    if row["fit_status"] == "excluded":
        lines.extend(["  constructor", "  all_goals intro z Y path",
                      f"  all_goals exact False.elim ({T}.emptyFit{i} w hw ⟨z,Y,path⟩)"])
    else:
        lines.extend([f"  have data : ({passage.worlds.WINDOW}.admitted w {T}.window = true ∧ "
                      f"(w.states.get w.targetProbe.state).name = {joint._string(state)}) ∧ "
                      f"({HIT}.rowsOK w {T}.window {T}.above {T}.threshold {T}.rows{j} = true ∧ "
                      f"{passage.ORIGINALS}.checkedEndpoints w {T}.rows{j} {T}.points{j} = true) := by",
                      f"    simpa [hw] using {T}.meshChecked{i}",
                      f"  have nominal := {passage.ORIGINALS}.endpoints_sound w {T}.rows{j} {T}.points{j} data.2.2",
                      f"  rw [← branchValues{j}]", f"  apply {MODULE}.world_sound w _ _ _ _ _ _ _ {T}.positiveScale data.1.1",
                      f"  · rw [← {T}.guardScale]; exact data.2.1", "  · exact nominal"])
    _audit(lines, audits, f"branchSound{i}")
    opath = f"{HIT}.OriginalPaths w true z Y"
    outcome = "terminal w Y y"
    args = f"∀ z Y, {opath} → ∀ y, {outcome} →"
    local = f"{args} {ORIGINALS}.Enclosed [branches{j}] terminalRegions{i} terminalHull{i} y"
    global_prop = f"{args} {ORIGINALS}.Enclosed allBranches terminalRegionsAll terminalHullAll y"
    for label, bs, member, pub, prop, fitted in (
            ("worldTerminal", f"[branches{j}]", "List.Mem.head _", f"published{i}", local, fit),
            ("rosterTerminal", "allBranches", passage.mean.worlds.brackets._member(j), "publishedAll", global_prop,
             f"{T}.aggregateReport.fit")):
        lines.extend([f"theorem {label}{i} {hw} : {prop} := by", "  intro z Y path y actual",
                      f"  have original := ({T}.originalPaths{i} w hw z Y).mpr path",
                      f"  have h := (branchSound{i} w hw).enclosed z Y original y actual",
                      f"  exact {ORIGINALS}.published_encloses {fitted} {bs} _ _ {pub} y",
                      f"    ({ORIGINALS}.branch_union {bs} branches{j} ({member}) y h)"])
    _audit(lines, audits, f"worldTerminal{i}")
    original = f"{T}.source{i} req docs = some w"
    claims = [(f"(∃ w, {original} ∧ {age_claim} ∧ "
               f"{ORIGINALS}.Pretrigger w {T}.window ∧ sound w branches{j} ∧ ({local}))", f"originalWorld{i}")]
    lines.extend([f"theorem originalWorld{i} : " + claims[0][0].replace("req docs", AT) + " := by",
                  f"  obtain ⟨w,hw,_⟩ := {T}.originalWorld{i}",
                  f"  exact ⟨w,hw,(pretrigger{i} w hw).2,(pretrigger{i} w hw).1,branchSound{i} w hw,worldTerminal{i} w hw⟩"])
    _audit(lines, audits, f"originalWorld{i}")
    if row["fit_status"] == "inhabited":
        p = f"(∃ w, {original} ∧ ∃ z Y y, {opath} ∧ {outcome})"
        lines.extend([f"theorem inhabited{i} : {p.replace('req docs', AT)} := by",
                      f"  obtain ⟨w,hw,_⟩ := {T}.originalWorld{i}", f"  obtain ⟨z,Y,path⟩ := {T}.occupied{i} w hw",
                      f"  obtain ⟨y,act⟩ := (branchSound{i} w hw).existsTerminal z Y path",
                      f"  exact ⟨w,hw,z,Y,y,({T}.originalPaths{i} w hw z Y).mp path,act⟩"])
        _audit(lines, audits, f"inhabited{i}")
        claims.append((p, f"inhabited{i}"))
    return claims


def _aggregate(lines, audits, finding, dimension, claims):
    names = sorted(finding["worlds"])
    world = f"{passage.flow.ORIGINALS}.World {dimension}"
    indices = range(len(names))
    path = f"{HIT}.OriginalPaths w true z Y"
    for name, predicate, methods in (
            ("allReadingDates", f"{ORIGINALS}.Pretrigger w {T}.window", [f"fun w hw => (pretrigger{i} w hw).1" for i in indices]),
            ("everyTerminalBranch", f"∀ z Y, {path} → ∀ y, terminal w Y y → "
             f"{ORIGINALS}.Enclosed allBranches terminalRegionsAll terminalHullAll y", [f"rosterTerminal{i}" for i in indices])):
        p = f"(∀ w : {world}, some w ∈ {T}.sources req docs → {predicate})"
        lines.extend([f"theorem {name} : {p.replace('req docs', AT)} := by",
                      f"  have roster : {passage.ORIGINALS}.Every (fun src => ∀ w : {world}, src = some w → {predicate})",
                      f"      ({T}.sources {AT}) := {passage.flow.union._every(methods)}",
                      f"  intro w member; exact {passage.ORIGINALS}.every_mem roster (some w) member w rfl"])
        _audit(lines, audits, name)
        claims.append((p, name))
    if finding["fit_status"] == "inhabited":
        i = next(i for i, n in enumerate(names) if finding["worlds"][n]["fit_status"] == "inhabited")
        p = f"(∃ w : {world}, some w ∈ {T}.sources req docs ∧ ∃ z Y y, {path} ∧ terminal w Y y)"
        lines.extend([f"theorem inhabitedTerminal : {p.replace('req docs', AT)} := by",
                      f"  obtain ⟨w,hw,z,Y,y,h⟩ := inhabited{i}", "  refine ⟨w,?_,z,Y,y,h⟩",
                      "  change some w ∈ " + joint._list(f"{CHILD}.checkedWorld{j}" for j in indices),
                      f"  rw [← hw]; exact {passage.mean.worlds.brackets._member(i)}"])
        _audit(lines, audits, "inhabitedTerminal")
        claims.append((p, "inhabitedTerminal"))
    statements = " ∧ ".join(f"({p})" for p, _ in claims)
    proofs = ",".join(proof for _, proof in claims)
    lines.extend([f"def originalBranches {passage.mean.worlds.PARAMS} : Prop := {statements}",
                  f"theorem checkedOriginalBranches : originalBranches {AT} := ⟨{proofs}⟩"])
    _audit(lines, audits, "checkedOriginalBranches")


def _marker(finding, budget):
    return _finding_marker(finding, raw_digest(canonical(finding, budget.limits)))


def _finding_marker(finding, finding_sha256):
    digests = (finding["passage_request_sha256"], finding["passage_finding_sha256"], finding_sha256)
    return "guardedPassage_" + "_".join(pin.split(":", 1)[1] for pin in digests)


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_guarded_response"
            and type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    material = {}
    finding = evidence.evaluate_source(selected.value, attachments, request, budget=budget, materials=material)
    return render_evaluated(selected, request, adopted_digest, attachments, budget, finding, material, decision=decision)


def render_evaluated(selected, request, adopted_digest, attachments, budget, finding, material, *, decision=None):
    """Reuse a guarded fit retained by the caller, including its original endpoint certificates."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
    if "diagnostic" in finding:
        d = finding["diagnostic"]
        raise VerificationError(d["code"], d["message"], d["path"])
    prior = material["passage_finding"]
    raw = material["passage_request"]
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest
            and finding["passage_request_sha256"] == raw_digest(raw) == prior["request_sha256"]
            and finding["passage_finding_sha256"] == raw_digest(canonical(prior, budget.limits)), BINDING)
    laws = _traces(finding, material)
    constrained = _age_names(finding)
    source, audits, _, lock = passage.render_evaluated(selected, raw, prior["request_sha256"], attachments,
                                                       budget, prior, material)
    lines = SourceLines(budget.limits.bytes)
    if decision is not None:
        from . import coupled_guarded_decision_native as grading
        lines.append(f"import {grading.MODULE}")
    lines.extend([f"import {ORIGINALS}", source.rstrip("\n"), f"namespace {NAMESPACE}", "open SciCert.Wire",
                  "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000"])
    _request(lines, audits, request, finding, budget)
    _branches(lines, audits, finding, laws, budget)
    dimension = len(material["child"]["nuisance_axes"])
    world = f"{passage.flow.ORIGINALS}.World {dimension}"
    params = f"{T}.window {T}.above {T}.guardRecord.threshold {T}.scale {T}.offset responseLaw"
    lines.extend([f"noncomputable abbrev terminal (w : {world}) := {MODULE}.Terminal w {params}",
                  f"abbrev sound (w : {world}) := {MODULE}.Sound w {params}"])
    _published(lines, audits, "All", "allBranches", finding, f"{T}.aggregateReport.fit", budget)
    kind = f"{ORIGINALS}.kind {T}.aggregateReport.fit = {joint._string(finding['result_kind'])}"
    _checked(lines, audits, "resultKind", kind)
    claims = [(kind, "resultKind")]
    if constrained:
        claims.append(_age_trees(lines, audits, constrained, material["prior_age_projections"], budget))
    def publication(bs, suffix, fit):
        return (f"{ORIGINALS}.publishedRegions {fit} {bs} = terminalRegions{suffix} ∧ "
                f"{ORIGINALS}.publishedHull {fit} {bs} = terminalHull{suffix}", f"published{suffix}")
    claims.append(publication("allBranches", "All", f"{T}.aggregateReport.fit"))
    for j in laws.values():
        claims.append((f"{MODULE}.compute {T}.window {T}.above {T}.guardRecord.threshold {T}.scale "
                       f"responseLaw {T}.rows{j} = branches{j}", f"branchValues{j}"))
    for i, (_, row) in enumerate(sorted(finding["worlds"].items())):
        j = laws[row["dynamics"]]
        claims.extend(_world(lines, audits, i, j, row, dimension, finding["target_state"], budget,
                             constrained=bool(constrained)))
        claims.append(publication(f"[branches{j}]", i, f"{T}.report{i}.fit"))
    _aggregate(lines, audits, finding, dimension, claims)
    docs = "".join(f"apply List.Forall₂.cons ⟨rfl,{CHILD}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
    marker = _marker(finding, budget)
    lines.extend([
        "def OriginalResult : Prop := ∃ req guard fit docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {T}.requestBytes guard ∧ Grammar.ByteDocument {CHILD}.requestBytes fit ∧",
        f"    {CHILD}.documentsMatch {CHILD}.originalBytes docs ∧",
        f"    Grammar.ByteDocument {T}.displayUnitBytes {T}.displayUnitValue ∧ {T}.displayChart docs = some {T}.chart ∧",
        f"    {ORIGINALS}.response req {T}.chart.1 = some responseLaw ∧ {ORIGINALS}.passageRequest req = some guard ∧",
        f"    {T}.adopted guard = some ({finding['steps']},{T}.window) ∧ {passage.ORIGINALS}.setRequest? guard = some fit ∧",
        f"    {passage.ORIGINALS}.readGuard guard {T}.chart = some ({T}.guardRecord,{T}.threshold) ∧ 0 < {T}.scale ∧",
        f"    {CHILD}.roster docs = some () ∧ {T}.registered docs = some () ∧ {T}.documentedErrors fit docs ∧",
        f"    {T}.originalWorldPassages fit docs ∧ originalBranches fit docs",
        f"theorem {ORIGINAL_THEOREM} : OriginalResult := by",
        f"  refine ⟨requestValue,{T}.requestValue,{CHILD}.requestValue,{CHILD}.originalValues,requestValid,",
        f"    {T}.requestValid,{CHILD}.requestValid,?_,{T}.displayUnitValid,{T}.originalChart,registeredResponse,passageRequest,",
        f"    {T}.adoptedWindow,{T}.fitRequest,{T}.originalGuard,{T}.positiveScale,{CHILD}.completeRoster,",
        f"    {T}.originalRoster,{T}.originalReadingErrors,{T}.originalPassages,checkedOriginalBranches⟩",
        "  " + docs + "exact List.Forall₂.nil",
        f"theorem {marker} : OriginalResult := {ORIGINAL_THEOREM}",
    ])
    _audit(lines, audits, ORIGINAL_THEOREM)
    _audit(lines, audits, marker)
    if constrained:
        age_marker = _age_marker(finding)
        lines.append(f"theorem {age_marker} : OriginalResult := {ORIGINAL_THEOREM}")
        _audit(lines, audits, age_marker)
    if decision is not None:
        grading.render(lines, audits, decision, finding, budget)
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits, finding, lock


def guarded_claims(finding, audits, finding_sha256):
    claims = passage.passage_claims(finding, audits)
    checked = set(audits)
    age_claims = prior_age_claims(finding, checked)
    required = [ORIGINAL_THEOREM, _finding_marker(finding, finding_sha256), "passageRequest", "registeredResponse", "allReadingDates",
                "everyTerminalBranch", "resultKind", "publishedAll", "checkedOriginalBranches"]
    required.extend(f"branchValues{j}" for j in range(len(finding["branches_by_law"])))
    for i, (_, row) in enumerate(sorted(finding["worlds"].items())):
        required.extend(f"{prefix}{i}" for prefix in ("branchSound", "datedAges", "published", "worldTerminal", "originalWorld"))
        require((f"{NAMESPACE}.inhabited{i}" in checked) == (row["fit_status"] == "inhabited"), BINDING)
    require(all(f"{NAMESPACE}.{key}" in checked for key in required)
            and (f"{NAMESPACE}.inhabitedTerminal" in checked) == (finding["fit_status"] == "inhabited"), BINDING)
    return {**claims, **age_claims, "original_guarded_response_kernel_checked": True,
            "original_pretrigger_readings_kernel_checked": True, "original_terminal_response_enclosure_kernel_checked": True,
            "original_terminal_branch_cover_kernel_checked": True}


def native_dependencies(claims):
    modules, methods, helpers = passage.native_dependencies(claims)
    modules.extend([MODULE, ORIGINALS])
    methods.extend([HIT + ".endpoint_margins", *(MODULE + "." + name for name in
                    ("post_derivative", "post_equation", "delayed_margin", "terminal_exists", "terminal_unique",
                     "covered_iff", "world_sound")), *(ORIGINALS + "." + name for name in
                    ("pretrigger", "branch_union", "hull_encloses", "published_encloses"))])
    helpers.extend([Path(__file__), Path(evidence.__file__)])
    if claims.get("original_prior_constrained_reading_ages_kernel_checked"):
        methods.extend(ORIGINALS + "." + s for s in ("prior_age_exact", "checked_pretrigger",
                                                      "AgeBounds.fallback_iff", "AgeBounds.fallback_extrema"))
        helpers.extend([Path(evidence.affine_projection.__file__), Path(passage.worlds.projection.__file__)])
    return modules, methods, helpers


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    require(finding["format"] == evidence.RESULT and finding["request_sha256"] == adopted_digest, BINDING)
    claims = guarded_claims(finding, audits, raw_digest(canonical(finding, budget.limits)))
    modules, methods, helpers = native_dependencies(claims)
    decision_claims = {}
    if decision is not None:
        from scicert.policy import guarded_response_decisions as policy
        from . import coupled_guarded_decision_native as grading
        decision_claims = grading.receipt(decision, finding, audits, budget)
        modules.extend(["SciCert.UQ.CoupledReadingSubset", "SciCert.UQ.CoupledReadingDecision",
                        "SciCert.UQ.CoupledThresholdDecision", grading.MODULE])
        methods.extend(grading.METHODS)
        helpers.extend([Path(grading.__file__), Path(policy.__file__), Path(policy.passage.__file__),
                        Path(policy.actions.__file__)])
    native = check_owned_source(installation, list(dict.fromkeys(modules)), list(dict.fromkeys(methods)), audits, code,
                                proof_path, budget, helpers=helpers, source_limit=budget.limits.bytes)
    return {"format": FORMAT, "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding, "native": native,
            **{k: finding[k] for k in ("passage_request_sha256", "passage_finding_sha256", "fit_request_sha256",
                                       "fit_finding_sha256")}, **claims, **decision_claims, "source_binding": "host scientific language admission",
            "digest_computation": "host SHA-256", "empirical_qualification_established": False}
