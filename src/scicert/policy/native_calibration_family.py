"""Bind a signed probability interval to the original registered family and physical likelihoods."""
import errno
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import registry_identity
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.proof_environment import file_hash
from scicert.language.v1 import answer_reference_native as reference, calibration_mixture_family_native as driver
from scicert.language.v1 import modules, scientific
from scicert.language.v1.ast import LanguageError

from . import calibration_family_requirement as criterion, native_dissipative_mean as provenance, numerical_requirement


SCOPE = "SciCertCalibrationFamilyUse"
ORIGINAL_THEOREM = SCOPE + ".originalUseCriterion"
FAMILY, MIXTURE, SOURCES = driver.MODULE, driver.base.MODEL, driver.base.SOURCES
_BINDING = "NATIVE_CALIBRATION_FAMILY_USE_BINDING"
_PROOF = "NATIVE_CALIBRATION_FAMILY_USE_PROOF"
_STATES = {"established": "SATISFIED", "witnessed-violation": "VIOLATED"}
_CLAIMS = ("original_convex_joint_prior_family_kernel_checked", "original_calibration_world_masses_kernel_checked",
           "original_joint_calibration_prior_kernel_checked", "normalized_joint_calibration_world_law_kernel_checked",
           "family_positive_support_kernel_checked", "family_evidence_kernel_checked", "family_target_event_probability_kernel_checked")


def _checked(lines, proofs, name, statement):
    lines.append(f"theorem {name} : {statement} := " + kernel_decision(statement, _PROOF))
    proofs.append(name)


def _adopted(lines, proofs, result, budget):
    target, subject = result["target"], result["subject"]
    string = driver.joint._string
    lines.extend([
        "def intervalFrom (adopted : Value) : Option (ℚ × ℚ) := do",
        "  let .object fields := adopted | none",
        f'  Fields.literal? {string(criterion.FORMAT)} (← Fields.field? fields "format")',
        '  let .object subject ← Fields.field? fields "subject" | none',
        *(f"  Fields.literal? {string(subject[k])} (← Fields.field? subject {string(k)})"
          for k in ("source", "request", "binding", "checker_build", "proof_environment")),
        '  let .object target ← Fields.field? fields "target" | none',
        *(f"  Fields.literal? {string(target[k])} (← Fields.field? target {string(k)})"
          for k in ("claim", "intended_use", "protocol_digest", "target_id", "metric")),
        '  let .array [lo,hi] ← Fields.field? target "admissible_interval" | none',
        "  return (← Fields.rational? 256 lo, ← Fields.rational? 256 hi)",
        "def admitted : ℚ × ℚ := " + driver.polygon._band(target["admissible_interval"], budget)])
    _checked(lines, proofs, "adoptedRange", "intervalFrom criterionValue = some admitted")


def _established(lines, proofs):
    _checked(lines, proofs, "allPositive", f'{FAMILY}.familyStatus ({FAMILY}.generators q rows) = "all-positive"')
    _checked(lines, proofs, "reportedRange", f"{FAMILY}.familyTarget ({FAMILY}.generators q rows) = some reported")
    _checked(lines, proofs, "contained", "admitted.1 ≤ reported.1 ∧ reported.2 ≤ admitted.2")
    lines.extend([
        "def claim (pinned : Value) (docs : Materials) (band : ℚ × ℚ) : Prop :=",
        f"  ∀ e a b, {SOURCES}.Represents (cells pinned docs q) e a b → ∀ p : {FAMILY}.Mixture q,",
        f"    0 < {FAMILY}.mixedMass rows p e ∧ Contains band ({FAMILY}.mixedPart rows p e a .target / {FAMILY}.mixedMass rows p e)",
        "theorem established : claim baseRequest originalValues admitted := by",
        "  intro e a b original p",
        "  have h := semantics e a b original",
        "  have positive := h.all_positive allPositive p",
        "  have enclosed := ((h.probabilities true .target trivial) reported reportedRange).2 p positive",
        "  exact ⟨positive,le_trans (by exact_mod_cast contained.1) enclosed.1,",
        "    le_trans enclosed.2 (by exact_mod_cast contained.2)⟩"])
    return "established"


def _violation(lines, proofs, finding, witness):
    names = sorted(finding["family_generators"])
    index = names.index(witness)
    lines.extend([f"def selected : Fin q.priors.length := ⟨{index},by decide +kernel⟩",
                  "abbrev chosen := (q.priors.get selected).2",
                  f"abbrev view := {FAMILY}.generator q rows chosen"])
    quoted = driver.joint._string(witness)
    _checked(lines, proofs, "selectedGenerator", f"(q.priors.get selected).1 = {quoted}")
    _checked(lines, proofs, "positiveEvidence", 'view.status = "BOUNDED" ∧ 0 < view.evidence.1')
    _checked(lines, proofs, "reportedRange", "view.atQuantity .target = some reported")
    _checked(lines, proofs, "separated", "reported.2 < admitted.1 ∨ admitted.2 < reported.1")
    lines.extend([f"def firstViolation := ({FAMILY}.generators q rows).find? fun g =>",
                  '  g.2.status == "BOUNDED" && (g.2.target.any fun b => decide (b.2 < admitted.1 ∨ admitted.2 < b.1))'])
    _checked(lines, proofs, "firstWitness", f"firstViolation.map Prod.fst = some {quoted}")
    lines.extend([
        "def claim (pinned : Value) (docs : Materials) (band : ℚ × ℚ) : Prop :=",
        f"  ∀ e a b, {SOURCES}.Represents (cells pinned docs q) e a b → ∃ i : Fin q.priors.length,",
        f"    (q.priors.get i).1 = {quoted} ∧ 0 < {MIXTURE}.trueMass rows (q.priors.get i).2 e ∧",
        f"    ¬ Contains band ({MIXTURE}.trueMass rows (q.priors.get i).2 a / {MIXTURE}.trueMass rows (q.priors.get i).2 e)",
        "theorem violation : claim baseRequest originalValues admitted := by",
        "  intro e a b original",
        "  have h := (semantics e a b original).generator_band selected .target trivial",
        "  have positive := h.1.positive_of_lower positiveEvidence.2",
        "  obtain ⟨band,atBand,inside⟩ := h.2.2 positive",
        "  have eqBand : band = reported := Option.some.inj (atBand.symm.trans reportedRange)",
        "  subst band",
        "  refine ⟨selected,selectedGenerator,positive,?_⟩",
        "  intro allowed",
        "  rcases separated with left | right",
        "  · exact (not_lt_of_ge allowed.1) (lt_of_le_of_lt inside.2 (by exact_mod_cast left))",
        "  · exact (not_lt_of_ge allowed.2) (lt_of_lt_of_le (by exact_mod_cast right) inside.1)"])
    return "violation"


def _use_source(base_code, audits, result, finding, raw_criterion, budget):
    lines, proofs = SourceLines(budget.limits.bytes), []
    base, family = driver.CHILD, driver.NAMESPACE
    lines.extend([base_code.rstrip("\n"), f"namespace {SCOPE}", "open SciCert.Wire",
                  "open SciCert.UQ.CalibratedPosteriorBounds (Contains)",
                  "set_option maxRecDepth 40000", "set_option maxHeartbeats 10000000",
                  f"open {base} (originalValues cells Materials)", f"abbrev q := {base}.declared",
                  f"abbrev rows := {base}.publishedRows", f"abbrev baseRequest := {base}.requestValue"])
    declarations, names = wire_document_native.render_document("criterion", raw_criterion, source_limit=lines.remaining)
    lines.extend(declarations)
    audits.extend(f"{SCOPE}.{name}" for name in names)
    _adopted(lines, proofs, result, budget)
    witness = result["criterion_witness_generator"]
    quantity = result["family_target_event_probability"] if witness is None else result["witness_event_probability"]
    lines.extend(["def reported : ℚ × ℚ := " + driver.polygon._band(quantity, budget),
                  f"theorem semantics (e a b) (original : {SOURCES}.Represents (cells baseRequest originalValues q) e a b) :",
                  f"    {FAMILY}.Conclusions q rows e a b :=",
                  f"  {FAMILY}.sound q rows {family}.originalFamilyRoster e a b ({SOURCES}.rowBounds _ {base}.certifiedCells e a b original)"])
    verdict = _established(lines, proofs) if witness is None else _violation(lines, proofs, finding, witness)
    lines.extend(["theorem originalUseCriterion : ∃ adopted req derived docs band,",
                  f"  Grammar.ByteDocument criterionBytes adopted ∧ Grammar.ByteDocument {family}.requestBytes req ∧",
                  f"  Grammar.ByteDocument {base}.requestBytes derived ∧ {FAMILY}.baseRequest req = some derived ∧",
                  f"  {base}.documentsMatch {base}.originalBytes docs ∧ {base}.registered derived docs = some q ∧",
                  f"  intervalFrom adopted = some band ∧ (∃ e a b, {SOURCES}.Represents (cells derived docs q) e a b) ∧",
                  "  claim derived docs band := by",
                  f"  exact ⟨criterionValue,{family}.requestValue,baseRequest,originalValues,admitted,",
                  f"    criterionValid,{family}.requestValid,{base}.requestValid,{family}.originalFamilyRequest,",
                  f"    {base}.originalDocuments,{base}.originalRegistration,adoptedRange,",
                  f"    {SOURCES}.exists_original _ {base}.certifiedCells {base}.distinctKeys,{verdict}⟩"])
    for name in [*proofs, verdict, "originalUseCriterion"]:
        lines.append(f"#print axioms {name}")
        audits.append(f"{SCOPE}.{name}")
    lines.append(f"end {SCOPE}")
    return lines.source()


def _replay(result, subject, attachments, backend, roots):
    require(scientific._unchanged_checker_build() == subject["checker_build"], _BINDING)
    read = numerical_requirement._file
    original = read(attachments, result["criterion"])
    adopted = decode(original)
    target = result["target"]
    require(adopted.get("format") == criterion.FORMAT and adopted.get("subject") == subject
            and adopted.get("target") == target, _BINDING)
    source = read(attachments, subject["source"], modules.MAX_SOURCE_BYTES)
    imports = tuple(read(attachments, pin, modules.MAX_SOURCE_BYTES) for pin in subject["dependencies"])
    require(len(source) + sum(map(len, imports)) <= modules.MAX_TOTAL_BYTES, "MODULE_RESOURCE_LIMIT")
    request = read(attachments, subject["request"])
    originals = scientific._attachments({pin: read(attachments, pin, scientific.MAX_ATTACHMENT_BYTES)
                                        for pin in subject["originals"]})
    selected = scientific.bind_source(source, dependencies=imports).binding(subject["binding"])
    arguments = {key: target[key] for key in ("protocol_digest", "target_id")}
    require(selected.category == "inference" and selected.profile == criterion.PROFILE
            and selected.language_source_sha256 == subject["source"] and selected.value == arguments, _BINDING)
    admission = criterion.check_originals(request, originals, target)
    roots.update(admission.identities)
    budget = Budget(Limits(seconds=backend.timeout, input_integer_bits=256, arithmetic_bits=8192))
    with backend.session(budget), reference._proof_file(backend) as path:
        code, audits, finding, lock = driver.render_study(selected, request, subject["request"], originals, budget)
        require(lock == selected.module_lock_sha256 and (lock is None or lock in roots)
                and finding["originals"] == subject["originals"] and "diagnostic" not in finding
                and raw_digest(canonical(finding, budget.limits)) == result["recomputed_witness"], _BINDING)
        criterion.bind_report(finding, request, admission)
        verdict, details = criterion.decision(finding, target)
        require(verdict["state"] == result["state"] and all(k in result and result[k] == v for k, v in details.items()),
                _BINDING)
        code = _use_source(code, audits, result, finding, original, budget)
        helpers = [Path(m.__file__) for m in (criterion, numerical_requirement, reference, provenance)] + [Path(__file__)]
        receipt = driver.certify_rendered(source, binding=subject["binding"], adopted_digest=subject["request"],
                                          installation=backend, proof_path=path, budget=budget, code=code,
                                          audits=audits, finding=finding, lock=lock, extra_helpers=helpers)
        base = {"native_format": driver.FORMAT, "binding": subject["binding"], "source_sha256": subject["source"],
                "request_sha256": subject["request"], "base_request_sha256": admission.base_request_sha256,
                "finding_sha256": result["recomputed_witness"], "module_lock_sha256": lock,
                "checker_build": subject["checker_build"], "proof_environment_sha256": subject["proof_environment"],
                "required_claims": list(_CLAIMS)}
        checked = reference._checked(base, receipt, ORIGINAL_THEOREM, raw_digest(code.encode()), backend, audits=audits)
        native = receipt["native"]
        obj = path.with_suffix(".olean")
        require(checked["status"] == "CHECKED" and native["proof_environment"] == backend.proof_environment.receipt()
                and receipt.get("empirical_qualification_established") is False
                and receipt.get("causal_identification_established") is False
                and path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= budget.limits.bytes
                and obj.is_file() and not obj.is_symlink() and obj.stat().st_size > 0
                and file_hash(path, tick=budget.tick) == native["proof_source_sha256"]
                and file_hash(obj, tick=budget.tick) == native.get("proof_object_sha256"), _PROOF)
        deps = driver.native_dependencies(finding, audits, helpers)
        cohort = provenance._cohort(native, backend, roots, recipe=deps[:3])
        branch = "established" if result["criterion_status"] == "established" else "violation"
        theorems = [driver.CHILD + "." + driver.base.ORIGINAL_THEOREM, driver.NAMESPACE + "." + driver.ORIGINAL_THEOREM,
                    SCOPE + ".adoptedRange", SCOPE + ".reportedRange", SCOPE + "." + branch, ORIGINAL_THEOREM]
        if branch == "violation":
            theorems.extend((SCOPE + ".firstWitness", SCOPE + ".positiveEvidence", SCOPE + ".separated"))
        else:
            theorems.extend((SCOPE + ".allPositive", SCOPE + ".contained"))
        require(all(name in native["input_audits"] for name in theorems), _PROOF)
        artifacts = {**cohort, "format": driver.FORMAT, "binding": subject["binding"], "source": subject["source"],
                     "request": subject["request"], "criterion": result["criterion"], "finding": result["recomputed_witness"],
                     "module_lock": lock, "checker_build": subject["checker_build"], "compiler": backend.compiler_digest,
                     "registry": native["registry"], "proof_environment": subject["proof_environment"], "theorems": theorems,
                     "theorem_source": native["proof_source_sha256"], "theorem_object": native["proof_object_sha256"],
                     "base_request_sha256": finding["base_request_sha256"], "base_finding_sha256": finding["base_finding_sha256"],
                     "reference": checked["identity"], "admissible_interval": target["admissible_interval"],
                     "criterion_status": result["criterion_status"], "family_status": finding["family_status"],
                     "positive_generators": checked["positive_generators"],
                     "criterion_witness_generator": result["criterion_witness_generator"],
                     "witness_event_probability": result["witness_event_probability"]}
        if "calibration_chains" in finding:
            artifacts["calibration_chains_by_calibration"] = receipt["original_calibration_chains_by_calibration"]
        roots.update(criterion.dependencies(finding))
        roots.update((artifacts["reference"], artifacts["theorem_source"], artifacts["theorem_object"]))
        return artifacts


def bind_proof(result, subject, attachments, backend, trust):
    """Certify the use-specific inclusion or the named positive counterexample against original inputs."""
    if backend is None:
        return provenance._incomplete(result, "MISSING", "The signed probability criterion requires its adopted Lean installation")
    try:
        status = result.get("criterion_status")
        require(result.get("method") == criterion.METHOD and result.get("subject") == subject
                and status in _STATES and result.get("state") == _STATES[status]
                and result.get("selected_requirement_satisfied") is (status == "established"), _BINDING)
        require(type(backend) is LeanInstallation, "NATIVE_CALIBRATION_FAMILY_INSTALLATION")
        environment = backend.proof_environment
        require(environment.identity == subject["proof_environment"], "NATIVE_CALIBRATION_FAMILY_ENVIRONMENT")
        roots = set(result["authority_dependencies"])
        roots.update((subject["source"], subject["request"], subject["checker_build"], environment.identity,
                      backend.compiler_digest, environment.trust_token, registry_identity(), *subject["originals"],
                      *subject["dependencies"], result["criterion"], result["recomputed_witness"]))
        blocked = trust.withdrawn | trust.advisories
        if blocked:
            roots.update(pin for entry in environment.manifest["inventory"].values()
                         if (pin := entry.get("sha256")) in blocked)
        affected = roots & blocked
        if not affected:
            artifacts = _replay(result, subject, attachments, backend, roots)
            roots.add(raw_digest(canonical(artifacts)))
            affected = roots & blocked
        if affected:
            return provenance._incomplete(result, "INADMISSIBLE", "A selected native proof dependency is withdrawn or advised",
                                          affected=sorted(affected), authority_dependencies=sorted(roots))
        return {**result, **provenance._SCOPE, "source_criterion_satisfied": status == "established",
                "native_proof_established": True, "native_artifacts": artifacts, "authority_dependencies": sorted(roots)}
    except (VerificationError, LanguageError) as error:
        state = "UNRESOLVED" if reference._status(error.code) == "RESOURCE_LIMIT" else "INADMISSIBLE"
        return provenance._incomplete(result, state, error.code)
    except MemoryError:
        return provenance._incomplete(result, "UNRESOLVED", "RESOURCE_LIMIT")
    except OSError as error:
        limited = isinstance(error, TimeoutError) or error.errno in (errno.ENOMEM, errno.ENOSPC, errno.EMFILE, errno.ENFILE)
        return provenance._incomplete(result, "UNRESOLVED" if limited else "INADMISSIBLE", "NATIVE_CALIBRATION_FAMILY_PROOF_IO")
