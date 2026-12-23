"""Scoped source/root admission for the uniform-Bernoulli linear world class.

This profile adds nonvacuity and source-declared native-effect invariance checks;
it does not establish arbitrary-world consistency, empirical adequacy, physical
truth, or production qualification.
"""
import json
import re

from .codec import canonical, decode, raw_digest
from .errors import require
from .lean_source import byte_source
from ..numerics.rational import format_q, rational
from ..numerics.spd import exact_solve
from ..policy.compatibility import uniform_linear_world

PROFILE = "spd-bernoulli-mean-admission/v1"
SOURCE_FORMAT = "scicert-canonical-admission-source/0.1"
REQUEST_FORMAT = "scicert-canonical-admission-request/0.1"
EFFECT = "native-world-invariant/v1"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def environment(verifier, root):
    require(root["kind"] == "certificate", "UNSUPPORTED_ROOT_KIND")
    environment_ref = verifier.payload(root)["environment"]
    payload = verifier.payload(environment_ref)
    return environment_ref, payload


def selected(verifier, root):
    _, payload = environment(verifier, root)
    return payload["profile"] == PROFILE


def validate_environment(payload):
    # Source and request bytes are independent inputs, not environment fields:
    # embedding their identities would make environment-scoped declarations cyclic.
    require("admission" not in payload, "ADMISSION_FIELDS")


def _digest(value, code):
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _reference(digest, kind):
    return {"digest": digest, "kind": kind, "schema_version": "0.2"}


def _decode(raw, verifier, code):
    # Ingress limits also bound the native packet captured below.
    value = decode(raw, verifier.budget.limits)
    require(canonical(value, verifier.budget.limits) == raw, code,
            "Admission source and request must use canonical JSON bytes")
    return value


def prepare(verifier, root, result):
    """Recompute the complete admission packet from the actual selected root."""
    environment_ref, environment_payload = environment(verifier, root)
    require(environment_payload["profile"] == PROFILE, "UNSUPPORTED_PROFILE")
    validate_environment(environment_payload)
    source_raw = verifier.admission_source
    request_raw = verifier.requested_claim
    require(type(source_raw) is bytes and type(request_raw) is bytes,
            "UNRESOLVED_OBLIGATION",
            "The admission profile requires independent source and request bytes")
    require(len(source_raw) + len(request_raw) <= verifier.budget.limits.bytes,
            "BYTE_LIMIT")
    source = _decode(source_raw, verifier, "ADMISSION_SOURCE_NONCANONICAL")
    request = _decode(request_raw, verifier, "ADMISSION_REQUEST_NONCANONICAL")
    require(type(source) is dict and set(source) == {"format", "profile", "declarations"},
            "ADMISSION_SOURCE_FIELDS")
    require(source["format"] == SOURCE_FORMAT and source["profile"] == PROFILE,
            "ADMISSION_SOURCE_FORMAT")
    require(type(request) is dict and
            set(request) == {"format", "profile", "root", "source", "assumptions"},
            "ADMISSION_REQUEST_FIELDS")
    require(request["format"] == REQUEST_FORMAT and request["profile"] == PROFILE,
            "ADMISSION_REQUEST_FORMAT")
    require(request["root"] == root["digest"], "ADMISSION_ROOT_MISMATCH")
    require(request["source"] == raw_digest(source_raw), "ADMISSION_SOURCE_BINDING")
    require(type(request["assumptions"]) is list and
            all(type(item) is str for item in request["assumptions"]),
            "ADMISSION_ASSUMPTION_CLOSURE")
    actual_assumptions = sorted(result.assumptions)
    require(request["assumptions"] == actual_assumptions,
            "ADMISSION_ASSUMPTION_CLOSURE")

    declarations = source["declarations"]
    require(type(declarations) is list, "ADMISSION_DECLARATIONS")
    native = {}
    for row in declarations:
        verifier.budget.tick()
        require(type(row) is dict and set(row) == {"assumption", "claim", "effect"},
                "NATIVE_DECLARATION_FIELDS")
        require(row["effect"] == EFFECT, "NATIVE_LEGACY_SUBSTITUTION")
        assumption_key = _digest(row["assumption"], "UNKNOWN_NATIVE_REFERENCE")
        claim_key = _digest(row["claim"], "NATIVE_CLAIM_IDENTITY")
        require(assumption_key not in native, "NATIVE_DECLARATION_DUPLICATE")
        require(assumption_key in verifier.graph.objects, "UNKNOWN_NATIVE_REFERENCE")
        assumption = verifier.payload(_reference(assumption_key, "assumption"))
        require(assumption["category"] == "mathematical", "AUTHORITY_MISMATCH")
        require(assumption["statement"]["digest"] == claim_key, "NATIVE_CLAIM_IDENTITY")
        # Resolution checks the actual statement object and its content digest.
        verifier.payload(assumption["statement"])
        native[assumption_key] = row
    require([row["assumption"] for row in declarations] == sorted(native),
            "ADMISSION_DECLARATION_ORDER")

    mathematical = set()
    physical = []
    for key in actual_assumptions:
        assumption = verifier.payload(_reference(key, "assumption"))
        if assumption["category"] == "mathematical":
            mathematical.add(key)
        elif assumption["category"] == "physical":
            physical.append(key)
        else:
            require(False, "AUTHORITY_MISMATCH")
    missing = mathematical - set(native)
    unknown = set(native) - mathematical
    require(not missing, "NATIVE_DECLARATION_MISSING")
    require(not unknown, "UNKNOWN_NATIVE_REFERENCE")
    require(physical, "PHYSICAL_ADMISSION_REQUIRED")

    groups = {}
    for key in physical:
        assumption = verifier.payload(_reference(key, "assumption"))
        claim = verifier.payload(assumption["statement"])
        prop = claim["proposition"]
        require(claim["context"] == [] and prop["tag"] == "predicate" and
                prop["symbol"] == "mean_discrepancy/v1" and len(prop["args"]) == 3,
                "AUTHORITY_MISMATCH")
        model_ref = prop["args"][0]["value"]
        target_ref = prop["args"][1]["value"]
        bound = prop["args"][2]["value"]
        require(target_ref["kind"] == "physical-target" and bound["tag"] == "literal",
                "ADMISSION_TARGET_BINDING")
        discrepancy = rational(bound["value"])
        model = verifier.payload(model_ref)
        matrix = verifier.matrix(model["operator"])
        rhs = verifier.vector(model["rhs_coefficient"])
        solution = exact_solve(matrix, rhs)
        require(matrix.apply(solution) == rhs, "COMPATIBILITY_SOLUTION_WITNESS")
        mean = solution[model["coordinate"]]
        groups.setdefault(target_ref["digest"], []).append({
            "assumption": key, "model": model_ref, "target": target_ref,
            "solution": solution, "mean": mean, "discrepancy": discrepancy,
        })

    worlds = []
    for target, bands in sorted(groups.items()):
        witness = uniform_linear_world([
            {"mean": format_q(row["mean"]), "discrepancy": format_q(row["discrepancy"])}
            for row in bands
        ])
        # Supplied bands/slopes are never consumed. This witness is freshly
        # derived from the selected assumptions and exact matrix solutions.
        worlds.append({"target": target, "bands": bands, "witness": witness})

    receipt = {
        "format": "scicert-canonical-admission-receipt/0.1",
        "profile": PROFILE, "source_sha256": raw_digest(source_raw),
        "request_sha256": raw_digest(request_raw), "root": root["digest"],
        "assumptions": actual_assumptions,
        "native_declarations": sorted(native),
        "worlds": [{"target": world["target"], "slope": world["witness"]["slope"],
                    "assumptions": [row["assumption"] for row in world["bands"]]}
                   for world in worlds],
        "scope": "uniform-bernoulli-linear-discrepancy-and-declared-native-invariance-only",
        "general_joint_world_consistency_established": False,
        "empirical_adequacy_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
    }
    return {"source_raw": source_raw, "request_raw": request_raw,
            "source": source, "request": request, "native": sorted(native),
            "worlds": worlds, "receipt": receipt}


def _string(value):
    return json.dumps(value, ensure_ascii=True)


def _real(token):
    from .lean_numeric import qsource
    return f"(({qsource(token)} : ℚ) : ℝ)"


def _limits(limits):
    return ("{" + ", ".join([
        f"bytes := {limits.bytes}", f"depth := {limits.depth}",
        f"nodes := {limits.nodes}", f"stringChars := {limits.string_chars}",
    ]) + "}")


def _native_declaration(row):
    return f"⟨{_string(row['assumption'])},{_string(row['claim'])}⟩"


def replay(replay, root):
    """Attach verifier-owned admission evidence to the ordinary root replay."""
    verifier = replay.v
    packet = prepare(verifier, root, verifier.result(root))
    previous = getattr(verifier, "admission_packets", {}).get(root["digest"])
    require(previous is not None and
            canonical(previous["receipt"]) == canonical(packet["receipt"]),
            "STALE_ADMISSION_EVIDENCE")
    source = packet["source"]
    request = packet["request"]
    declarations = [
        "def admissionSourceBytes : List UInt8 := " + byte_source(packet["source_raw"]),
        "def admissionRequestBytes : List UInt8 := " + byte_source(packet["request_raw"]),
        "def admissionWireLimits : SciCert.Wire.Limits := " + _limits(verifier.budget.limits),
        "def expectedAdmissionSource : SciCert.CanonicalAdmission.Source := ⟨[" +
            ",".join(_native_declaration(row) for row in source["declarations"]) + "]⟩",
        "def expectedAdmissionRequest : SciCert.CanonicalAdmission.Request := ⟨" +
            ",".join([_string(request["root"]), _string(request["source"]),
                      "[" + ",".join(_string(key) for key in request["assumptions"]) + "]"]) + "⟩",
        "theorem admission_source_decode : SciCert.CanonicalAdmission.decodeSource "
            "admissionSourceBytes admissionWireLimits = some expectedAdmissionSource := by decide +kernel",
        "theorem admission_request_decode : SciCert.CanonicalAdmission.decodeRequest "
            "admissionRequestBytes admissionWireLimits = some expectedAdmissionRequest := by decide +kernel",
    ]
    world_names = []
    world_types = []
    model_lemmas = {}
    for index, world in enumerate(packet["worlds"]):
        name = f"admissionWorld{index}"
        world_names.append(name)
        slope = world["witness"]["slope"]
        bands = []
        for band_index, row in enumerate(world["bands"]):
            model_name, n = replay.denote.model(row["model"])
            model = verifier.payload(row["model"])
            matrix_name, _ = replay.denote.matrix(model["operator"])
            rhs_name = replay.denote.vector(model["rhs_coefficient"])
            if row["model"]["digest"] not in model_lemmas:
                solution_name = f"admissionSolutionQ{len(model_lemmas)}"
                model_lemmas[row["model"]["digest"]] = solution_name
                from .lean_numeric import vector_source
                declarations.append(vector_source(
                    solution_name, [format_q(value) for value in row["solution"]], n))
                declarations.append(f"""def {solution_name}Real (i : Fin {n}) : ℝ := (({solution_name} i : ℚ) : ℝ)
lemma {solution_name}_solution : SciCert.MatrixBounds.applyMatrix {matrix_name}.A {solution_name}Real = {rhs_name}.value := by
  funext i
  have exactQ : ∑ j, {matrix_name}.Aq i j * {solution_name} j = {rhs_name}.vq i := by
    revert i
    decide +kernel
  have lifted := congrArg (fun z : ℚ ↦ (z : ℝ)) exactQ
  simpa only [SciCert.MatrixBounds.applyMatrix, {solution_name}Real, Rat.cast_sum, Rat.cast_mul] using lifted
lemma {solution_name}_mean : {model_name}.q = {solution_name}Real {model_name}.coordinate := by
  have same : {model_name}.unit = {solution_name}Real :=
    {model_name}.unique.unique {model_name}.unit_solution {solution_name}_solution
  exact congrFun same {model_name}.coordinate
""")
            mean = format_q(row["mean"])
            discrepancy = format_q(row["discrepancy"])
            proposition = (f"SciCert.Semantics.discrepancy {model_name}.q "
                           f"(fun θ : SciCert.Bernoulli.Parameter ↦ θ.val * {_real(slope)}) {_real(discrepancy)}")
            band_name = f"{name}Band{band_index}"
            declarations.append(f"""theorem {band_name} : {proposition} := by
  apply SciCert.Semantics.linearTarget_discrepancy
  rw [{model_lemmas[row['model']['digest']]}_mean]
  change |{_real(slope)} - {_real(mean)}| ≤ {_real(discrepancy)}
  exact_mod_cast (show |({qsource_inline(slope)}) - ({qsource_inline(mean)})| ≤ ({qsource_inline(discrepancy)}) by decide +kernel)
""")
            bands.append(band_name)
        target = f"(fun θ : SciCert.Bernoulli.Parameter ↦ θ.val * {_real(slope)})"
        conjunction = " ∧ ".join(
            f"SciCert.Semantics.discrepancy {replay.denote.model(row['model'])[0]}.q target {_real(format_q(row['discrepancy']))}"
            for row in world["bands"])
        world_type = f"∃ target : SciCert.Bernoulli.Parameter → ℝ, {conjunction}"
        world_types.append(world_type)
        declarations.append(f"theorem {name} : {world_type} := by\n"
                            f"  refine ⟨{target}, ?_⟩\n" + _conjunction_proof(bands))

    native_names = []
    native_types = []
    for index, key in enumerate(packet["native"]):
        assumption = verifier.payload(_reference(key, "assumption"))
        claim = replay.claim(assumption["statement"])
        name = f"admissionNative{index}"
        native_names.append(name)
        native_type = f"∀ first second : {replay.denote.world}, {claim} first ↔ {claim} second"
        native_types.append(native_type)
        declarations.append(f"theorem {name} : {native_type} := by\n  intro first second\n  rfl\n")

    conjunctions = ["admission_source_decode", "admission_request_decode", *world_names, *native_names]
    admission_type = " ∧ ".join([
        "SciCert.CanonicalAdmission.decodeSource admissionSourceBytes admissionWireLimits = some expectedAdmissionSource",
        "SciCert.CanonicalAdmission.decodeRequest admissionRequestBytes admissionWireLimits = some expectedAdmissionRequest",
        *(f"({item})" for item in [*world_types, *native_types]),
    ])
    declarations.append(f"theorem admission : {admission_type} := by\n" + _conjunction_proof(conjunctions))
    declarations.append("#print axioms admission")
    return "\n".join(declarations) + "\n"


def qsource_inline(token):
    value = rational(token)
    return f"(({value.numerator} : ℚ) / ({value.denominator} : ℚ))"


def _conjunction_proof(names):
    if not names:
        return "  trivial\n"
    if len(names) == 1:
        return f"  exact {names[0]}\n"
    lines = [f"  refine ⟨{names[0]}, ?_⟩"]
    for name in names[1:-1]:
        lines.append(f"  refine ⟨{name}, ?_⟩")
    lines.append(f"  exact {names[-1]}")
    return "\n".join(lines) + "\n"
