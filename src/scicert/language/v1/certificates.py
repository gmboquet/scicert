"""Admitted scalar-linear/bounded-mean source adapter to the common verifier.

This is a bounded HOST_PYTHON_BRIDGE. It constructs the existing solver and
bounded-IID certificates, never a new verification engine. Kernel checking of
the emitted proof program does not prove this frontend's semantic preservation.
Sampling, uniform numerical accuracy and physical adequacy remain explicit.
"""
from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
import json
import math
from collections.abc import Mapping
from typing import Any

from scicert import api
from scicert.core.codec import canonical, ingress, raw_digest
from scicert.core.errors import VerificationError
from scicert.evidence.bounded_iid import ASSUMPTIONS
from scicert.numerics.rational import format_q, rational
from scicert.proof import ProofBuilder, proof_request

from .ast import LanguageError, Node, export
from .compiler import _unchanged_implementation
from .runtime import encode_value
from .types import Type, same_type_arguments

PROFILE = "scalar-linear-bounded-mean/v1"
FORMAT = "scicert-language-certificate/1"
COMPILATION_FORMAT = "scicert-language-claim-compilation/1"
REQUEST_FORMAT = "scicert-language-request/1"
MAX_OBSERVATIONS = 4096
MAX_ARTIFACT_BYTES = 16_000_000
MAX_ARTIFACT_NODES = 200_000
MAX_ARTIFACT_DEPTH = 128
MAX_DIAGNOSTIC_CHARS = 1_000_000
ERROR_CHANNELS = ("data", "algebraic", "roundoff", "quadrature", "geometry", "boundary", "reconstruction")
CONSTRUCTORS = frozenset({"linear_system", "inverse_witness", "bounded_iid_mean",
                          "iid_bounded", "mean_radius", "bounded_iid_witness"})


def _require(condition: bool, code: str, message: str, node: Node | None = None):
    if not condition:
        raise LanguageError(code, message, node.span) if node else LanguageError(code, message)


def _exact(value: Any, label: str) -> Fraction:
    _require(type(value) in (Fraction, int), "CERTIFICATE_NUMERIC_TYPE", f"{label} requires an exact dimensionless number")
    result = Fraction(value)
    _require(max(result.numerator.bit_length(), result.denominator.bit_length()) <= 256,
             "CERTIFICATE_NUMERIC_LIMIT", f"{label} exceeds the certificate profile's rational budget")
    return result


def _fields(value: Any, expected: set[str], label: str):
    _require(type(value) is dict and set(value) == expected, "CERTIFICATE_FIELDS", f"Incorrect {label} fields")
    return value


def _diagnostic_json(value):
    """Bound ordinary JSON transport without interpreting diagnostic authority."""
    pending = [(value, 0)]
    visited = 0
    serialized_bytes = 0
    while pending:
        item, depth = pending.pop()
        visited += 1
        _require(visited <= MAX_ARTIFACT_NODES and depth <= MAX_ARTIFACT_DEPTH,
                 "CERTIFICATE_RESOURCE_LIMIT", "Certificate JSON exceeds its node or depth limit")
        if item is None:
            serialized_bytes += 4
        elif type(item) is bool:
            serialized_bytes += 4 if item else 5
        elif type(item) is int:
            _require(-(2**63) <= item < 2**63, "CERTIFICATE_ARTIFACT", "JSON integer is outside the transport range")
            serialized_bytes += len(str(item))
        elif type(item) is float:
            _require(math.isfinite(item), "CERTIFICATE_ARTIFACT", "Diagnostic JSON numbers must be finite")
            serialized_bytes += len(json.dumps(item, allow_nan=False))
        elif type(item) is str:
            _require(len(item) <= MAX_DIAGNOSTIC_CHARS, "CERTIFICATE_RESOURCE_LIMIT", "Diagnostic string is too large")
            try:
                serialized_bytes += len(json.dumps(item, ensure_ascii=False).encode("utf-8"))
            except UnicodeError as error:
                raise LanguageError("CERTIFICATE_ARTIFACT", "Diagnostic text is not valid Unicode") from error
        elif type(item) is list:
            serialized_bytes += 2 + max(0, len(item) - 1)
            _require(visited + len(pending) + len(item) <= MAX_ARTIFACT_NODES,
                     "CERTIFICATE_RESOURCE_LIMIT", "Certificate JSON exceeds its node limit")
            pending.extend((child, depth + 1) for child in item)
        elif type(item) is dict:
            serialized_bytes += 2 + max(0, len(item) - 1) + len(item)
            _require(all(type(key) is str for key in item), "CERTIFICATE_ARTIFACT", "JSON object keys must be strings")
            _require(visited + len(pending) + 2 * len(item) <= MAX_ARTIFACT_NODES,
                     "CERTIFICATE_RESOURCE_LIMIT", "Certificate JSON exceeds its node limit")
            pending.extend((child, depth + 1) for child in item.values())
            pending.extend((key, depth + 1) for key in item)
        else:
            raise LanguageError("CERTIFICATE_ARTIFACT", "Certificate diagnostics must contain JSON data only")
        _require(serialized_bytes <= MAX_ARTIFACT_BYTES, "CERTIFICATE_RESOURCE_LIMIT",
                 "Certificate JSON exceeds its aggregate byte limit")


def decode_diagnostic_document(value: dict | bytes) -> dict:
    """Decode bounded JSON transport, including finite timing data in kernel reports."""
    _require(type(value) in (dict, bytes), "CERTIFICATE_ARTIFACT", "Expected a certificate object or UTF-8 JSON bytes")
    if type(value) is dict:
        _diagnostic_json(value)
        try:
            raw = json.dumps(value, ensure_ascii=False, allow_nan=False, separators=(",", ":")).encode("utf-8")
        except (ValueError, TypeError, RecursionError, UnicodeError) as error:
            raise LanguageError("CERTIFICATE_ARTIFACT", "Certificate is not valid JSON data") from error
    else:
        raw = value
    _require(len(raw) <= MAX_ARTIFACT_BYTES, "CERTIFICATE_RESOURCE_LIMIT", "Certificate JSON exceeds its byte limit")
    try:
        source = raw.decode("utf-8")
    except UnicodeError as error:
        raise LanguageError("CERTIFICATE_ARTIFACT", "Certificate is not valid UTF-8") from error
    depth = 0
    quoted = escaped = False
    for character in source:
        if quoted:
            if escaped:
                escaped = False
            elif character == "\\":
                escaped = True
            elif character == '"':
                quoted = False
        elif character == '"':
            quoted = True
        elif character in "[{":
            depth += 1
            _require(depth <= MAX_ARTIFACT_DEPTH, "CERTIFICATE_RESOURCE_LIMIT", "Certificate JSON is too deeply nested")
        elif character in "]}":
            depth -= 1

    def pairs(items):
        result = {}
        for key, child in items:
            _require(key not in result, "CERTIFICATE_ARTIFACT", "Duplicate JSON object key")
            result[key] = child
        return result

    def integer(token):
        _require(token != "-0" and len(token) <= 20, "CERTIFICATE_ARTIFACT", "JSON integer is not canonical or is outside the transport range")
        return int(token)

    def nonfinite(_):
        raise LanguageError("CERTIFICATE_ARTIFACT", "Diagnostic JSON numbers must be finite")

    try:
        decoded = json.loads(source, object_pairs_hook=pairs, parse_int=integer, parse_constant=nonfinite)
    except (ValueError, RecursionError) as error:
        raise LanguageError("CERTIFICATE_ARTIFACT", "Certificate is not valid JSON") from error
    _diagnostic_json(decoded)
    return decoded


def decode_artifact(value: dict | bytes) -> dict:
    """Decode the certificate envelope and check its exact scientific evidence."""
    decoded = decode_diagnostic_document(value)
    _fields(decoded, {"format", "evidence", "verification"}, "certificate artifact")
    _require(decoded["format"] == FORMAT, "CERTIFICATE_FORMAT", "Unknown language certificate format")
    _require(type(decoded["evidence"]) is dict and type(decoded["verification"]) is dict,
             "CERTIFICATE_ARTIFACT", "Evidence and verification must be JSON objects")
    try:
        decoded["evidence"] = ingress(decoded["evidence"])
    except VerificationError as error:
        raise LanguageError(error.code, str(error)) from error
    return decoded


def encode_artifact(value: dict) -> bytes:
    """Serialize a validated certificate envelope deterministically.

    Finite verifier diagnostics may use JSON floats; all scientific evidence is
    still passed through the strict exact-value ingress before serialization.
    """
    decoded = decode_artifact(value)
    try:
        raw = json.dumps(decoded, sort_keys=True, separators=(",", ":"),
                         ensure_ascii=False, allow_nan=False).encode("utf-8")
    except (TypeError, ValueError, RecursionError, UnicodeError) as error:
        raise LanguageError("CERTIFICATE_ARTIFACT", "Certificate is not serializable JSON data") from error
    _require(len(raw) <= MAX_ARTIFACT_BYTES, "CERTIFICATE_RESOURCE_LIMIT",
             "Certificate JSON exceeds its byte limit")
    return raw


def _plain_json(value):
    """Convert immutable runtime mappings without host-specific representations."""
    if isinstance(value, Mapping):
        return {key: _plain_json(child) for key, child in value.items()}
    if isinstance(value, (tuple, list)):
        return [_plain_json(child) for child in value]
    return value


def _properties(node: Node, expected: set[str]):
    out = {}
    for member in node["members"]:
        _require(member.kind == "property", "CERTIFICATE_CLAIM_MEMBER", "This profile admits claim properties only", member)
        _require(member["name"] not in out, "CERTIFICATE_DUPLICATE_FIELD", f"Duplicate claim field {member['name']}", member)
        out[member["name"]] = member["value"]
    return _fields(out, expected, f"{node['name']} claim")


def _call(node: Node, name: str, arity: int):
    _require(node.kind == "call" and node["callee"].kind == "name" and node["callee"]["name"] == name,
             "CERTIFICATE_CONSTRUCTOR", f"Expected admitted constructor {name}", node)
    args = node["arguments"]
    _require(len(args) == arity and all(arg["name"] is None for arg in args),
             "CERTIFICATE_CONSTRUCTOR_ARITY", f"{name} requires {arity} positional arguments", node)
    return tuple(arg["value"] for arg in args)


def _request(value: Any):
    request = ingress(value)
    _fields(request, {"format", "profile", "numerical", "statistical", "assumptions"}, "request")
    _require(request["format"] == REQUEST_FORMAT and request["profile"] == PROFILE,
             "CERTIFICATE_REQUEST_PROFILE", "Unsupported independently supplied request profile")
    _fields(request["numerical"], {"name", "coefficient", "rhs", "maximum_error"}, "numerical request")
    _fields(request["statistical"], {"name", "count", "lower", "upper", "sampling_radius", "total_radius", "risk"}, "statistical request")
    _require(request["assumptions"] == list(ASSUMPTIONS), "CERTIFICATE_ASSUMPTION_POLICY",
             "The request must retain every bounded-IID scientific condition")
    n, s = request["numerical"], request["statistical"]
    _require(type(n["name"]) is str and type(s["name"]) is str and n["name"] != s["name"],
             "CERTIFICATE_REQUEST_NAMES", "Two distinct requested claim names are required")
    _require(type(s["count"]) is int and 0 < s["count"] <= MAX_OBSERVATIONS,
             "CERTIFICATE_OBSERVATION_COUNT", "Observation count outside the admitted profile")
    for key in ("coefficient", "rhs", "maximum_error"):
        rational(n[key], 256)
    for key in ("lower", "upper", "sampling_radius", "total_radius", "risk"):
        rational(s[key], 256)
    return request


def _implementation_identity():
    return _unchanged_implementation()


def _lower(source: bytes, dependencies):
    from .scientific import _resolve_scientific_module
    from .runtime import execute

    module, module_lock = _resolve_scientific_module(source, dependencies)
    pure = []
    claims = {}
    seen_science = False
    for decl in module.declarations:
        if decl.kind == "scientific":
            seen_science = True
            _require(decl["category"] == "claim", "CERTIFICATE_UNSUPPORTED_DECLARATION",
                     "This adapter admits only scalar-linear and bounded-IID claim blocks", decl)
            _require(decl["name"] not in claims, "CERTIFICATE_DUPLICATE_CLAIM", "Duplicate claim", decl)
            claims[decl["name"]] = decl
        else:
            _require(not seen_science, "CERTIFICATE_DECLARATION_ORDER", "Pure declarations must precede claims", decl)
            _require(decl.kind not in ("input", "import", "foreign"), "CERTIFICATE_EXTERNAL_INPUT",
                     "This profile requires closed, pinned source inputs", decl)
            _require(decl.get("name") not in CONSTRUCTORS, "CERTIFICATE_CONSTRUCTOR_SHADOW",
                     "A source declaration cannot replace an admitted profile constructor", decl)
            pure.append(decl)
    _require(len(claims) == 2, "CERTIFICATE_REQUIRED_CLAIMS",
             "The source must contain one numerical claim and one statistical claim")
    names = {}
    for name, claim in claims.items():
        kinds = [member["value"] for member in claim["members"]
                 if member.kind == "property" and member["name"] == "kind"]
        _require(len(kinds) == 1 and kinds[0].kind == "string"
                 and kinds[0]["value"] in {"numerical", "statistical"},
                 "CERTIFICATE_CLAIM_KIND", "Each claim requires a unique literal supported kind", claim)
        kind = kinds[0]["value"]
        _require(kind not in names, "CERTIFICATE_REQUIRED_CLAIMS",
                 "The source must contain one numerical claim and one statistical claim", claim)
        names[kind] = name
    numerical_name, statistical_name = names["numerical"], names["statistical"]
    _require(not ({decl.get('name') for decl in pure} & set(claims)), "CERTIFICATE_NAME_COLLISION", "A claim cannot shadow a computation")
    prefix = replace(module, declarations=tuple(pure))
    evaluated = {}
    evaluations = []

    def evaluate(expr: Node):
        # A derived immutable AST is evaluated by the same typed executor. The
        # source-to-AST and this lowering step are explicitly host-trusted.
        key = id(expr)
        if key not in evaluated:
            names = {decl.get("name") for decl in pure}
            name = "_certificate_expression"
            while name in names:
                name += "_"
            binding = Node("let", {"name": name, "type": None, "value": expr}, expr.span)
            run = execute(replace(prefix, declarations=prefix.declarations + (binding,)), binding=name)
            evaluated[key] = run.value
            evaluations.append({
                "backend": "host-reference-interpreter/1",
                "expression": export(expr),
                "value": ({"kind": "language_type", "value": run.value.export()}
                          if type(run.value) is Type else encode_value(run.value)),
                "trace": _plain_json(run.trace),
                "steps": run.steps,
                "kernel_checked": False,
            })
        return evaluated[key]

    def number(expr: Node, label: str):
        return _exact(evaluate(expr), label)

    numerical_fields = {"kind", "subject", "target", "bound", "evidence"}
    typed_fields = {"proposition", "assumptions", "claim_target", "formal_evidence"}
    has_typed_claim = any(member.kind == "property" and member["name"] in typed_fields
                          for member in claims[numerical_name]["members"])
    n = _properties(claims[numerical_name], numerical_fields | typed_fields if has_typed_claim else numerical_fields)
    a_expr, b_expr = _call(n["target"], "linear_system", 2)
    inverse_expr, contraction_expr, residual_expr = _call(n["evidence"], "inverse_witness", 3)
    a, b, candidate, radius = (number(expr, label) for expr, label in
                               ((a_expr, "coefficient"), (b_expr, "rhs"), (n["subject"], "candidate"), (n["bound"], "bound")))
    inverse, contraction, residual = (number(expr, label) for expr, label in
                                      ((inverse_expr, "inverse"), (contraction_expr, "contraction"), (residual_expr, "residual")))
    numerical_target = {"name": numerical_name, "coefficient": format_q(a), "rhs": format_q(b),
                        "maximum_error": format_q(radius)}
    typed_claim = None
    if has_typed_claim:
        from scicert.core.language_types import claim_target_type, check_formal_evidence

        proposition = evaluate(n["proposition"])
        assumptions = evaluate(n["assumptions"])
        claim_target = evaluate(n["claim_target"])
        formal_evidence = evaluate(n["formal_evidence"])
        reconstructed = claim_target_type(proposition, assumptions, n["claim_target"].span)
        _require(same_type_arguments(claim_target, reconstructed), "CERTIFICATE_TYPED_TARGET",
                 "ClaimTarget differs from its exact Proposition and AssumptionSet", n["claim_target"])
        check_formal_evidence(claim_target, formal_evidence, n["formal_evidence"].span)
        typed_claim = {
            "proposition": proposition.export(),
            "assumptions": assumptions.export(),
            "target": claim_target.export(),
            "evidence": formal_evidence.export(),
            "typing_only": True,
            "proof_validation_established": False,
        }

    def csr(value):
        return {"kind": "csr/v1", "n": 1, "rows": [0, 1], "columns": [0], "values": [format_q(value)]}

    packet = {
        "format": "scicert-solver-certificate/0.1", "operator": csr(a),
        "rhs": [format_q(b)], "candidate": [format_q(candidate)],
        "stability": {"model": "verified-approximate-inverse/v1", "operator": "original", "inverse": csr(inverse), "contraction": format_q(contraction)},
        "residual": {"norm": "euclidean/v1", "upper": format_q(residual)},
        "arithmetic": {"model": "exact-rational/v1", "outward_rounding": "not-required"},
        "preconditioner": None, "qoi": None,
        "error_channels": {key: {"status": "unresolved", "bound": None,
                                  "basis": "Separate physical/model certificate required"} for key in ERROR_CHANNELS},
        "resource_bounds": {"max_dimension": 1, "max_nonzeros": 2, "max_arithmetic_bits": 4096},
    }
    numerical_request = {"format": "scicert-linear-solve-claim/0.1", "operator": packet["operator"],
                         "rhs": packet["rhs"], "candidate": packet["candidate"], "qoi": None,
                         "coordinate_radius": format_q(radius)}
    s = _properties(claims[statistical_name], {"kind", "subject", "procedure", "law", "statement", "risk", "evidence"})
    _require(s["subject"].kind == "name" and s["subject"]["name"] == numerical_name,
             "CERTIFICATE_NUMERICAL_LINK", "Statistical numerical budget must name the source numerical claim")
    _call(s["law"], "iid_bounded", 0)
    observations_expr, lower_expr, upper_expr, center_expr = _call(s["procedure"], "bounded_iid_mean", 4)
    sampling_expr, total_expr = _call(s["statement"], "mean_radius", 2)
    (degree_expr,) = _call(s["evidence"], "bounded_iid_witness", 1)
    raw_observations = evaluate(observations_expr)
    _require(type(raw_observations) in (tuple, list) and 0 < len(raw_observations) <= MAX_OBSERVATIONS,
             "CERTIFICATE_OBSERVATIONS", "A nonempty, bounded one-dimensional observation array is required")
    observations = [_exact(value, "observation") for value in raw_observations]
    center = sum(observations, Fraction(0)) / len(observations)
    supplied_center = number(center_expr, "observed center")
    _require(supplied_center == center, "CERTIFICATE_OBSERVED_MEAN",
             "Source mean calculation does not equal the exact mean of the supplied observations")
    lower, upper, sampling, total, risk = (number(expr, label) for expr, label in
        ((lower_expr, "lower"), (upper_expr, "upper"), (sampling_expr, "sampling radius"),
         (total_expr, "total radius"), (s["risk"], "risk")))
    degree = number(degree_expr, "witness degree")
    _require(degree.denominator == 1, "CERTIFICATE_WITNESS_DEGREE", "Witness degree must be an integer")
    _require(all(lower <= value <= upper for value in observations), "CERTIFICATE_OBSERVATION_SUPPORT", "An observed value lies outside the declared support")
    statistical_target = {"name": statistical_name, "count": len(observations), "lower": format_q(lower),
                          "upper": format_q(upper), "sampling_radius": format_q(sampling),
                          "total_radius": format_q(total), "risk": format_q(risk)}
    statistics = {"format": "scicert-bounded-iid/0.1", "claim": {
        "format": "scicert-bounded-iid-claim/0.1", "count": len(observations),
        "support": {"lower": format_q(lower), "upper": format_q(upper)},
        "numerical_error": format_q(radius), "sampling_radius": format_q(sampling),
        "total_radius": format_q(total), "risk": format_q(risk), "target": "common-expectation/v1"},
        "witness": {"degree": int(degree)}}
    builder = ProofBuilder()
    # Construct candidate leaves only. The convenience solver and bounded_mean
    # methods validate witnesses; that belongs after independent target binding.
    def candidate_leaf(profile, method, packet, claim):
        return builder.certificate({"tag": "atom", "profile": profile, "claim": claim}, method,
                                   source=builder.attachment(canonical(packet), "application/json"),
                                   request=builder.attachment(canonical(claim), "application/json"))

    solver = candidate_leaf("solver/v1", "solver-source/v1", packet, numerical_request)
    mean = candidate_leaf("bounded-iid/v1", "bounded-iid-source/v1", statistics, statistics["claim"])
    root = builder.conjunction(solver, mean)
    program = canonical(builder.bundle([root]))
    wire_program = ingress(program)
    goal = proof_request(program)
    return {
        "format": COMPILATION_FORMAT, "profile": PROFILE, "source_sha256": module.source_sha256,
        "targets": {"numerical": numerical_target, "statistical": statistical_target},
        **({"typed_claim": typed_claim} if typed_claim is not None else {}),
        "observed_center_expression": export(center_expr),
        "implementation": _implementation_identity(),
        "lineage": {
            "language": module.language, "module": module.name, "version": module.version,
            **({"module_lock_sha256": module_lock} if module_lock is not None else {}),
            "claims": [{"name": claims[name]["name"], "category": claims[name]["category"],
                        "span": export(claims[name].span)} for name in claims],
            "proof_roots": wire_program["roots"],
            "source_translation": "HOST_PYTHON_BRIDGE",
            "semantic_preservation_established": False,
        },
        "evaluations": evaluations,
        "program": wire_program, "proof_request": goal,
        "attachments": {key: value.hex() for key, value in sorted(builder.attachments.items())},
        "observed": {"count": len(observations), "values": [format_q(value) for value in observations],
                     "mean": format_q(center), "interval": {"lower": format_q(center - total), "upper": format_q(center + total)}},
        "authority": {"source_translation": "HOST_PYTHON_BRIDGE", "verified_compilation_established": False,
                      "observed_arithmetic_kernel_checked": False,
                      "expression_evaluation_kernel_checked": False,
                      "uniform_numerical_accuracy_established": False, "actual_study_sampling_established": False,
                      "physical_qualification_established": False, "rsi_eligibility_established": False,
                      "conditions": list(ASSUMPTIONS)},
    }


def compile_claims(source: bytes, *, dependencies=()) -> dict:
    """Lower a closed source study into proposed targets and an unchecked proof graph.

    The proof request describes the roots of this candidate graph. The independent
    task request is supplied separately at certification time.
    """
    _require(type(source) is bytes, "CERTIFICATE_SOURCE_TYPE", "Claim compilation requires original source bytes")
    try:
        _implementation_identity()
        compiled = _lower(source, dependencies)
        _implementation_identity()
        return compiled
    except VerificationError as error:
        raise LanguageError(error.code, str(error)) from error


def _certificate_evidence(compiled: dict, target: dict) -> dict:
    """Bind an independently decoded request to a freshly reconstructed compilation."""
    numerical, statistical = compiled["targets"]["numerical"], compiled["targets"]["statistical"]
    _require(numerical["name"] == target["numerical"]["name"] and statistical["name"] == target["statistical"]["name"],
             "CERTIFICATE_REQUIRED_CLAIMS", "Requested numerical and statistical claim names must match the source")
    _require(numerical == target["numerical"], "CERTIFICATE_NUMERICAL_TARGET",
             "Source numerical target differs from the independently requested target")
    _require(statistical == target["statistical"], "CERTIFICATE_STATISTICAL_TARGET",
             "Source statistical target differs from the independent request")
    if "typed_claim" in compiled:
        from scicert.core.language_types import assumption_set_type, claim_target_type, proposition_type

        independent = claim_target_type(
            proposition_type(
                f"{PROFILE}/numerical/{target['numerical']['name']}",
                canonical(target["numerical"]).decode("utf-8"),
            ),
            assumption_set_type(()),
        )
        _require(compiled["typed_claim"]["target"] == independent.export(), "CERTIFICATE_TYPED_TARGET",
                 "Typed source claim differs from the independently requested target or assumptions")
    return {**{key: value for key, value in compiled.items()
               if key not in {"format", "targets", "observed_center_expression"}},
            "request": target, "request_sha256": raw_digest(canonical(target))}


def _verify(evidence, backend, proof_backend, *, limits=None):
    _implementation_identity()
    _require(backend in ("exact-rational", "strict-lean"), "CERTIFICATE_BACKEND", "Unknown verification backend")
    _require(backend != "strict-lean" or proof_backend is not None, "CERTIFICATE_NATIVE_BACKEND_REQUIRED",
             "Strict Lean verification requires an explicitly configured LeanInstallation")
    _require(backend != "exact-rational" or proof_backend is None, "CERTIFICATE_BACKEND_CONFLICT",
             "Supply strict-lean when requesting native proof replay")
    attachments = {key: bytes.fromhex(value) for key, value in evidence["attachments"].items()}
    # Preserve the certificate API's precise witness-error diagnostics. Check
    # the freshly rebuilt leaf bytes using the original verifier before dispatch.
    from scicert.evidence.bounded_iid import verify_certificate as verify_mean
    from scicert.numerics.solver_source import verify_certificate as verify_solver
    leaf_checks = {"solver-source/v1": verify_solver, "bounded-iid-source/v1": verify_mean}
    for item in evidence["program"]["objects"]:
        rule = item["object"]["payload"]["rule"]
        check_leaf = leaf_checks.get(rule["method"])
        if check_leaf is not None:
            check_leaf(attachments[rule["source"]["sha256"]], requested_claim=attachments[rule["request"]["sha256"]])
    verification = api.verify(canonical(evidence["program"]), requested_claim=canonical(evidence["proof_request"]),
                              attachments=attachments, limits=limits, proof_backend=proof_backend)
    _implementation_identity()
    return verification


def _certify_claims(compiled_claims: dict, request: dict | bytes, *, backend="exact-rational", proof_backend=None):
    """Internal only. Callers reconstruct the compilation from the original source first."""
    try:
        _implementation_identity()
        evidence = _certificate_evidence(compiled_claims, _request(request))
        verification = _verify(evidence, backend, proof_backend)
    except VerificationError as error:
        raise LanguageError(error.code, str(error)) from error
    return {"format": FORMAT, "evidence": evidence, "verification": verification}


def certify(source: bytes | str, request: dict | bytes, *, backend="exact-rational", proof_backend=None, dependencies=()):
    """Compile a closed admitted study and invoke the existing common verifier.

    ``request`` must come from the independently adopted task/protocol. This
    function never chooses an easier target from a candidate's declaration.
    Host OPEN results are retained as OPEN, without native/scientific authority.
    """
    raw = source.encode("utf-8") if type(source) is str else source
    _require(type(raw) is bytes, "CERTIFICATE_SOURCE_TYPE", "Source must be original UTF-8 bytes or text")
    return _certify_claims(compile_claims(raw, dependencies=dependencies), request, backend=backend, proof_backend=proof_backend)


def replay_certificate(source: bytes | str, request: dict | bytes, artifact: dict | bytes,
                       *, backend="exact-rational", proof_backend=None, dependencies=(), limits=None):
    """Rebuild source correspondence, compare every evidence byte, then reverify.

    The stored verification report has no replay authority. A fresh report is
    always returned, so old native or trust state cannot be inherited silently.
    """
    supplied = decode_artifact(artifact)
    raw = source.encode("utf-8") if type(source) is str else source
    _require(type(raw) is bytes, "CERTIFICATE_SOURCE_TYPE", "Source must be original UTF-8 bytes or text")
    try:
        _implementation_identity()
        evidence = _certificate_evidence(compile_claims(raw, dependencies=dependencies), _request(request))
        _implementation_identity()
        _require(canonical(supplied["evidence"]) == canonical(evidence),
                 "CERTIFICATE_REPLAY_MISMATCH", "Original source, target, frontend or emitted evidence changed")
        verification = _verify(evidence, backend, proof_backend, limits=limits)
    except VerificationError as error:
        raise LanguageError(error.code, str(error)) from error
    return {"format": FORMAT, "evidence": evidence, "verification": verification}
