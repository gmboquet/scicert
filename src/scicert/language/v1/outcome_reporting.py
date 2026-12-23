"""Keep recorded workflow outcomes attached to their own claim and authority scopes."""

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError
from scicert.core.proof_environment import HASH
from scicert.numerics.rational import rational


from .ast import LanguageError


FORMAT = "scicert-language-workflow-outcomes/1"


def _native_identity(value):
    return type(value) is str and HASH.fullmatch(value) is not None


def _native_error(binding):
    return LanguageError("WORKFLOW_NATIVE_EVIDENCE", f"Recorded native evidence for {binding} does not correspond to the selected originals")


def _native_projection(finding, profile, name):
    if profile == "affine_measure_transport" and finding.get("kernel_checked") is True:
        proof = finding.get("kernel_evidence")
        if type(proof) is not dict or type(proof.get("proof_environment")) is not dict:
            raise _native_error(name)
        if (proof.get("accepted") is not True or proof.get("per_input_kernel_proof") is not True
                or proof.get("source_sha256") != finding.get("source_sha256")
                or proof.get("request_sha256") != finding.get("uq_request_sha256")
                or proof.get("source_result") != finding.get("uq_result")
                or type(proof.get("input_command")) is not dict
                or proof.get("kernel_scope") != finding.get("kernel_checked_scope")):
            raise _native_error(name)
        return (proof, finding.get("request_sha256"), proof["proof_environment"].get("manifest_sha256"),
                proof["input_command"].get("compiler_sha256"), proof.get("kernel_scope"))

    from .application_checkers import profile as installed_profile
    extension = installed_profile(profile)
    if extension is None or extension.native is None:
        return None
    report_field, identity_field, proof_field, report_digest_field = extension.native
    report = finding.get(report_field)
    if extension.nested_proof:
        if type(report) is not dict or proof_field not in report:
            return None
        proof = report[proof_field]
        report = {key: value for key, value in report.items() if key != proof_field}
    else:
        if proof_field not in finding:
            return None
        proof = finding[proof_field]
    if type(report) is not dict or type(proof) is not dict:
        raise _native_error(name)
    try:
        if proof.get(report_digest_field) != raw_digest(canonical(report)):
            raise _native_error(name)
    except VerificationError as error:
        raise _native_error(name) from error
    return proof, report.get(identity_field), proof.get("proof_environment_sha256"), None, proof.get("scope")


def recorded_native_bindings(record, results):
    """Summarize original-scoped native records without rechecking the proof."""
    inputs = record["request"]
    if type(inputs) is not dict or "native_backend" not in inputs:
        return {}
    backend = inputs["native_backend"]
    if (type(backend) is not dict or set(backend) != {"environment_sha256", "compiler_sha256"}
            or not all(map(_native_identity, backend.values()))):
        raise _native_error("the selected backend")
    requests = inputs.get("verification_requests_sha256")
    findings = {}
    for name, finding in results.items():
        profile = finding["language_binding"]["profile"]
        selected = _native_projection(finding, profile, name)
        if selected is None:
            continue
        proof, request, environment, compiler, scope = selected
        roots = {key: proof.get(key) for key in ("proof_source_sha256", "proof_object_sha256")}
        if (type(requests) is not dict or not _native_identity(request) or requests.get(name) != request
                or environment != backend["environment_sha256"]
                or (profile == "affine_measure_transport" and compiler != backend["compiler_sha256"])
                or proof.get("kernel_checked") is not True
                or proof.get("checker_build") != finding.get("checker_build")
                or not all(map(_native_identity, roots.values()))
                or not scope or not (type(scope) is str or
                                     type(scope) is list and all(type(item) is str and item for item in scope))):
            raise _native_error(name)
        findings[name] = {
            "status": "RECORDED_CONDITIONAL_KERNEL_CHECK", "profile": profile,
            "source_sha256": finding["language_binding"]["source_sha256"], "request_sha256": request,
            "scope": scope, "environment_sha256": environment, **roots,
        }
    return findings


def _stage(layer):
    return {key: layer[key] for key in ("status", "verdict", "diagnostic", "reason") if key in layer}


def _intake(layers):
    for name in ("author", "admit", "compile"):
        layer = layers[name]
        if layer["verdict"] in ("REJECTED", "UNSUPPORTED"):
            disposition = "UNSUPPORTED_INTAKE" if layer["verdict"] == "UNSUPPORTED" else "INTAKE_FAILURE"
            return {"disposition": disposition, "stage": name, **_stage(layer)}
    return {"disposition": "ADMITTED", "stage": "compile", **_stage(layers["compile"])}


def _definite_excess(interval, threshold):
    if type(interval) is not list or len(interval) != 2:
        return False
    try:
        lower, upper = map(rational, interval)
        accepted = rational(threshold)
    except VerificationError:
        return False
    return 0 <= accepted < lower <= upper


def _assurance(result, report):
    missing, roles = report.get("missing_originals"), report.get("layers")
    result["conclusion"] = {"use": report.get("use"), "coverage": report.get("coverage")}
    if type(missing) is list and missing and all(type(pin) is str for pin in missing):
        result["disposition"] = "MISSING_EVIDENCE"
        result["unresolved"] = [
            {"kind": "original", "sha256": pin, "next": "Supply the original selected by the assurance plan."}
            for pin in missing
        ]
    if type(roles) is dict:
        result["unresolved"].extend(
            {"kind": "assurance-role", "role": role, "next": "Reopen and review the original evidence for this role."}
            for role, row in roles.items() if type(row) is dict and row.get("evidence_status") == "NOT_ESTABLISHED"
        )


def _interval(result, finding):
    target = finding.get("adopted_request_sha256")
    interval = finding.get("held_out_excess_interval")
    threshold = finding.get("discrepancy_threshold")
    result["conclusion"] = {
        "target_sha256": target, "held_out_excess_interval": interval, "threshold": threshold,
        "empirical_decision": finding.get("empirical_decision"),
    }
    if (type(target) is str and target == result["request_sha256"] and finding["status"] == "REJECTED"
            and finding.get("empirical_decision") == "REJECTED"
            and finding.get("source_bound_observations") is True and _definite_excess(interval, threshold)):
        result["disposition"] = "SCOPED_REFUTATION"


def _mixed_argument(result, report):
    result["conclusion"] = {"target": report.get("target"), "target_sha256": report.get("target_sha256"),
                            "tolerance": report.get("tolerance"), "comparisons": report.get("comparisons")}
    adverse, comparisons = report.get("adverse"), report.get("comparisons")
    if (result["recorded_status"] == "REJECTED" and type(adverse) is list and adverse and type(comparisons) is dict
            and all(type(pin) is str and type(comparisons.get(pin)) is dict
                    and comparisons[pin].get("decision") == "adverse"
                    and _definite_excess(comparisons[pin].get("absolute_difference"), report.get("tolerance"))
                    for pin in adverse)):
        result["disposition"] = "USE_REJECTION"


def _claim(name, finding, source_requests):
    binding = finding["language_binding"]
    profile = binding["profile"]
    status = finding["status"]
    disposition = "OPEN_CLAIM"
    if status == "REJECTED":
        disposition = "RECORDED_ADVERSE_FINDING"
    elif status in ("ACCEPTED", "ESTABLISHED", "BOUND_VERIFIED", "LOCAL_DECISION_VERIFIED"):
        disposition = "RECORDED_SCOPED_RESULT"
    result = {
        "profile": profile, "source_sha256": binding["source_sha256"], "recorded_status": status,
        "request_sha256": source_requests.get(name), "disposition": disposition, "conclusion": None, "unresolved": [],
    }
    if profile == "coupled-assurance-plan/v1" and type(finding.get("assurance_plan")) is dict:
        _assurance(result, finding["assurance_plan"])
    elif profile == "interval_validation":
        _interval(result, finding)
    elif profile == "mixed_argument.review" and type(finding.get("mixed_argument")) is dict:
        _mixed_argument(result, finding["mixed_argument"])
    return result


def interpret_workflow(record, results):
    """Project inspected records without executing a source or granting new authority."""
    layers, request = record["layers"], record["request"]
    source_requests = request.get("verification_requests_sha256") if type(request) is dict else None
    source_requests = source_requests if type(source_requests) is dict else {}
    # Raw observation witnesses contribute to empirical findings. Only
    # status-bearing findings record a claim disposition.
    claims = {name: _claim(name, finding, source_requests) for name, finding in results.items()
              if "status" in finding}
    closure = record["evidence"]["verification"]
    if record["profile"] == "scalar-linear-bounded-mean/v1" and type(closure) is dict:
        evidence = closure["evidence"]
        proof, authority = evidence.get("proof_request"), evidence.get("authority")
        conditions = authority.get("conditions") if type(authority) is dict else None
        claims["composed-certificate"] = {
            "profile": record["profile"], "source_sha256": record["source"]["sha256"],
            "request_sha256": request.get("certificate_supplied_sha256") if type(request) is dict else None,
            "recorded_status": layers["verify"]["status"],
            "disposition": "RECORDED_FORMAL_RESULT"
            if layers["verify"]["verdict"] in ("CONDITIONAL", "ESTABLISHED") else "OPEN_CLAIM",
            "conclusion": proof.get("claim") if type(proof) is dict else None,
            "unresolved": [
                {"kind": "premise", "premise": premise, "next": "Establish the retained premise for the intended use."}
                for premise in (conditions if type(conditions) is list else ())
            ],
        }
    return {
        "format": FORMAT, "workflow_identity": record["identity"], "source_sha256": record["source"]["sha256"],
        "intake": _intake(layers), "checking": _stage(layers["verify"]), "claims": claims,
        "intended_use": {
            "status": "NOT_QUALIFIED",
            "adverse_comparisons": [name for name, claim in claims.items() if claim["disposition"] == "USE_REJECTION"],
        },
        "record_only": True, "scientific_authority_established": False,
    }
