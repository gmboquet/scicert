"""Connect one signed whole-horizon process criterion to its two selected GeoLean proofs."""
from ..core.compartment_domain import ERROR_RULE, RULE, current_dependencies, matches_gate
from ..core.compartment_domain_native import NETWORK_PROFILE, PAIR_PROFILE
from ..core.errors import VerificationError, require


def _incomplete(result, state, reason, **details):
    return {**result, "state": state, "reason": reason, "source_criterion_satisfied": True,
            "selected_requirement_satisfied": False, "native_proof_established": False, **details}


def missing_proof(result, reason):
    return _incomplete(result, "MISSING", reason)


def _native(verifier, ref, rule, policy):
    require(ref["kind"] == "certificate" and verifier.payload(ref)["rule"] == rule, "NATIVE_REDUCTION_RULE")
    receipt = verifier.check_root(ref)
    require(receipt["status"] == "ACCEPTED" and receipt["kernel_checked"] and not receipt["assumptions"],
            "NATIVE_REDUCTION_PROOF_UNVERIFIED")
    checked = verifier.result(ref)
    require(checked.trust <= set(policy["allowed_trust"]), "NATIVE_REDUCTION_TRUST")
    # Produced by the installed strict verifier in this assessment's pinned
    # proof session. There is no attachment ingress for a prior proof result.
    proof = checked.metadata["proof"]
    require(proof["kernel_checked"] and proof["logical_conclusion"] == "SciCertReplay.certified",
            "NATIVE_REDUCTION_PROOF_UNVERIFIED")
    artifacts = {"theorem_source": proof["source_sha256"], "compiler": proof["compiler_sha256"],
                 "proof_environment": proof["proof_environment"]["manifest_sha256"],
                 "owned_library": proof["owned_library"]["manifest_sha256"], "modules": proof["library_objects"]}
    dependencies = current_dependencies(verifier, ref, checked.metadata) | checked.trust
    dependencies.update((artifacts["theorem_source"], artifacts["compiler"], artifacts["proof_environment"],
                         artifacts["owned_library"], proof["owned_library"]["binding_sha256"],
                         proof["owned_library"]["requested_binding_sha256"]))
    if proof["owned_library"]["host_pin"] is not None:
        dependencies.add(proof["owned_library"]["host_pin"])
    for module in artifacts["modules"].values():
        dependencies.update((module["object_sha256"], module["source_sha256"]))
    return checked.metadata, proof["original_input_scope"], artifacts, dependencies


def _same_error(verifier, ref, result, metadata, original):
    subject, target, domain = result["subject"], result["target"], result["domain"]
    require(verifier.payload(ref)["conclusion"]["digest"] == target["claim"], "NATIVE_REDUCTION_CLAIM")
    require(metadata["subject"] == {k:subject[k] for k in ("source","dependencies","binding","request")}
            and metadata["domain"] == domain
            and set(subject["originals"]) == {domain["model_digest"], domain["forcing_digest"]},
            "NATIVE_REDUCTION_ORIGINALS")
    require(all(metadata[k] == target[k] for k in ("retained","memory_steps","target","unit","maximum_absolute_error"))
            and metadata["knot_count"] == result["knot_count"]
            and metadata["maximum_error_upper"] == result["maximum_error_upper"], "NATIVE_REDUCTION_TARGET")
    require(original["profile"] in (PAIR_PROFILE, NETWORK_PROFILE) and
            original["uniform_same_input_error_at_all_knots"] and domain["time_support"] == "grid-knots" and
            domain["input_support"] == "cartesian-box", "NATIVE_REDUCTION_SCOPE")
    if original["profile"] == NETWORK_PROFILE:
        network = original["network"]
        require(network["dimension"] == metadata["state_dimension"] and network["knot_count"] == result["knot_count"]
                and network["memory_steps"] == target["memory_steps"] and network["maximum_error_upper"] == result["maximum_error_upper"],
                "NATIVE_REDUCTION_SCOPE")
    return {**{k:subject[k] for k in ("binding","source","request")},
            "model": domain["model_digest"], "forcing": domain["forcing_digest"]}


def require_proof(verifier, case, policy, trust, result):
    """Require direct kernel replay of the selected error and nonempty witness before qualification."""
    if case is None:
        return missing_proof(result, "A selected error certificate and constructive witness require an assessment case")
    if verifier.backend != "strict-lean":
        return _incomplete(result, "INADMISSIBLE", "The signed reduction criterion requires the strict-lean backend")
    if verifier.proof_backend is None:
        return missing_proof(result, "The required GeoLean installation is unavailable")
    wanted = result["subject"]["error_certificate"]
    ref = next((r for r in case["roots"] if r["kind"] == "certificate" and r["digest"] == wanted), None)
    if ref is None:
        return missing_proof(result, "The signed error certificate is absent from the selected case roots")
    class_ref = case["nonempty_witness"]
    try:
        error, error_scope, artifacts, dependencies = _native(verifier, ref, ERROR_RULE, policy)
        expected = _same_error(verifier, ref, result, error, error_scope)
        witness, class_scope, _, class_dependencies = _native(verifier, class_ref, RULE, policy)
        require(matches_gate(witness, result) and witness["compartment_domain"] == error["compartment_domain"]
                and class_scope["profile"] == "direct-discrete-cartesian-trajectory/v1" and class_scope["endpoint_bound"],
                "NATIVE_REDUCTION_NONEMPTY_SCOPE")
        require(all(scope[k] == v for scope in (error_scope, class_scope) for k,v in expected.items()),
                "NATIVE_REDUCTION_ORIGINALS")
        dependencies.update(class_dependencies)
        dependencies.update(result["authority_dependencies"])
        dependencies.update((case["policy"]["digest"], policy["requirement_inventory"]["sha256"]))
        affected = sorted(dependencies & (trust.withdrawn | trust.advisories))
        if affected:
            return _incomplete(result, "INADMISSIBLE", "A selected native proof dependency is withdrawn or advised",
                               affected=affected, authority_dependencies=sorted(dependencies))
        return {**result, "native_proof_established": True, "source_criterion_satisfied": True,
                "native_certificate": wanted, "constructive_witness": class_ref["digest"],
                "native_artifacts": artifacts, "authority_dependencies": sorted(dependencies),
                **({"native_network":error_scope["network"]} if "network" in error_scope else {}),
                "reason": "GeoLean checked the adopted finite-memory target bound at every knot for the inhabited model class"}
    except VerificationError as error:
        return _incomplete(result, "INADMISSIBLE", error.code)
