"""Intended-use decision for a freshly replayed, scoped FEM mean report."""

from ..campaign.admission import PublicAdmissionAdapter
from ..core.codec import canonical, digest, raw_digest
from ..core.dimensions import exponents
from ..core.errors import VerificationError, require
from ..core.scientific_context import resolved_fem_scope_pins
from .acquisition_requirement import evaluate_acquisition_gate
from .gates import decision, gate


FORMAT = "scicert-resolved-fem-intended-use/1"
_SELECTION_FIELDS = {"adapter", "activation", "registered_id", "criterion", "adoption", "review", "attachments"}
_STALE_ACTIVATION = {"ACTIVATION_EXPIRED", "ACTIVATION_TRUST_REBINDING", "STALE_TRUST_SNAPSHOT",
                     "TRUST_SNAPSHOT_REBINDING"}


def method_scope(profile, evidence, limits=None):
    """Return the scope bytes reviewed with the installed FEM replay method."""
    return canonical({
        "format": "scicert-resolved-fem-method-scope/1",
        "profile": profile,
        "checker_build": evidence["checker_build"],
        "registry": evidence["registry"],
        "proof_environment": evidence["proof_environment"]["manifest_sha256"],
    }, limits)


def use_scope(prepared, binding, limits=None):
    """Bind an independent acquisition criterion to this proof scope and finite record."""
    subject = {
        "format": "scicert-resolved-fem-use-scope/1",
        "model_target": prepared["scope"]["model_target"],
        "proof_scope": prepared["scope_identity"],
        "realized_report": prepared["realized_report"]["source"],
        "method_binding": binding,
    }
    return {**subject, "identity": digest(subject, limits)}


def assess(prepared, evidence, selection, *, original_dependencies, budget, expected_trust=None):
    """Assess the empirical requirement without transferring proof-stage authority."""
    gates = []
    result = {"format": FORMAT, "authority": "qualification-policy", "scope": None,
              "trust_snapshot": None, "physical_qualification_established": False}
    report = prepared.get("realized_report")
    if report is None:
        gates.append(gate("realized-record", "MISSING", "RESOLVED_FEM_USE_REPORT_REQUIRED"))
    else:
        try:
            require(type(selection) is dict and set(selection) == _SELECTION_FIELDS,
                    "RESOLVED_FEM_USE_SELECTION")
            adapter, activation = selection["adapter"], selection["activation"]
            require(type(adapter) is PublicAdmissionAdapter, "PUBLIC_ADMISSION_ADAPTER_REQUIRED")
            active, trust, now = PublicAdmissionAdapter._current_admission(adapter, activation)
            selected_trust = trust.identity()
            require(expected_trust is None or selected_trust == expected_trust, "RESOLVED_FEM_USE_TRUST_SCOPE")
            result.update(trust_snapshot=selected_trust, evaluation_time=now)
            scope = prepared["scope"]
            selected_method = raw_digest(method_scope(scope["profile"], evidence, budget.limits))
            require(active.binding.declaration["scope"] == selected_method,
                    "RESOLVED_FEM_USE_METHOD_SCOPE")
            require(not active.lifecycle["advisories"], "RESOLVED_FEM_USE_METHOD_ADVISORY")
            subject = use_scope(prepared, active.binding.identity, budget.limits)
            result["scope"] = subject
            dependencies = set(original_dependencies) | resolved_fem_scope_pins(prepared) | {
                subject["identity"], selected_method,
                evidence["checker_build"], evidence["registry"],
                evidence["proof_source_sha256"], evidence["proof_object_sha256"],
                evidence["proof_environment"]["manifest_sha256"],
                *scope["assumptions"], *scope["validation_assumptions"],
            }
            require(not dependencies.intersection(trust.withdrawn | trust.advisories),
                    "RESOLVED_FEM_USE_DEPENDENCY_WITHDRAWN_OR_ADVISED")
            gates.append(gate("method", "SATISFIED", "CURRENT_METHOD_PROFILE",
                              binding=active.binding.identity, method_scope=selected_method))
            empirical = evaluate_acquisition_gate(
                selection["criterion"], registered_id=selection["registered_id"],
                claim=subject["model_target"], scope=subject["identity"], adoption=selection["adoption"],
                review=selection["review"], attachments=selection["attachments"],
                trust=trust, now=now, max_age=adapter._max_age,
            )
            target = empirical.get("target")
            if target is not None:
                require(empirical["frame_definition"] == scope["reference_frame"]
                        and tuple(target["unit"]) == exponents(scope["output_type"]["dimension"], budget),
                        "RESOLVED_FEM_USE_EMPIRICAL_FRAME_OR_DIMENSION")
            current, current_trust, _ = PublicAdmissionAdapter._current_admission(adapter, activation)
            require(current.lifecycle == active.lifecycle, "RESOLVED_FEM_USE_METHOD_CHANGED")
            require(current_trust.identity() == selected_trust, "RESOLVED_FEM_USE_TRUST_SCOPE")
            gates.append({**empirical, "id": "acquisition"})
        except VerificationError as error:
            state = "STALE" if error.code in _STALE_ACTIVATION else "INADMISSIBLE"
            gates.append(gate("intended-use-binding", state, error.code))

    gates.extend((
        gate("model-correspondence", "UNRESOLVED", "Original model-to-FEM correspondence needs independent proof"),
        gate("sampling-and-custody", "UNRESOLVED", "Acquired-law conformance and held-out custody need independent evidence"),
    ))
    return {**result, "decision": decision(gates), "gates": gates}
