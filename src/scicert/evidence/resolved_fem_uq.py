"""Replay numerical and statistical originals against one resolved quantity."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from ..core.scientific_context import resolved_fem_context_pins, resolved_fem_scope_pins
from ..policy.trust_snapshot import TrustSnapshot
from .geolean_handoff_common import fields, original_reader
from .resolved_uq_binding import _bind_strict_uq, read_selection
from .workload_measurement import _digest


SELECTION = "scicert-resolved-fem-uq-selection/1"
RESULT = "scicert-resolved-fem-uq-result/1"
_CODE = "RESOLVED_FEM_UQ"
_NUMERICAL_ROOTS = ("source", "request", "report")


def _original_roster(pins, code):
    require(type(pins) is list and all(map(_digest, pins)) and pins == sorted(set(pins)), code)
    return set(pins)


def verify_resolved_fem_uq(selection, pin, originals, *, proof_backend, trust, now, max_age, limits=None):
    """Link the separately checked reference and UQ results through the exact adopted procedure."""
    from ..core.general_verifier import _replay_context_ingress, _verify_resolved_fem_in_context

    budget = Budget(limits)
    require(type(selection) is bytes and _digest(pin) and raw_digest(selection) == pin,
            _CODE + "_SELECTION")
    choice = fields(decode(selection, budget.limits), (
        "format", "checker_build", "registry_digest", "declarations", "numerical", "statistical",
    ), _CODE + "_SELECTION")
    require(choice["format"] == SELECTION and selection == canonical(choice, budget.limits),
            _CODE + "_SELECTION")
    installed = build_identity(), registry_identity()
    require(installed == (choice["checker_build"], choice["registry_digest"]), _CODE + "_CHECKER")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    require(isinstance(originals, Mapping), _CODE + "_ORIGINALS")
    code = _CODE + "_ROSTER"
    records = choice["declarations"]
    require(type(records) is list and 0 < len(records) <= budget.limits.objects, code)
    declarations = [fields(record, ("source", "request"), code) for record in records]
    fem = fields(choice["numerical"], (*_NUMERICAL_ROOTS, "attachments"), code)
    uq = fields(choice["statistical"], ("selection", "originals"), code)
    fem_inputs, uq_inputs = _original_roster(fem["attachments"], code), _original_roster(uq["originals"], code)
    roots = [*(digest for record in declarations for digest in record.values()),
             *(fem[role] for role in _NUMERICAL_ROOTS), uq["selection"]]
    require(all(map(_digest, roots)) and len(roots) == len(set(roots)), code)
    root_pins = set(roots)
    require(root_pins.isdisjoint(fem_inputs | uq_inputs), code)
    expected = root_pins | fem_inputs | uq_inputs
    binding = {pin, trust.identity(), *installed}
    require(originals.keys() == expected and binding.isdisjoint(expected), code)
    require(blocked.isdisjoint(expected | binding), _CODE + "_RESTRICTED")
    read = original_reader(originals.__getitem__, blocked, prefix=_CODE)
    uq_choice = read_selection(read(uq["selection"]), uq["selection"], trust=trust, now=now, max_age=max_age,
                               budget=budget)
    coordinate = uq_choice["target_coordinate"]
    require({uq_choice[role] for role in ("source", "request", "procedure", "law_warrant", "error_budget")}
            | set(uq_choice["uq_artifacts"]) | set(uq_choice["failure_events"].values()) <= uq_inputs, code)
    context = _replay_context_ingress(
        [{role: read(digest, budget.limits.bytes) for role, digest in record.items()} for record in declarations],
        proof_backend=proof_backend, budget=budget, expected_context=coordinate["context"],
    )
    fem_source, fem_request, fem_report = (read(fem[role], budget.limits.bytes) for role in _NUMERICAL_ROOTS)
    reference = _verify_resolved_fem_in_context(
        context, fem_source, fem_request, {digest: read(digest) for digest in sorted(fem_inputs)}, coordinate["qoi"],
        proof_backend=proof_backend, expected_request=fem["request"], expected_ingress=coordinate["ingress"],
        expected_target=coordinate["target"], report=fem_report, expected_report=fem["report"], budget=budget,
    )
    fem_binding = reference["correspondence_request"]
    scope = fem_binding["scope"]
    require(tuple(scope[key] for key in ("context", "ingress", "model_target", "qoi_source", "qoi_request"))
            == tuple(coordinate[key] for key in ("context", "ingress", "target", "quantity_source", "quantity_request")),
            _CODE + "_COORDINATE")
    report = fem_binding["realized_report"]
    require(report["status"] == "EXACT_FINITE_RECORD_CHECKED" and report["source"] == fem["report"],
            _CODE + "_NUMERICAL_REPORT")
    numerical = {"scope": fem_binding["scope_identity"], "source": fem["source"], "request": fem["request"],
                 "report": fem["report"], "root": scope["root"], "reference_target": scope["reference_root_target"]}
    conditional = _bind_strict_uq(
        uq_choice, uq["selection"], {digest: read(digest) for digest in sorted(uq_inputs)},
        context, trust=trust, budget=budget, numerical=numerical, proof_backend=proof_backend,
    )

    require(conditional["uq_kernel_checked"] is True, _CODE + "_NATIVE")
    proof = conditional.pop("kernel_evidence")
    proof_pins = {proof["proof_source_sha256"], proof["proof_object_sha256"]}
    reference_pins = {digest for digest in reference["reference_root_proof"].values() if _digest(digest)}
    for evidence in (reference["reference_kernel_evidence"], proof):
        for role in ("method_sources", "helper_sources"):
            reference_pins.update(evidence.get(role, {}).values())
    require(all(map(_digest, proof_pins)) and proof["source_sha256"] == conditional["source_sha256"]
            and proof["request_sha256"] == conditional["request_sha256"]
            and proof["proof_environment"]["manifest_sha256"] == reference["reference_root_proof"]["environment_sha256"]
            and (build_identity(), registry_identity()) == installed, _CODE + "_NATIVE")
    require(blocked.isdisjoint(proof_pins | reference_pins
                               | resolved_fem_context_pins(reference["context_receipt"])
                               | resolved_fem_scope_pins(fem_binding) | set(scope["assumptions"])), _CODE + "_RESTRICTED")
    return {
        "format": RESULT, "status": "OPEN", "selection_sha256": pin, "coordinate": coordinate,
        "numerical_binding": numerical, "numerical_replay": reference,
        "conditional_uq_binding": conditional, "statistical_replay": proof,
        "trust_snapshot_sha256": trust.identity(),
        "same_adopted_coordinate_and_reference_report_replayed": True,
        "reference_problem_correspondence_established": False,
        "composed_formal_root_established": False,
        "physical_qualification_established": False,
    }
