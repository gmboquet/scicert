"""Reopen a closed scalar calculation and replay its owned original root."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.proof_program import elaborate, outcome
from ..core.proof_program_kernel import original_root_proof, replay, require_original_evidence
from .geolean_handoff_common import fields
from .workload_measurement import _digest


def open_measure_program(selection, read, budget, *, code):
    """Read a separate proof request and exactly the attachments its root consumes."""
    selected = fields(selection, ("program", "request", "attachments"), code)
    pins = selected["attachments"]
    require(type(pins) is list, code)
    roots = (selected["program"], selected["request"], *pins)
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots), code)
    packet, request = (read(pin, budget.limits.bytes) for pin in roots[:2])
    attachments = {pin: read(pin, budget.limits.bytes) for pin in pins}
    program = elaborate(packet, request, attachments, budget)
    require(set(pins) == {decode(reference, budget.limits)["sha256"] for reference, _ in program.blobs},
            code + "_ATTACHMENTS")
    return program, attachments


def open_calculation(selection, read, budget, *, code):
    program, attachments = open_measure_program(selection, read, budget, code=code)
    selected_root = program.goal()
    atom = selected_root["claim"]
    require(atom["tag"] == "atom" and atom["profile"] == "measure-eval/v1"
            and not program.effects and not program.validation_assumptions, code)
    result = outcome(program, budget)
    require(result["physical_qualification_established"] is False, code)
    return (program.packet, program.request, attachments), atom["claim"], {
        "originals": dict(selection), "result": result["measurement_calculation"],
        "claim_sha256": raw_digest(canonical(atom, budget.limits)), "root": selected_root["expected"],
        "physical_qualification_established": False,
    }


def replay_calculation(originals, calculation, installation, budget, blocked, *, code):
    packet, request, attachments = originals
    evidence = replay(packet, request, attachments, installation, budget=budget)
    require_original_evidence(evidence, installation=installation, extra_audits=("SciCert.ProofInput.reported_bounds",),
                              code=code)
    proof = original_root_proof(evidence)
    require(proof["source_sha256"] == raw_digest(packet) and proof["request_sha256"] == raw_digest(request)
            and proof["claim_sha256"] == calculation["claim_sha256"] and proof["root"] == calculation["root"]
            and evidence["measurement_calculation"] == calculation["result"]
            and evidence["assumptions"] == evidence["validation_assumptions"] == []
            and blocked.isdisjoint((proof["proof_source_sha256"], proof["proof_object_sha256"])), code)
    return {"binding": proof, "input_audits": evidence["input_audits"]}
