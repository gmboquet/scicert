"""Check and replay the exact DF01 conjunction through the owned kernel."""

from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import raw_digest
from scicert.core.errors import require
from scicert.core.language_types import check_formal_evidence, claim_target_type
from scicert.core.lean_source import byte_source, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.numerics.rational import rational

from . import compiler
from .df01_study import FORMAT as PREPARATION, _requested_statement, prepare_study


FORMAT = "scicert-df01-mathematical-certificate/1"
METHOD = "SciCert.Language.V1.RelativityClaim"
NAMESPACE = "SciCertDF01"
AUDITS = [f"{NAMESPACE}.{name}" for name in ("source_bytes", "provider_bytes", "statement", "conclusion")]


def _rational_term(text):
    value = rational(text, 256)
    return f"(({value.numerator} : ℚ) / {value.denominator})"


def _proof(source, provider, proposition):
    terms = ", ".join(_rational_term(atom[side]) for atom in proposition["operands"] for side in ("left", "right"))
    audits = "".join(f"#print axioms {name}\n" for name in AUDITS)
    return f"""import {METHOD}
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace {NAMESPACE}
open {METHOD}
def sourceOriginal : List UInt8 := {byte_source(source)}
def providerOriginal : List UInt8 := {byte_source(provider)}
def requested : Statement := ⟨{terms}⟩
theorem source_bytes : sourceText.toUTF8.data.toList = sourceOriginal :=
  {kernel_decision("sourceText.toUTF8.data.toList = sourceOriginal", "DF01_KERNEL_SOURCE")}
theorem provider_bytes : providerText.toUTF8.data.toList = providerOriginal :=
  {kernel_decision("providerText.toUTF8.data.toList = providerOriginal", "DF01_KERNEL_PROVIDER")}
theorem statement : selectedStatement = requested :=
  {kernel_decision("selectedStatement = requested", "DF01_KERNEL_STATEMENT")}
theorem conclusion : Checked sourceOriginal providerOriginal requested := by
  refine ⟨source_bytes, provider_bytes, statement, ?_⟩
  rw [← statement]
  exact selected_pair_sound
{audits}end {NAMESPACE}
"""


def _study_evidence(preparation, preparation_sha256=None):
    evidence = {
        "source": preparation["source"], "request_sha256": preparation["request_sha256"],
        "study": preparation["study"], "statement": preparation["statement"],
        "compiled_identity": preparation["compilation"]["identity"],
        "execution_identity": preparation["execution"]["identity"],
        "theorem": AUDITS[-1],
    }
    if preparation_sha256 is not None:
        evidence["preparation_sha256"] = preparation_sha256
    return evidence


def certify_study(source, provider, module_lock, request, *, provider_sha256, module_lock_sha256,
                  approved_request_sha256, originals, installation, proof_source, retained=None,
                  preparation_original=None, approved_preparation_sha256=None, budget=None):
    selected_preparation = None
    if preparation_original is not None or approved_preparation_sha256 is not None:
        require(type(preparation_original) is bytes and 0 < len(preparation_original) <= compiler.MAX_WIRE_BYTES
                and raw_digest(preparation_original) == approved_preparation_sha256, "DF01_STUDY_PREPARATION_PIN")
        selected_preparation = compiler.decode_json(preparation_original)
        require(type(selected_preparation) is dict and selected_preparation.get("format") == PREPARATION,
                "DF01_STUDY_PREPARATION_FORMAT")

    preparation = prepare_study(
        source, provider, module_lock, request, provider_sha256=provider_sha256, module_lock_sha256=module_lock_sha256,
        approved_request_sha256=approved_request_sha256, originals=originals,
    )
    statement = preparation["statement"]
    if selected_preparation is not None:
        require(compiler.canonical(selected_preparation) == compiler.canonical(preparation),
                "DF01_STUDY_PREPARATION_MISMATCH")
    evidence = _study_evidence(preparation, approved_preparation_sha256)

    generated = _proof(source, provider, statement["proposition"])
    generated_sha256 = raw_digest(generated.encode("utf-8"))
    if retained is not None:
        require(type(retained) is dict and retained.get("format") == FORMAT
                and retained.get("evidence") == evidence and type(retained.get("verification")) is dict
                and retained["verification"].get("proof_source_sha256") == generated_sha256,
                "DF01_STUDY_REPLAY_MISMATCH")
    verification = check_owned_source(
        installation, [METHOD], [METHOD + ".selected_pair_sound"], AUDITS, generated, proof_source,
        budget if budget is not None else Budget(Limits(seconds=300)), helpers=(
            Path(__file__), Path(__file__).with_name("df01_study.py"), Path(__file__).with_name("df01_admission.py"),
            Path(__file__).with_name("compiler.py"),
        ),
    )
    require(verification["accepted"] is True and verification["kernel_checked"] is True
            and verification["proof_source_sha256"] == generated_sha256, "DF01_STUDY_CHECKED_CERTIFICATE")
    proposition, assumptions, selected = compiler.decode_type_arguments([
        statement["type"], statement["assumptions"], statement["evidence_type"],
    ])
    target = claim_target_type(proposition, assumptions)
    checked = check_formal_evidence(target, selected)
    return {
        "format": FORMAT, "status": "CHECKED", "evidence": evidence,
        "checked_evidence": {
            "type": checked.export(), "binding": "invariance.evidence",
            "proof_object_sha256": verification["proof_object_sha256"], "status": "BOUND_CHECKED_CERTIFICATE",
        },
        "verification": verification,
        "authority": {
            "mathematical_proof_established": True, "verified_compilation_established": False,
            "physical_qualification_established": False, "intended_use_approved": False,
        },
    }


def explain_record(record):
    """Describe the retained statement, its authority and original source position."""
    certificate = record.get("format") == FORMAT
    evidence = record.get("evidence") if certificate else record
    require(type(evidence) is dict and type(evidence.get("statement")) is dict
            and type(evidence.get("study")) is dict and type(evidence.get("source")) is dict, "DF01_STUDY_RECORD")
    statement = evidence["statement"]
    target = _requested_statement(statement.get("proposition"))
    span = statement.get("source_span")
    require(type(span) is dict and all(type(span.get(key)) is int for key in ("line", "column"))
            and record.get("status") == ("CHECKED" if certificate else "OPEN"), "DF01_STUDY_RECORD")
    equal, less = target["operands"]
    lines = [
        f"Recorded relativity certificate {record['status']}" if certificate else "Recorded relativity preparation OPEN",
        f"Claim invariance at line {span['line']}, column {span['column']}",
        f"Statement {equal['left']} = {equal['right']} and {less['left']} < {less['right']}",
        f"Original source {evidence['source'].get('source_sha256')}",
    ]
    if evidence.get("preparation_sha256") is not None:
        lines.append(f"Selected original preparation {evidence['preparation_sha256']}")
    lines.extend((
        f"Intended use {evidence['study'].get('intended_use')}",
        "Scope: exact rational flat-spacetime coordinates for the selected pair.",
        "Formal assumption set: empty. Physical qualification and intended-use approval remain open.",
    ))
    return "\n".join(lines)
