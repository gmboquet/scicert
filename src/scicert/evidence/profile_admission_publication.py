"""Publish the selected W40 profile-admission originals and conditional GeoLean goal."""

import json

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from .geolean_handoff_common import LIMITS
from .independent_profile_deployment import PREFIX, SELECTION_PATH, revalidate_independent_deployment
from .profile_admission_intake import CONTRACT_ROLES, INTAKE, THEOREMS
from .published_originals import write_publication


FORMAT = "scicert-w40-profile-admission-proof-inputs/1"
MANIFEST = "w40-profile-admission-proof-inputs.json"
DECLARATION = "GeoLean.SciCertProfileAdmission.selected_originals_admit_both_origins"
PROOF_FILE = "SelectedProfileAdmission.lean"
AUDITED_DECLARATIONS = (*THEOREMS, DECLARATION)
_STATEMENT = """theorem selected_originals_admit_both_origins (authenticate : ProfileApproval → Bool) :
    ((ProfileAdmission.check authenticate selectedVerifier selectedIndependent selectedApproval).isSome = true ∧
      (ProfileAdmission.check authenticate selectedVerifier selectedBuiltIn selectedApproval).isSome = true) ↔
      authenticate selectedApproval = true"""
_CODE = "W40_PROFILE_ADMISSION_PUBLICATION"


def _source_index(reference):
    return f'⟨"{reference["sha256"]}", {reference["bytes"]}⟩'


def _proof_source(preparations, preparation_sha256):
    application = preparations["independent"]["application"]
    approval = preparations["independent"]["approval"]
    contract = application["contract"]
    require(application["producer"] != approval["reviewer"], _CODE + "_REVIEWER")
    contract_fields = "\n".join(f"  {role} := {_source_index(contract[role])}" for role in CONTRACT_ROLES)
    audits = "\n".join(f"#print axioms {name}" for name in AUDITED_DECLARATIONS)
    return f'''import GeoLean.General.AuthorityEffects

namespace GeoLean.SciCertProfileAdmission

open GeoLean.General

-- Exact host preparation {preparation_sha256}
private def selectedContract : ProfileContract where
  name := {json.dumps(contract["name"])}
  version := {json.dumps(contract["version"])}
{contract_fields}

private def selectedVerifier : SourceIndex := {_source_index(approval["verifier"])}

private def selectedIndependent : ProfileApplication :=
  ⟨.independent, {_source_index(application["producer"])}, selectedContract⟩

private def selectedBuiltIn : ProfileApplication :=
  {{selectedIndependent with origin := .builtIn}}

private def selectedApproval : ProfileApproval :=
  ⟨{_source_index(approval["record"])}, {_source_index(approval["reviewer"])},
    selectedVerifier, selectedContract⟩

{_STATEMENT} := by
  constructor
  · intro admitted
    exact (ProfileAdmission.check_accepts.mp admitted.1).2.2.2
  · intro authenticated
    have independent :
        (ProfileAdmission.check authenticate selectedVerifier selectedIndependent selectedApproval).isSome = true :=
      ProfileAdmission.check_accepts.mpr ⟨rfl, rfl, by decide, authenticated⟩
    have same : (ProfileAdmission.check authenticate selectedVerifier selectedIndependent selectedApproval).isSome =
        (ProfileAdmission.check authenticate selectedVerifier selectedBuiltIn selectedApproval).isSome :=
      ProfileAdmission.check_preserves_origin authenticate selectedVerifier selectedIndependent selectedApproval .builtIn
    exact ⟨independent, same.symm.trans independent⟩

{audits}

end GeoLean.SciCertProfileAdmission
'''.encode("utf-8")


def assemble_profile_admission_proof_inputs(artifacts, *, adopted_digest, candidate, trust, now, max_age):
    """Reopen the installed deployment and derive its original, still-unchecked obligation."""
    selected = {path: raw for path, raw in artifacts.items() if path.startswith(PREFIX)}
    observed, roots = revalidate_independent_deployment(
        selected, adopted_digest=adopted_digest, candidate=candidate, trust=trust, now=now, max_age=max_age,
    )
    return _assemble_reopened_publication(selected, observed, roots, trust=trust, now=now, max_age=max_age)


def _assemble_reopened_publication(artifacts, observed, roots, *, trust, now, max_age):
    """Project an exact host-verified deployment into the deterministic proof publication."""
    require(observed["review"]["issued_at"] <= now, _CODE + "_CHRONOLOGY")
    preparations = observed["profile_admission"]
    require(preparations is not None, _CODE + "_PROOF_INPUTS")
    adopted_digest = observed["selection_sha256"]
    preparation = canonical(observed, LIMITS)
    preparation_pin = raw_digest(preparation)
    generated = _proof_source(preparations, preparation_pin)
    statement = _STATEMENT.encode("utf-8")
    originals = {path: raw_digest(artifacts[path]) for path in roots}
    require(originals[SELECTION_PATH] == adopted_digest, _CODE + "_SELECTION")
    proof_pin, statement_pin = raw_digest(generated), raw_digest(statement)
    require({preparation_pin, proof_pin, statement_pin}.isdisjoint(trust.withdrawn | trust.advisories),
            _CODE + "_RESTRICTED")
    contents = {pin: artifacts[path] for path, pin in originals.items()}
    contents.update({preparation_pin: preparation, proof_pin: generated, statement_pin: statement})
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "bytes": len(raw), "sha256": pin}
             for pin, raw in contents.items()}
    requests = {origin: prepared["request_sha256"] for origin, prepared in preparations.items()}
    manifest = {
        "format": FORMAT, "status": "OPEN", "candidate": observed["candidate"],
        "formal_intake": INTAKE, "producer": "GL-W40-A01-HANDOFF", "required_theorems": list(THEOREMS),
        "selection_sha256": adopted_digest, "trust_snapshot": trust.identity(), "evaluation_time": now,
        "max_age": max_age, "deployment_originals": originals, "request_originals": requests,
        "host_preparation_sha256": preparation_pin, "proof_source_sha256": proof_pin, "statement_sha256": statement_pin,
        "proof_file": PROOF_FILE, "proof_declaration": DECLARATION, "files": files, "kernel_checked": False,
    }
    return manifest, contents


def publish_profile_admission_proof_inputs(artifacts, *, output, **options):
    """Write an immutable package for the independent GeoLean producer."""
    manifest, contents = assemble_profile_admission_proof_inputs(artifacts, **options)
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), contents, manifest["files"])
    return manifest
