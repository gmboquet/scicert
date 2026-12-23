"""Authenticate a GeoLean charge-preservation return for the original W49 reports."""

import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import require_independent_reviewer
from .checkpoint_charge_publication import DECLARATION, assemble_checkpoint_charge_proof_inputs
from .geolean_handoff_common import LIMITS, MAX_AXIOM_LOG_BYTES, authenticate, fields, original_reader
from .spatial_transfer_geolean_intake import _COMMAND, _environment, _imports, _review_audits
from .workload_measurement import _digest


_FORMAT = "scicert-w49-checkpoint-charge-geolean"
_CODE = "W49_CHECKPOINT_CHARGE_GEOLEAN"
SELECTION = _FORMAT + "-selection/1"
HANDOFF = _FORMAT + "-handoff/1"
IMPORTS = _FORMAT + "-imports/1"
INTAKE = _FORMAT + "-intake/1"
OWNED_SELECTION = _FORMAT + "-selection/2"
OWNED_HANDOFF = _FORMAT + "-handoff/2"
OWNED_IMPORTS = _FORMAT + "-imports/2"
OWNED_INTAKE = _FORMAT + "-intake/2"
OWNED_PREPARATION = "geolean-w49-checkpoint-charge-preparation/1"
PRODUCER_TASK = "GL-W49-A04-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-W49-A04"
METHOD = "GeoLean.RecordedRun"
_CHECKER = "GeoLean.Statistics.CheckpointCampaignSource"
OWNED_METHOD = "GeoLean.Statistics.CheckpointChargePublication"
_PARSER = "GeoLean.Language.V1.Parser"
OWNED_DECLARATIONS = (
    "GeoLean.SciCertCheckpointCharge.selected_originals",
    "GeoLean.SciCertCheckpointCharge.exact_original_charge_projection",
    DECLARATION,
)
_ATTESTATIONS = ("handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256")
_ROOTS = ("publication_sha256", "checkpoint_selection_sha256", "proof_environment_sha256", *_ATTESTATIONS)
_PROOF_FILES = ("compiler_sha256", "proof_object_sha256", "import_inventory_sha256", "axiom_log_sha256")
_OWNED_ROOTS = ("owned_preparation_sha256", "owned_proof_source_sha256")


def return_statement(handoff_sha256, publication_sha256, *, origin_attestation_sha256=None):
    """Form the detached native origin statement or independent review statement."""
    body = {"format": _FORMAT + ("-origin/1" if origin_attestation_sha256 is None else "-review/1"),
            "handoff_sha256": handoff_sha256, "publication_sha256": publication_sha256}
    if origin_attestation_sha256 is not None:
        body["origin_attestation_sha256"] = origin_attestation_sha256
    return body


def _formal_artifacts(proof, environment_pin, read, blocked, occupied, *, owned):
    environment, compiler_pin = _environment(environment_pin, read, blocked, prefix=_CODE)
    require(compiler_pin == proof["compiler_sha256"], _CODE + "_COMPILER")
    imports_raw = read(proof["import_inventory_sha256"], LIMITS.bytes)
    method = OWNED_METHOD if owned else METHOD
    required = (METHOD, _CHECKER, OWNED_METHOD, _PARSER) if owned else (METHOD, _CHECKER)
    count = _imports(imports_raw, method, environment, environment_pin, blocked | occupied,
                     imports_format=OWNED_IMPORTS if owned else IMPORTS, prefix=_CODE)
    modules = decode(imports_raw, LIMITS)["modules"]
    require(set(required) <= modules.keys(), _CODE + "_IMPORTS")
    for module, entry in modules.items():
        require(len(read(entry["sha256"], entry["bytes"])) == entry["bytes"], _CODE + "_IMPORTS", module)
    sources = {}
    for module in required:
        path = "project/lean/" + module.replace(".", "/") + ".lean"
        source = environment["inventory"].get(path, {})
        require(source.get("type") == "file" and source["sha256"] not in occupied and source["bytes"] > 0
                and len(read(source["sha256"], source["bytes"])) == source["bytes"], _CODE + "_IMPORTS", module)
        sources[module] = source["sha256"]
    read(proof["proof_object_sha256"])
    declarations = OWNED_DECLARATIONS if owned else (DECLARATION,)
    audits = _review_audits(read(proof["axiom_log_sha256"], MAX_AXIOM_LOG_BYTES), declarations,
                           scope=INTAKE_TASK, prefix=_CODE)
    return {"compiler_version": environment["compiler"]["version"], "import_count": count,
            "method_sources": sources, "named_axiom_audits": audits}


def _owned_preparation(selection, publication, prepared, contents, read):
    source_pin = selection["owned_proof_source_sha256"]
    read(source_pin, LIMITS.bytes)
    roles = publication["roles"]
    registry = decode(contents[roles["issued_capture"]], LIMITS)["registry"]
    expected = {
        "format": OWNED_PREPARATION, "status": "OWNED_PROOF_SOURCE_PREPARED", "scope": publication["scope"],
        "producer": PRODUCER_TASK, "formal_intake": INTAKE_TASK, "required_theorem": publication["required_theorem"],
        "method": OWNED_METHOD, "native_claims": list(OWNED_DECLARATIONS),
        "publication_sha256": selection["publication_sha256"], "selection_sha256": selection["checkpoint_selection_sha256"],
        "candidate": publication["candidate"], "wire_limits": publication["wire_limits"], "publication_roles": roles,
        "published_proof_source_sha256": roles["proof_source"], "owned_proof_source_sha256": source_pin,
        "risk_registry": registry,
        **{key: prepared[key] for key in (
            "risk_journal_head", "trust_snapshot_sha256", "reports", "ordered_reservations", "charged_risk",
            "conditional_family_limit", "remaining_premises", "kernel_checked",
            "global_hidden_study_completeness", "promotion_authorized",
        )},
    }
    require(read(selection["owned_preparation_sha256"], LIMITS.bytes) == canonical(expected, LIMITS),
            _CODE + "_OWNED_PREPARATION")
    return {"proof_declarations": list(OWNED_DECLARATIONS), "published_proof_source_sha256": roles["proof_source"],
            **{name: selection[name] for name in _OWNED_ROOTS}}


def review_checkpoint_charge_return(
    selection_raw, *, adopted_digest, expected_candidate, original, checkpoint_originals,
    risk_registry, promotion_gates, trust, now, max_age, budget=None,
):
    """Reopen the selected histories and verify the signed return for their exact publication."""
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age) and callable(original), _CODE + "_TRUST")
    require(type(selection_raw) is bytes and _digest(adopted_digest)
            and raw_digest(selection_raw) == adopted_digest, _CODE + "_SELECTION_PIN")
    decoded = decode(selection_raw, LIMITS)
    owned = type(decoded) is dict and decoded.get("format") == OWNED_SELECTION
    root_fields = (*_ROOTS, *_OWNED_ROOTS) if owned else _ROOTS
    selection = fields(decoded, ("format", "geolean_revision", *root_fields), _CODE + "_SELECTION")
    revision = selection["geolean_revision"]
    require(selection["format"] == (OWNED_SELECTION if owned else SELECTION)
            and selection_raw == canonical(selection, LIMITS)
            and type(revision) is str and re.fullmatch(r"[0-9a-f]{40}", revision), _CODE + "_SELECTION")
    trust_pin, blocked = trust.identity(), trust.withdrawn | trust.advisories
    roots = (adopted_digest, trust_pin, *(selection[key] for key in root_fields))
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots) and blocked.isdisjoint(roots),
            _CODE + "_SELECTION_ROOTS")
    read = original_reader(original, blocked, prefix=_CODE)
    publication_pin = selection["publication_sha256"]
    checkpoint_pin = selection["checkpoint_selection_sha256"]
    publication, contents = assemble_checkpoint_charge_proof_inputs(
        read(checkpoint_pin), adopted_selection_sha256=checkpoint_pin, expected_candidate=expected_candidate,
        originals=checkpoint_originals, risk_registry=risk_registry, promotion_gates=promotion_gates,
        trust=trust, now=now, max_age=max_age, budget=budget,
    )
    require(read(publication_pin, LIMITS.bytes) == canonical(publication, LIMITS), _CODE + "_PUBLICATION")
    occupied = set(roots)
    require((occupied - {checkpoint_pin}).isdisjoint(contents), _CODE + "_PUBLICATION_ROLES")
    for pin, raw in contents.items():
        require(read(pin, len(raw)) == raw, _CODE + "_PUBLICATION_ORIGINAL", pin)
    occupied.update(contents)
    prepared = decode(contents[publication["roles"]["host_preparation"]], budget.limits if budget else None)
    environment_pin = selection["proof_environment_sha256"]
    scope = {
        "candidate": publication["candidate"], "geolean_revision": revision,
        "publication_sha256": publication_pin, "checkpoint_selection_sha256": checkpoint_pin,
        "proof_environment_sha256": environment_pin, "proof_declaration": DECLARATION,
        "required_theorem": publication["required_theorem"], "scope": publication["scope"],
    }
    if owned:
        scope.update(_owned_preparation(selection, publication, prepared, contents, read))
    handoff_pin, origin_pin, review_pin = (selection[key] for key in _ATTESTATIONS)
    original_handoff = read(handoff_pin, LIMITS.bytes)
    handoff = fields(decode(original_handoff, LIMITS), ("format", "task_id", "scope", "origin_issuer", "review_issuer", "proof"),
                     _CODE + "_HANDOFF")
    require(handoff["format"] == (OWNED_HANDOFF if owned else HANDOFF) and handoff["task_id"] == PRODUCER_TASK
            and handoff["scope"] == scope and original_handoff == canonical(handoff, LIMITS), _CODE + "_HANDOFF")
    author, reviewer = handoff["origin_issuer"], handoff["review_issuer"]
    issuers = trust.issuers
    require(all(type(name) is str and name in issuers for name in (author, reviewer)), _CODE + "_ISSUERS")
    require_independent_reviewer(issuers, reviewer, author)
    authority = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read,
                     occupied=occupied, prefix=_CODE)
    originated, origin = authenticate(origin_pin, return_statement(handoff_pin, publication_pin),
                                       signer=author, purpose="origin", **authority)
    reviewed, review = authenticate(review_pin, return_statement(
        handoff_pin, publication_pin, origin_attestation_sha256=origin_pin,
    ), signer=reviewer, purpose="review", **authority)
    proof = fields(handoff["proof"], ("command", "exit_code", "started_at", "finished_at",
                                      "proof_source_sha256", *_PROOF_FILES), _CODE + "_PROOF")
    start, finish = (proof[key] for key in ("started_at", "finished_at"))
    source_pin = selection["owned_proof_source_sha256"] if owned else publication["roles"]["proof_source"]
    require(proof["command"] == _COMMAND and type(proof["exit_code"]) is int and proof["exit_code"] == 0
            and proof["proof_source_sha256"] == source_pin
            and type(start) is type(finish) is int and 0 <= start <= finish <= originated <= reviewed,
            _CODE + "_PROOF")
    proof_pins = [proof[key] for key in _PROOF_FILES]
    require(all(map(_digest, proof_pins)) and len(set(proof_pins)) == len(proof_pins)
            and (occupied | blocked).isdisjoint(proof_pins), _CODE + "_PROOF_ROOTS")
    evidence = _formal_artifacts(proof, environment_pin, read, blocked, occupied | set(proof_pins), owned=owned)
    return {
        "format": OWNED_INTAKE if owned else INTAKE,
        "status": "AUTHENTICATED_DECLARED_CHARGE_RETURN", "task_id": INTAKE_TASK,
        "producer_task": PRODUCER_TASK, **scope, "selection_sha256": adopted_digest,
        "handoff_sha256": handoff_pin, "trust_snapshot_sha256": trust_pin,
        "original_roles": publication["roles"], "proof": {**proof, **evidence},
        "origin": {"issuer": author, "attested_at": originated, **origin},
        "review": {"issuer": reviewer, "attested_at": reviewed, **review},
        "ordered_reservations": prepared["ordered_reservations"], "charged_risk": prepared["charged_risk"],
        "reports": prepared["reports"], "external_geolean_replay_authenticated": True,
        "local_kernel_replay_established": False, "global_hidden_study_completeness": False,
        "remaining_premises": prepared["remaining_premises"],
    }
