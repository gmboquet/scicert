"""Authenticate the native return for an exact W40 origin-independent profile proof."""

from dataclasses import dataclass
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, MAX_AXIOM_LOG_BYTES, authenticate, fields, original_reader
from .independent_profile_deployment import SELECTION_PATH as DEPLOYMENT_SELECTION_PATH
from .profile_admission_publication import AUDITED_DECLARATIONS, _assemble_reopened_publication
from .spatial_transfer_geolean_intake import _COMMAND, _environment, _imports, _review_audits
from .workload_measurement import _digest


_FORMAT = "scicert-w40-profile-admission-geolean"
_CODE = "W40_PROFILE_ADMISSION_GEOLEAN"
SELECTION = _FORMAT + "-selection/1"
HANDOFF = _FORMAT + "-handoff/1"
IMPORTS = _FORMAT + "-imports/1"
INTAKE = _FORMAT + "-intake/1"
METHOD = "GeoLean.General.AuthorityEffects"
PREFIX = "release/w40-profile-admission-return/"
SELECTION_PATH = PREFIX + "selection.json"
_ATTESTATIONS = ("handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256")
_ROOTS = ("publication_sha256", "proof_environment_sha256", *_ATTESTATIONS)
_PROOF_FILES = ("compiler_sha256", "proof_object_sha256", "import_inventory_sha256", "axiom_log_sha256")


@dataclass(frozen=True, slots=True)
class ProfileAdmissionApproval:
    deployment_sha256: str
    formal_return_sha256: str


def return_scope(publication, revision, environment_pin):
    """Bind the native observation to the proposed statement, both requests and host premise."""
    return {
        "candidate": publication["candidate"], "geolean_revision": revision, "proof_environment_sha256": environment_pin,
        "publication_sha256": raw_digest(canonical(publication, LIMITS)),
        "deployment_selection_sha256": publication["selection_sha256"],
        "host_preparation_sha256": publication["host_preparation_sha256"],
        "request_originals": publication["request_originals"], "statement_sha256": publication["statement_sha256"],
        "proof_declaration": publication["proof_declaration"], "required_theorems": publication["required_theorems"],
        "remaining_premises": ["The host authenticates the current original profile approval."],
    }


def return_statement(handoff_pin, publication_pin, *, origin_attestation_sha256=None):
    """Form a detached origin statement or review of the exact disclosure and kernel result."""
    body = {"format": _FORMAT + "-origin/1", "handoff_sha256": handoff_pin, "publication_sha256": publication_pin}
    if origin_attestation_sha256 is not None:
        body.update(format=_FORMAT + "-review/1", origin_attestation_sha256=origin_attestation_sha256,
                    decision="APPROVE_EXACT_PROFILE_DISCLOSURE_AND_NATIVE_RESULT")
    return body


def _review_proof(proof, publication, contents, environment_pin, read, blocked, occupied):
    code = _CODE + "_PROOF"
    require(proof["command"] == _COMMAND and type(proof["exit_code"]) is int and proof["exit_code"] == 0,
            code)
    for role in ("proof_source_sha256", "statement_sha256"):
        pin = publication[role]
        require(proof[role] == pin and read(pin, LIMITS.bytes) == contents[pin], code, role)
    environment, compiler_pin = _environment(environment_pin, read, blocked, prefix=_CODE)
    require(compiler_pin == proof["compiler_sha256"], _CODE + "_COMPILER")
    imports_raw = read(proof["import_inventory_sha256"], LIMITS.bytes)
    import_count = _imports(imports_raw, METHOD, environment, environment_pin, blocked | occupied,
                            imports_format=IMPORTS, prefix=_CODE)
    modules = decode(imports_raw, LIMITS)["modules"]
    for module, entry in modules.items():
        require(len(read(entry["sha256"], entry["bytes"])) == entry["bytes"], _CODE + "_IMPORTS", module)
    source = environment["inventory"].get("project/lean/GeoLean/General/AuthorityEffects.lean", {})
    require(source.get("type") == "file" and source["bytes"] > 0
            and source["sha256"] not in occupied
            and len(read(source["sha256"], source["bytes"])) == source["bytes"], _CODE + "_IMPORTS", METHOD)
    read(proof["proof_object_sha256"])
    audited = _review_audits(read(proof["axiom_log_sha256"], MAX_AXIOM_LOG_BYTES), AUDITED_DECLARATIONS,
                             scope=publication["formal_intake"], prefix=_CODE)
    return {"compiler_version": environment["compiler"]["version"], "import_count": import_count,
            "authority_effects_source_sha256": source["sha256"], "named_axiom_audits": audited}


def review_profile_admission_return(artifacts, observed, deployment_roots, *, adopted_digest, trust, now, max_age):
    """Rebuild the selected proof inputs from the live deployment and authenticate a checked return."""
    require(_digest(adopted_digest), _CODE + "_SELECTION_PIN")
    selected = artifacts.get(SELECTION_PATH)
    require(type(selected) is bytes and 0 < len(selected) <= LIMITS.bytes
            and raw_digest(selected) == adopted_digest, _CODE + "_SELECTION_PIN")
    selection = fields(decode(selected, LIMITS), ("format", "geolean_revision", *_ROOTS), _CODE + "_SELECTION")
    revision = selection["geolean_revision"]
    require(selection["format"] == SELECTION and canonical(selection, LIMITS) == selected
            and type(revision) is str and re.fullmatch(r"[0-9a-f]{40}", revision), _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    roots = (adopted_digest, trust.identity(), *(selection[key] for key in _ROOTS))
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots) and blocked.isdisjoint(roots),
            _CODE + "_ROOTS")
    consumed = {SELECTION_PATH}

    def original(pin):
        path = PREFIX + "objects/" + pin.removeprefix("sha256:")
        raw = artifacts[path]
        consumed.add(path)
        return raw

    read = original_reader(original, blocked, prefix=_CODE)
    publication_pin, environment_pin = (selection[role] for role in _ROOTS[:2])
    publication_raw = read(publication_pin, LIMITS.bytes)
    publication = decode(publication_raw, LIMITS)
    require(type(publication) is dict, _CODE + "_PUBLICATION")
    published_at, publication_age = publication.get("evaluation_time"), publication.get("max_age")
    require(trust.fresh(published_at, publication_age) and published_at <= now, _CODE + "_PUBLICATION")
    expected, contents = _assemble_reopened_publication(
        artifacts, observed, deployment_roots, trust=trust, now=published_at, max_age=publication_age,
    )
    require(publication_raw == canonical(expected, LIMITS) and set(roots).isdisjoint(contents),
            _CODE + "_PUBLICATION")
    scope = return_scope(expected, revision, environment_pin)
    handoff_pin, origin_pin, review_pin = (selection[key] for key in _ATTESTATIONS)
    handoff_raw = read(handoff_pin, LIMITS.bytes)
    handoff = fields(decode(handoff_raw, LIMITS),
                     ("format", "task_id", "scope", "origin_issuer", "review_issuer", "proof"), _CODE + "_HANDOFF")
    require(handoff["format"] == HANDOFF and handoff["task_id"] == expected["producer"]
            and handoff["scope"] == scope and handoff_raw == canonical(handoff, LIMITS), _CODE + "_HANDOFF")
    issuers = trust.issuers
    author, reviewer = handoff["origin_issuer"], handoff["review_issuer"]
    require(all(type(name) is str and name in issuers for name in (author, reviewer)), _CODE + "_ISSUERS")
    deployment_producer = decode(artifacts[DEPLOYMENT_SELECTION_PATH], LIMITS)["producer"]
    require_independent_reviewer(issuers, reviewer, author, deployment_producer)
    proof = fields(handoff["proof"], ("command", "exit_code", "started_at", "finished_at",
                                      "proof_source_sha256", "statement_sha256", *_PROOF_FILES), _CODE + "_PROOF")
    proof_pins = tuple(proof[role] for role in _PROOF_FILES)
    occupied = set(roots) | contents.keys()
    require(all(map(_digest, proof_pins)) and len(set(proof_pins)) == len(proof_pins)
            and (blocked | occupied).isdisjoint(proof_pins), _CODE + "_PROOF_ROOTS")
    occupied.update(proof_pins)
    options = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE)
    originated, origin = authenticate(origin_pin, return_statement(handoff_pin, publication_pin),
                                       signer=author, purpose="origin", **options)
    reviewed, review = authenticate(review_pin, return_statement(handoff_pin, publication_pin,
                                                                  origin_attestation_sha256=origin_pin),
                                     signer=reviewer, purpose="review", **options)
    start, finish = (proof[role] for role in ("started_at", "finished_at"))
    require(type(start) is type(finish) is int and published_at <= start <= finish <= originated <= reviewed <= now,
            _CODE + "_CHRONOLOGY")
    measurements = _review_proof(proof, expected, contents, environment_pin, read, blocked, occupied)
    require({path for path in artifacts if path.startswith(PREFIX)} == consumed, _CODE + "_CLOSURE")
    return {
        "format": INTAKE, "status": "EXTERNAL_PROFILE_ADMISSION_KERNEL_RESULT_AUTHENTICATED",
        "task_id": expected["formal_intake"], "producer_task": expected["producer"], "scope": scope,
        "selection_sha256": adopted_digest, "handoff_sha256": handoff_pin, "trust_snapshot_sha256": trust.identity(),
        "proof": {**proof, **measurements}, "local_kernel_replay_established": False,
        "origin": {"issuer": author, "attested_at": originated, **origin},
        "review": {"issuer": reviewer, "attested_at": reviewed, **review},
    }, tuple(sorted(consumed))
