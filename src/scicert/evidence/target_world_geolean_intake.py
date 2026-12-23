"""Authenticate a conditional target and world proof for the selected original context."""

import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .geolean_handoff_common import LIMITS, fields, original_reader
from .geolean_publication_return import SIGNATURE_ROLES, attestation_statement, review_published_proof
from .target_world_publication import assemble_target_world_proof_inputs
from .workload_measurement import _digest


_FORMAT = "scicert-w38-target-world-geolean"
_CODE = "W38_TARGET_WORLD_GEOLEAN"
SELECTION = _FORMAT + "-selection/1"
HANDOFF = _FORMAT + "-handoff/1"
IMPORTS = _FORMAT + "-imports/1"
INTAKE = _FORMAT + "-intake/1"
PREFIX = "release/w38-target-world-return/"
SELECTION_PATH = PREFIX + "selection.json"
METHOD_MODULES = (
    "GeoLean.Scientific.VariationalObservedTarget", "GeoLean.Scientific.VariationalTargetSource",
    "GeoLean.General.ScientificTypes", "GeoLean.General.ScientificTypeSource",
    "GeoLean.Scientific.VariationalTransport",
)
_ROOTS = ("publication_sha256", "proof_environment_sha256", *SIGNATURE_ROLES)
_SCOPE = (
    "candidate", "trust_snapshot", "target_world_selection_sha256", "context", "target_binding", "records",
    "functional", "output_unit", "world_authority", "request_assumptions", "remaining_premises",
    "host_preparation_sha256", "statement_sha256", "statements", "required_theorems",
)


def return_scope(publication, revision, environment_pin):
    return {
        "publication_sha256": raw_digest(canonical(publication, LIMITS)), "geolean_revision": revision,
        "proof_environment_sha256": environment_pin, **{role: publication[role] for role in _SCOPE},
    }


def return_statement(handoff_pin, publication_pin, *, origin_attestation_sha256=None):
    return attestation_statement(
        _FORMAT, handoff_pin, publication_pin, origin_attestation_sha256=origin_attestation_sha256,
    )


def review_target_world_return(artifacts, *, adopted_digest, selection_digest, candidate, trust, now, max_age):
    """Rebuild the exact selected publication and verify its signed GeoLean replay."""
    raw = artifacts.get(SELECTION_PATH)
    require(_digest(adopted_digest) and type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes
            and raw_digest(raw) == adopted_digest, _CODE + "_SELECTION_PIN")
    selection = fields(decode(raw, LIMITS), ("format", "geolean_revision", *_ROOTS), _CODE + "_SELECTION")
    revision = selection["geolean_revision"]
    require(selection["format"] == SELECTION and raw == canonical(selection, LIMITS)
            and type(revision) is str and re.fullmatch(r"[0-9a-f]{40}", revision), _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    roots = (adopted_digest, trust.identity(), *(selection[role] for role in _ROOTS))
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots) and blocked.isdisjoint(roots), _CODE + "_ROOTS")
    consumed = {SELECTION_PATH}

    def take(pin):
        path = PREFIX + "objects/" + pin.removeprefix("sha256:")
        data = artifacts[path]
        consumed.add(path)
        return data

    read = original_reader(take, blocked, prefix=_CODE)
    publication, contents = assemble_target_world_proof_inputs(
        artifacts, adopted_digest=selection_digest, candidate=candidate, trust=trust, now=now, max_age=max_age,
    )
    require(read(selection["publication_sha256"], LIMITS.bytes) == canonical(publication, LIMITS)
            and set(roots).isdisjoint(contents), _CODE + "_PUBLICATION")
    scope = return_scope(publication, revision, selection["proof_environment_sha256"])
    checked = review_published_proof(
        selection, publication, contents, scope=scope, roots=roots, read=read, trust=trust, now=now, max_age=max_age,
        method_modules=METHOD_MODULES, wire_format=_FORMAT, prefix=_CODE,
    )
    require({path for path in artifacts if path.startswith(PREFIX)} == consumed, _CODE + "_CLOSURE")
    return {
        "format": INTAKE, "status": "EXTERNAL_CONDITIONAL_TARGET_WORLD_RESULT_AUTHENTICATED",
        "task_id": publication["formal_intake"], "producer_task": publication["producer"],
        "selection_sha256": adopted_digest, "scope": scope, **checked,
        "model_existence_established": False, "world_nonemptiness_established": False,
        "empirical_applicability_established": False,
    }, tuple(sorted(consumed))
