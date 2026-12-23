"""Persistent lineage of a verified parameter update, excluding unread confirmation data."""
from ..core.codec import raw_digest
from ..core.errors import require
from . import interval_step, routed_selection
from .lineage import _attestation_identities


def _update_parents(draft, protocol, receipt, envelope, raw, trust):
    # The study commits a prospective confirmation roster. Sealed confirmation
    # sources do not become fit inputs merely because their digests were reserved.
    files = {draft[k] for k in ("config", "trainer_artifact", "environment", "reference_harness", "alternate_harness")}
    signer_key = raw_digest(bytes.fromhex(trust.issuers[draft["trainer"]]["public_key"]))
    files.update(protocol.get("measured_study", {}).get("fit_calibration", {}).get("standard_materials", ()))
    return (files | set(protocol["owner_authority_dependencies"]) | _attestation_identities(envelope) |
            {signer_key, receipt["attempt"], receipt["trace"], raw_digest(raw), draft["scientific_protocol"]})


def bind_checkpoint(store, draft, protocol, receipt, envelope, raw, trust):
    """Attach update dependencies to the checkpoint in the signed receipt transaction."""
    parents = _update_parents(draft, protocol, receipt, envelope, raw, trust)
    parents.update(routed_selection.parents(store.connection, draft, receipt["attempt"]))
    require(not parents.intersection(trust.withdrawn | trust.advisories), "TRAINER_INPUT_WITHDRAWN")
    role = "interval_update" if draft["fit_replay"] == interval_step.PROFILE else "calibrated_update"
    store.connection.executemany("INSERT OR IGNORE INTO training_dependencies VALUES ('checkpoint',?,?,?)",
                                 ((receipt["post"], role, item) for item in sorted(parents)))
    require(store.current_training_use("checkpoint", receipt["post"], withdrawn=trust.withdrawn | trust.advisories)["usable"],
            "TRAINER_INPUT_WITHDRAWN")


def check_checkpoint(store, draft, protocol, receipt, envelope, raw, trust):
    """Audit all persistent update dependencies without adding or repairing history."""
    parents = _update_parents(draft, protocol, receipt, envelope, raw, trust)
    parents.update(routed_selection.parents(store.connection, draft, receipt["attempt"]))
    role = "interval_update" if draft["fit_replay"] == interval_step.PROFILE else "calibrated_update"
    saved = {r[0] for r in store.connection.execute("SELECT parent FROM training_dependencies WHERE kind='checkpoint' "
             "AND identity=? AND parent_kind=?", (receipt["post"], role))}
    require(parents <= saved, "INTERVAL_FIT_ANCESTRY" if role == "interval_update" else "CALIBRATED_FIT_ANCESTRY")
    return store.current_training_use("checkpoint", receipt["post"], withdrawn=trust.withdrawn | trust.advisories)["usable"]
