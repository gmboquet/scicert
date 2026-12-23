"""Reconstruct a solver publication, with an optional separately approved replacement."""

from pathlib import Path
from sqlite3 import Error as SqliteError
from tempfile import TemporaryDirectory

from ..core.codec import decode
from ..core.errors import VerificationError, require
from ..core.registry_persistence import PersistentUnifiedAdmissionRegistry
from ..policy.trust_snapshot import TrustSnapshot
from . import _language_readout as common
from . import language_solver_readout_cli as publisher
from .geolean_handoff_common import fields
from .host_originals import HostOriginals, SelectedHostOriginals
from .workload_measurement import _digest


REPLACEMENT_APPROVAL = "scicert-language-solver-replacement-readout-host/1"
_CODE = "LANGUAGE_READOUT_INTAKE"


def _reopen_replacement(replacement, publication, evidence, *, current, historical, now, max_age):
    code = _CODE + "_REPLACEMENT"
    require(type(replacement) in (tuple, list) and len(replacement) == 2
            and isinstance(replacement[0], (str, Path)) and _digest(replacement[1]), code)
    path, pin = Path(replacement[0]), replacement[1]
    limits = common._LIMITS
    trust = TrustSnapshot(current.as_of, current.expires_at, current.issuers,
                          withdrawn=current.withdrawn | historical.withdrawn,
                          advisories=current.advisories | historical.advisories)
    blocked = trust.withdrawn | trust.advisories
    source = HostOriginals(path.parent, diagnostic_prefix=code, total_limit=common._TOTAL_LIMIT,
                           unavailable=blocked)
    approval = fields(decode(source.read({"path": path.name, "sha256": pin}, limit=limits.bytes), limits),
                      ("format", "publication_sha256", "producer", "selection_sha256", "registry", "originals"),
                      code + "_APPROVAL")
    require(approval["format"] == REPLACEMENT_APPROVAL and approval["publication_sha256"] == publication
            and approval["producer"] in ("primary", "replacement"), code + "_APPROVAL")
    registry = fields(approval["registry"], ("snapshot", "store", "head"), code + "_REGISTRY")
    snapshot = fields(registry["snapshot"], ("path", "sha256"), code + "_REGISTRY")
    selection_pin = approval["selection_sha256"]
    references = approval["originals"]
    roots = (pin, snapshot["sha256"], registry["store"], registry["head"])
    require(all(map(_digest, (*roots, selection_pin))) and len(roots) == len(set(roots))
            and type(references) is dict and 0 < len(references) <= 256
            and all(_digest(digest) and type(ref) is dict and ref.keys() == {"path", "sha256"}
                    and ref["sha256"] == digest for digest, ref in references.items())
            and selection_pin in references and set(roots).isdisjoint(references)
            and blocked.isdisjoint({*roots, *references}), code + "_ORIGINALS")
    selection = source.read(references[selection_pin], limit=limits.bytes)
    originals = SelectedHostOriginals(source, references)
    from .language_solver_replacement import review_solver_replacement

    with TemporaryDirectory(prefix="scicert-replacement-readout-") as temporary:
        database = source.database(snapshot, Path(temporary) / "registry.sqlite")
        try:
            admissions = PersistentUnifiedAdmissionRegistry(
                database, store=registry["store"], expected_head=registry["head"], trust=trust,
                now=now, max_age=max_age,
            )
            checked = review_solver_replacement(
                selection, adopted_sha256=selection_pin, originals=originals, registry=admissions,
                trust=trust, now=now, max_age=max_age,
            )
        except SqliteError as error:
            raise VerificationError(code + "_REGISTRY") from error
    producer = approval["producer"]
    arm = checked["producers"][producer]
    require((arm["selection_sha256"], arm["producer_registry_sha256"], arm["support_sha256"])
            == (evidence["readout_selection_sha256"], evidence["producer_registry_sha256"], evidence["support_sha256"]),
            code + "_ARM")
    return {
        "replacement_host_approval_sha256": pin, "replacement_selection_sha256": selection_pin,
        "replacement_protocol_sha256": checked["protocol_sha256"],
        "replacement_protocol_approval_sha256": checked["approval"]["attestation_sha256"],
        "replacement_producer": producer, "replacement_registry_snapshot_sha256": snapshot["sha256"],
        "replacement_registry_store": registry["store"], "replacement_registry_head": registry["head"],
    }


def reopen_readout(path, pin, *, trust_raw, trust_sha256, now, max_age, replacement=None):
    """Rebuild exclusively from a paired solver manifest under current trust."""
    return common.reopen(path, pin, scheme=publisher._SCHEME, trust_raw=trust_raw, trust_sha256=trust_sha256,
                         now=now, max_age=max_age, replacement=replacement, review_replacement=_reopen_replacement)


def reopen_solver_readout_originals(raw, pin, open_originals, *, current, now, max_age, expected_projection):
    """Rebuild the installed solver publication from a selected in-memory original inventory."""
    require(type(current) is TrustSnapshot and current.fresh(now, max_age) and _digest(pin), _CODE + "_TRUST")
    require(type(expected_projection) is tuple and len(expected_projection) == 3 and all(map(_digest, expected_projection)),
            _CODE + "_CURRENT_PROJECTION")
    return common.reconstruct(raw, pin, open_originals, scheme=publisher._SCHEME, current=current,
                              trust_sha256=current.identity(), now=now, max_age=max_age,
                              expected_projection=expected_projection)
