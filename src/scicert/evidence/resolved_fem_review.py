"""Open the host-selected original intended-use inputs for an installed FEM graph."""

from collections.abc import Mapping
from contextlib import contextmanager
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from time import time

from ..campaign.admission import PublicAdmissionAdapter
from ..core.budget import Budget, Limits
from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.registry_persistence import PersistentUnifiedAdmissionRegistry
from ..policy.trust_snapshot import TrustSnapshot
from .geolean_handoff_common import fields
from .host_originals import HostOriginals
from .workload_measurement import _digest


FORMAT = "scicert-resolved-fem-host-review/1"
LIMITS = Limits(bytes=262_144, depth=16, nodes=8192)
_CODE = "RESOLVED_FEM_HOST_REVIEW"
_DOCUMENTS = ("criterion", "adoption", "review")
_MAX_MATERIALS = 256
_MAX_TOTAL_BYTES = 128 * 1024 * 1024


def _file_pin(ref):
    fields(ref, ("path", "sha256"), _CODE + "_REFERENCE")
    require(_digest(ref["sha256"]), _CODE + "_REFERENCE")
    return ref["sha256"]


class _AcquisitionOriginals(Mapping):
    def __init__(self, reader, references):
        self.reader = reader
        self.references = references

    def __getitem__(self, pin):
        ref = self.references[pin]
        try:
            return self.reader.read(ref)
        except FileNotFoundError as error:
            raise VerificationError("ACQUISITION_REQUIREMENT_ORIGINAL_MISSING", path=pin) from error

    def __iter__(self):
        return iter(self.references)

    def __len__(self):
        return len(self.references)


@contextmanager
def open_resolved_fem_review(path, pin, *, graph, originals, trust, now, max_age,
                             clock=lambda: int(time())):
    """Bind original registry and signed acquisition inputs to the selected graph."""
    from ..core.native_evidence_graph import _inventory
    from ..core.native_resolved_context_graph import intended_use_selections

    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    restricted = trust.withdrawn | trust.advisories
    reader = HostOriginals(Path(path).parent, diagnostic_prefix=_CODE, total_limit=LIMITS.bytes,
                           unavailable=restricted)
    raw = reader.read({"path": Path(path).name, "sha256": pin})
    selection = fields(decode(raw, LIMITS), ("format", "graph_sha256", "trust_snapshot", "registry", "nodes"),
                       _CODE + "_SELECTION")
    graph_sha256 = raw_digest(graph)
    require(selection["format"] == FORMAT and selection["graph_sha256"] == graph_sha256
            and selection["trust_snapshot"] == trust.identity(), _CODE + "_SELECTION")
    registry = fields(selection["registry"], ("snapshot", "store", "head"), _CODE + "_REGISTRY")
    registry_pins = (_file_pin(registry["snapshot"]), registry["store"], registry["head"])
    require(all(map(_digest, registry_pins)), _CODE + "_REGISTRY")
    fixed_pins = {pin, graph_sha256, trust.identity(), *registry_pins}
    require(fixed_pins.isdisjoint(restricted), _CODE + "_RESTRICTED")
    _, reviewed, _ = _inventory(graph, Budget())
    nodes = intended_use_selections({"graph_sha256": graph_sha256, "nodes": selection["nodes"]},
                                    graph_sha256, reviewed)
    for node_id, row in nodes.items():
        fields(row, ("binding", "registered_id", *_DOCUMENTS, "originals"), _CODE + "_NODE")
        refs = row["originals"]
        require(type(node_id) is str and node_id and _digest(row["binding"])
                and type(refs) is dict and 0 < len(refs) <= _MAX_MATERIALS
                and all(pin == _file_pin(ref) for pin, ref in refs.items()), _CODE + "_NODE")
        criterion_pin = _file_pin(row["criterion"])
        require(row["registered_id"] == "acquisition:" + criterion_pin[7:], _CODE + "_REQUIREMENT")
        selected_pins = {_file_pin(row[role]) for role in _DOCUMENTS}
        require(len(selected_pins) == len(_DOCUMENTS) and selected_pins.isdisjoint(refs)
                and fixed_pins.isdisjoint((*selected_pins, *refs))
                and {row["registered_id"], row["binding"], *selected_pins, *refs}.isdisjoint(restricted),
                _CODE + "_RESTRICTED")

    source = HostOriginals(Path(originals), diagnostic_prefix=_CODE, total_limit=_MAX_TOTAL_BYTES,
                           unavailable=restricted)
    with TemporaryDirectory(prefix="scicert-resolved-fem-review-") as directory:
        snapshot = source.database(registry["snapshot"], Path(directory) / "registry.sqlite")
        try:
            installed = PersistentUnifiedAdmissionRegistry(
                snapshot, store=registry["store"], expected_head=registry["head"], trust=trust, now=now, max_age=max_age,
            )
        except sqlite3.DatabaseError as error:
            raise VerificationError(_CODE + "_REGISTRY") from error
        adapter = PublicAdmissionAdapter(installed, trust_provider=lambda: trust, clock=clock, max_age=max_age)
        prepared = {}
        for node_id, row in nodes.items():
            activation = adapter.activate(row["binding"])
            original = {role: source.read(row[role], limit=LIMITS.bytes) for role in _DOCUMENTS}
            prepared[node_id] = {
                "adapter": adapter, "activation": activation, "registered_id": row["registered_id"],
                "criterion": original["criterion"], "adoption": decode(original["adoption"], LIMITS),
                "review": decode(original["review"], LIMITS),
                "attachments": _AcquisitionOriginals(source, row["originals"]),
            }
        yield {"graph_sha256": graph_sha256, "nodes": prepared}
