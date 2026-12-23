"""Retain an original graph packet and its replay inputs in a content store."""
from collections.abc import Mapping
from pathlib import Path

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.native_evidence_graph import MAX_GRAPH_BYTES, _byte_inputs, _fields, _inventory, _node_attachments, _stored_evidence
from ..core.store import ContentStore, StoredAttachments
from ..language.v1.ast import LanguageError
from ..language.v1.cli import write_bytes_new


PACKET_FILE = "packet.json"
STORE_DIRECTORY = "store"
PORTFOLIO_SELECTION_FILE = "selection.json"
_EVIDENCE_FIELDS = {"sources", "claims", "node_attachments"}
_CODE = "NATIVE_GRAPH_ORIGINAL_PUBLICATION"


def _validated_documents(evidence, budget, nodes):
    selected = _fields(evidence, _EVIDENCE_FIELDS, _CODE)
    sources = _byte_inputs(selected["sources"], nodes, budget, "source")
    claims = _byte_inputs(selected["claims"], nodes, budget, "claim")
    materials = _node_attachments(selected["node_attachments"], nodes)
    return {raw_digest(raw): raw for documents in (sources, claims, *materials.values()) for raw in documents.values()}


def read_native_graph_originals(directory, expected_graph_sha256):
    """Read the exact published packet and its referenced replay bytes."""
    directory = Path(directory)
    with (directory / PACKET_FILE).open("rb") as stream:
        packet = stream.read(MAX_GRAPH_BYTES + 1)
    require(0 < len(packet) <= MAX_GRAPH_BYTES and raw_digest(packet) == expected_graph_sha256, _CODE + "_PACKET_PIN")
    budget = Budget()
    _, nodes, _ = _inventory(packet, budget)
    store_path = directory / STORE_DIRECTORY
    require(store_path.is_dir(), _CODE + "_STORE")
    evidence = _stored_evidence(StoredAttachments(ContentStore(store_path)), nodes, budget)
    return packet, nodes, _validated_documents(evidence, budget, nodes)


def publish_native_graph_originals(directory, packet, evidence):
    """Publish replay bytes, committing the immutable packet after the blobs.

    A retry may reuse the same directory and packet. A directory with a
    different packet cannot be rebound.
    """
    budget = Budget()
    _, nodes, _ = _inventory(packet, budget)
    originals = _validated_documents(evidence, budget, nodes)
    publish_originals_directory(directory, PACKET_FILE, packet, originals)


def publish_originals_directory(directory, marker_name, marker, originals):
    """Publish content-addressed originals before committing their manifest."""
    output = Path(directory)
    marker_path = output / marker_name

    def already_published():
        try:
            with marker_path.open("rb") as stream:
                require(stream.read(len(marker) + 1) == marker, _CODE + "_PACKET_EXISTS")
        except FileNotFoundError:
            return False
        return True

    published = already_published()
    store = ContentStore(output / STORE_DIRECTORY)
    for raw in originals.values():
        store.put_attachment(raw)
    if not published:
        try:
            write_bytes_new(marker_path, marker)
        except LanguageError as error:
            if error.code != "OUTPUT_EXISTS" or not already_published():
                raise
