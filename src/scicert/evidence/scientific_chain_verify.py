"""Select the existing published original-byte GeoLean replay for public verification."""

from collections.abc import Callable
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.store import ContentStore
from ..policy.trust_snapshot import read_trust_snapshot
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, fields
from .host_originals import HostOriginals
from .scientific_chain_handoff import replay_published_affine
from .scientific_chain_local_replay import ScientificChainGeoLeanInstallation
from .workload_measurement import _digest


FORMAT = "scicert-scientific-chain-native-host/1"
_CODE = "SCIENTIFIC_CHAIN_NATIVE_HOST"
_LOCAL_PATHS = ("executable", "bundle", "proof_store")
_LOCAL_DIGESTS = ("executable_sha256", "checker_sha256", "registry_sha256")


@dataclass(frozen=True)
class PublishedScientificChainReplay:
    """Host-selected original files and scoped verified runner for one published packet."""

    selection: bytes
    selection_sha256: str
    publication: Path
    original: Callable[[str], bytes]
    trust_raw: bytes
    trust_sha256: str
    installation: ScientificChainGeoLeanInstallation

    def replay(self, packet, selection, *, budget, trust, now, max_age):
        require(type(self.trust_raw) is bytes and 0 < len(self.trust_raw) <= LIMITS.bytes
                and raw_digest(self.trust_raw) == self.trust_sha256, _CODE + "_TRUST")
        original_trust = read_trust_snapshot(BytesIO(self.trust_raw), error_code=_CODE + "_TRUST")
        require(original_trust == trust, _CODE + "_TRUST")
        budget.tick()
        result = replay_published_affine(
            packet, selection, self.selection,
            adopted_digest=self.selection_sha256, publication_path=self.publication,
            trust_raw=self.trust_raw, trust_sha256=self.trust_sha256, original=self.original,
            now=now, max_age=max_age, local_verifier=self.installation, budget=budget,
        )
        budget.tick()
        return result


def open_published_replay(path, expected_digest, trust_path):
    """Read the separately pinned host document and its original selection bytes."""
    path = Path(path)
    code = _CODE + "_SELECTION"
    host = HostOriginals(path.parent, diagnostic_prefix=_CODE)
    raw = host.read({"path": path.name, "sha256": expected_digest}, limit=LIMITS.bytes)
    document = fields(decode(raw, LIMITS), (
        "format", "selection", "publication", "formal_store", "trust_sha256", "local_geolean",
    ), code)
    require(document["format"] == FORMAT and _digest(document["trust_sha256"]), code)
    local = fields(document["local_geolean"], (*_LOCAL_PATHS, *_LOCAL_DIGESTS, "seconds"), code)
    require(all(_digest(local[key]) for key in _LOCAL_DIGESTS)
            and type(local["seconds"]) is int and 0 < local["seconds"] <= 3600, code)
    for value in (document["publication"], document["formal_store"], *(local[key] for key in _LOCAL_PATHS)):
        require(type(value) is str and bool(value) and "\x00" not in value, code)

    selection = fields(document["selection"], ("path", "sha256"), code)
    selection_raw = host.read(selection, limit=LIMITS.bytes)
    trust_path = Path(trust_path)
    trust_reader = HostOriginals(trust_path.parent, diagnostic_prefix=_CODE)
    trust_raw = trust_reader.read({"path": trust_path.name, "sha256": document["trust_sha256"]}, limit=LIMITS.bytes)
    formal = path.parent / document["formal_store"]
    require(formal.is_dir(), _CODE + "_FORMAL_STORE")
    store = ContentStore(formal)
    installation = ScientificChainGeoLeanInstallation(
        path.parent / local["executable"], local["executable_sha256"], local["checker_sha256"],
        local["registry_sha256"], path.parent / local["bundle"], path.parent / local["proof_store"],
        seconds=local["seconds"],
    )
    return PublishedScientificChainReplay(
        selection_raw, selection["sha256"], path.parent / document["publication"],
        lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
        trust_raw, document["trust_sha256"], installation,
    )
