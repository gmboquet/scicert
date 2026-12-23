"""Verify both sealed panel producer sidecars without a forecast or held data reader."""

from dataclasses import dataclass

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, require

from .scientific_compartment_panel import RECEIPT, _assemble_panel, _epoch
from .scientific_prediction_projection import PAIR, RetainedProjection

AUTHORITY = "checked_compartment_panels/1"
_CODE = "SCI_RSI_COMPARTMENT_PANEL_AUTHORITY"


@dataclass(frozen=True)
class PanelSidecar:
    policy: bytes
    receipt: bytes
    origins: dict
    adoption: tuple


@dataclass(frozen=True)
class CheckedPanelAuthority:
    pair: str
    receipts: tuple[str, str]
    basis: frozenset[str]
    stamps: tuple[int, ...]
    identity: str

    @property
    def reservation_pins(self):
        return frozenset({self.identity, *filter(is_pin, self.basis)})

    def check(self, trust, now, max_age, journal):
        require(trust.fresh(now, max_age) and all(0 <= now - stamp <= max_age for stamp in self.stamps),
                _CODE + "_STALE")
        _, _, revoked = journal.snapshot()
        require((self.basis | {self.identity}).isdisjoint(trust.withdrawn | trust.advisories | revoked),
                _CODE + "_WITHDRAWN")


def _original(raw):
    require(type(raw) is bytes and bool(raw), _CODE + "_ORIGINAL")
    wire = decode(raw)
    require(type(wire) is dict and canonical(wire) == raw, _CODE + "_ORIGINAL")
    return wire


def _refusals(receipt):
    origins = receipt.get("origins")
    require(type(origins) is list and bool(origins), _CODE + "_ORIGIN_ROSTER")
    seen, retained = set(), {}
    for record in origins:
        require(type(record) is dict and _epoch(record.get("issue_utc_s"))
                and record["issue_utc_s"] not in seen, _CODE + "_ORIGIN_ROSTER")
        origin = record["issue_utc_s"]
        seen.add(origin)
        if record.get("status") == "OPEN_ORIGIN_VERIFICATION_BUDGET":
            code = record.get("reason")
            require(type(code) is str and code in RESOURCE_CODES, _CODE + "_OPEN_DISPOSITION")
            retained[origin] = code
    return retained


def _require_candidate_outlets(receipt, representative, expected):
    """Match the compiled map when selected, allowing each dated origin its own checked map."""
    recorded_member = (representative["compilation_sha256"], representative["experiment_sha256"])
    for origin in receipt["origins"]:
        if origin["status"] != "CHECKED_ORDINARY_PROJECTION":
            continue
        pin = origin.get("outlet_correspondence")
        require(is_pin(pin), _CODE + "_OUTLET_CORRESPONDENCE")
        if (origin["compilation"], origin["experiment"]) == recorded_member:
            require(pin == expected, _CODE + "_OUTLET_CORRESPONDENCE")


def recheck_panel_pair(projection, sidecars, *, sealed_at, trust, now, max_age, journal, budget=None,
                       required_candidate_outlet=None):
    """Return internal authority for the exact retained pair under current trust.

    An unresolved label never becomes a verified prediction. Every retained
    native band must be reconstructed from the ordinary witnessed original.
    The origin bundles are bytes and metadata, with no locator or reader.
    """
    require(type(projection) is RetainedProjection and _epoch(sealed_at) and _epoch(now) and sealed_at <= now
            and type(sidecars) is dict and sidecars.keys() == {"baseline", "candidate"}
            and (required_candidate_outlet is None or is_pin(required_candidate_outlet)), _CODE + "_SCOPE")
    sealed = _original(projection.original)
    require(sealed.get("format") == PAIR and raw_digest(projection.original) == projection.identity,
            _CODE + "_PAIR")
    basis, stamps, receipts = {projection.identity}, [], []
    work = budget or Budget()
    for name, panel in (("baseline", projection.baseline), ("candidate", projection.candidate)):
        sidecar = sidecars[name]
        require(type(sidecar) is PanelSidecar and type(sidecar.policy) is bytes and type(sidecar.receipt) is bytes,
                _CODE + "_SIDECAR")
        panel_record = _original(panel.original)
        member = sealed.get(name)
        require(type(member) is dict and member.get("original_sha256") == panel.identity
                and canonical(member.get("original")) == panel.original, _CODE + "_PAIR")
        receipt_pin = raw_digest(sidecar.receipt)
        require(panel.identity == raw_digest(panel.original)
                and panel_record["producer_receipt_sha256"] == receipt_pin, _CODE + "_PIN")
        receipt = _original(sidecar.receipt)
        require(receipt.get("format") == RECEIPT and receipt.get("policy") == raw_digest(sidecar.policy),
                _CODE + "_POLICY")
        product, origin_basis, origin_stamps = _assemble_panel(
            _original(sidecar.policy), sidecar.origins, adoption=sidecar.adoption, trust=trust, now=now,
            max_age=max_age, journal=journal, budget=work, retained_refusals=_refusals(receipt), sealed_at=sealed_at,
        )
        require(product.original == panel.original and product.receipt == sidecar.receipt, _CODE + "_REBUILD")
        if name == "candidate" and required_candidate_outlet is not None:
            _require_candidate_outlets(receipt, panel_record, required_candidate_outlet)
        basis.update(origin_basis)
        stamps.extend(origin_stamps)
        receipts.append(receipt_pin)
    if required_candidate_outlet is not None:
        basis.add(required_candidate_outlet)
    identity = {"format": AUTHORITY, "pair": projection.identity, "receipts": receipts,
                "basis": digest(sorted(basis)), "signed_clocks_utc_s": stamps}
    if required_candidate_outlet is not None:
        identity["required_candidate_outlet"] = required_candidate_outlet
    ident = digest(identity)
    result = CheckedPanelAuthority(projection.identity, tuple(receipts), frozenset(basis), tuple(stamps), ident)
    result.check(trust, now, max_age, journal)
    return result
