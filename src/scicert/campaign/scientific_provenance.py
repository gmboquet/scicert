"""Scientific source chronology and role propagation before a content read."""

from dataclasses import asdict, dataclass
import re

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..evidence.attestations import require_independent_reviewer, verify_attestation
from ..policy.trust_snapshot import TrustSnapshot

FORMAT = "scicert-scientific-source/1"
HELD = frozenset({"validation", "confirmation"})
ROLES = HELD | {"training", "calibration", "selection", "issue", "development"}
CLOCKS = ("event", "validity", "publication", "version_available")
_PIN = re.compile(r"sha256:[0-9a-f]{64}")


def is_pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _text(value):
    return type(value) is str and bool(value.strip()) and len(value) <= 512


def _epoch(value):
    return type(value) is int and 0 <= value < 2**63


@dataclass(frozen=True)
class ClockWindow:
    """Closed UTC epoch-second support. An unobserved bound is represented by None."""

    earliest: int
    latest: int

    def __post_init__(self):
        require(_epoch(self.earliest) and _epoch(self.latest) and self.earliest <= self.latest,
                "SCIENTIFIC_PROVENANCE_CLOCK")

    @classmethod
    def from_wire(cls, value):
        require(type(value) is list and len(value) == 2, "SCIENTIFIC_PROVENANCE_CLOCK")
        return cls(*value)

    def wire(self):
        return [self.earliest, self.latest]


@dataclass(frozen=True)
class Source:
    """Declared byte version and stable acquisition family, with no read authority."""

    role: str
    kind: str
    original: str
    family: str
    version: str
    provider: str
    consumer: str
    ancestors: tuple[str, ...] = ()
    event: ClockWindow | None = None
    validity: ClockWindow | None = None
    publication: ClockWindow | None = None
    version_available: ClockWindow | None = None
    archive_proxy: ClockWindow | None = None

    def __post_init__(self):
        require(type(self.role) is str and self.role in ROLES
                and type(self.kind) is str and self.kind in {"observation", "forecast", "configuration"}
                and is_pin(self.original) and is_pin(self.family)
                and all(map(_text, (self.version, self.provider, self.consumer))),
                "SCIENTIFIC_PROVENANCE_SOURCE")
        require(type(self.ancestors) is tuple and len(self.ancestors) <= 4096 and all(map(is_pin, self.ancestors))
                and self.ancestors == tuple(sorted(set(self.ancestors))), "SCIENTIFIC_PROVENANCE_ANCESTRY")
        require(all(item is None or type(item) is ClockWindow for item in
                    (self.event, self.validity, self.publication, self.version_available, self.archive_proxy)),
                "SCIENTIFIC_PROVENANCE_CLOCK")

    @property
    def lineage(self):
        return frozenset({self.original, self.family, *self.ancestors})

    @property
    def identity(self):
        return raw_digest(canonical(self.wire()))

    def wire(self):
        return {"format": FORMAT, **asdict(self), "ancestors": list(self.ancestors),
                **{clock: None if (window := getattr(self, clock)) is None else window.wire()
                   for clock in (*CLOCKS, "archive_proxy")}}

    @classmethod
    def from_wire(cls, value):
        names = {"format", "role", "kind", "original", "family", "version", "provider", "consumer", "ancestors",
                 *CLOCKS, "archive_proxy"}
        require(type(value) is dict and value.keys() == names and value["format"] == FORMAT
                and type(value["ancestors"]) is list, "SCIENTIFIC_PROVENANCE_SOURCE")
        fields = {key: item for key, item in value.items() if key != "format"}
        fields["ancestors"] = tuple(fields["ancestors"])
        for name in (*CLOCKS, "archive_proxy"):
            if fields[name] is not None:
                fields[name] = ClockWindow.from_wire(fields[name])
        return cls(**fields)

    def missing(self):
        required = ["publication", "version_available"]
        if self.kind == "observation":
            required.append("event")
        if self.kind == "forecast":
            required.append("validity")
        return tuple(name for name in required if getattr(self, name) is None)


@dataclass(frozen=True)
class ConsumerClock:
    """Receipt and usable processing time are separate from transfer delivery."""

    received: ClockWindow | None
    usable: ClockWindow | None
    delivered: ClockWindow | None = None

    def __post_init__(self):
        require(all(value is None or type(value) is ClockWindow
                    for value in (self.received, self.usable, self.delivered)), "SCIENTIFIC_PROVENANCE_CLOCK")

    def wire(self):
        return {name: None if (window := getattr(self, name)) is None else window.wire()
                for name in ("received", "usable", "delivered")}


@dataclass(frozen=True)
class Provenance:
    roles: frozenset[str]
    lineage: frozenset[str]
    availability: ClockWindow | None
    reasons: tuple[str, ...]
    evidence: tuple[str, ...] = ()

    def wire(self):
        return {"roles": sorted(self.roles), "latest_required_availability":
                None if self.availability is None else self.availability.wire(), "reasons": list(self.reasons)}


def declared(source):
    """A declared timestamp or old archive header supplies no consumer receipt."""
    require(type(source) is Source, "SCIENTIFIC_PROVENANCE_SOURCE")
    missing = tuple("missing_" + item for item in source.missing())
    reason = "archive_proxy_without_consumer_receipt" if source.archive_proxy else "consumer_receipt_unverified"
    return Provenance(frozenset({source.role}), source.lineage, None, (*missing, reason))


def origin_statement(source, scope):
    require(type(source) is Source and is_pin(scope), "SCIENTIFIC_PROVENANCE_SCOPE")
    return {"format": FORMAT + "/origin", "scope": scope, "source": source.identity, "original": source.original}


def receipt_statement(source, scope, clocks):
    require(type(clocks) is ConsumerClock, "SCIENTIFIC_PROVENANCE_CLOCK")
    return {**origin_statement(source, scope), "format": FORMAT + "/consumer-receipt",
            "consumer": source.consumer, "clocks": clocks.wire()}


def _bound(statement, envelope, signer, purpose, trust, attachments, evaluation_time, max_age):
    require(type(envelope) is dict and envelope.get("signer_id") == signer, "SCIENTIFIC_PROVENANCE_SIGNER")
    subject = raw_digest(canonical(statement))
    body = verify_attestation(envelope, attachments, trust.issuers, subject=subject, purpose=purpose,
                              evaluation_time=evaluation_time, max_age=max_age,
                              withdrawn=trust.withdrawn | trust.advisories)
    require(body == statement, "SCIENTIFIC_PROVENANCE_SIGNED_SCOPE")
    return subject, envelope["payload"]["sha256"], envelope["signature"]["sha256"]


def authenticate(source, clocks, *, scope, observer, origin, receipt, trust, attachments, now, max_age,
                 historical_cutoff_utc_s=None):
    """Verify provider and independent receiver chronology under current trust.

    A retrospective caller can verify immutable signatures as of its frozen
    cutoff. The current trust snapshot still controls issuers and withdrawals.
    """
    statements = origin_statement(source, scope), receipt_statement(source, scope, clocks)
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age) and observer in trust.issuers,
            "SCIENTIFIC_PROVENANCE_TRUST")
    require((source.lineage | {source.identity, scope}).isdisjoint(trust.withdrawn | trust.advisories),
            "SCIENTIFIC_PROVENANCE_WITHDRAWN")
    require_independent_reviewer(trust.issuers, observer, source.provider, source.consumer)
    if historical_cutoff_utc_s is None:
        signed_as_of, proof_max_age = now, max_age
    else:
        require(_epoch(historical_cutoff_utc_s) and historical_cutoff_utc_s <= now,
                "SCIENTIFIC_PROVENANCE_HISTORICAL_CUTOFF")
        signed_as_of, proof_max_age = historical_cutoff_utc_s, None
    evidence = (
        *_bound(statements[0], origin, source.provider, "origin", trust, attachments, signed_as_of, proof_max_age),
        *_bound(statements[1], receipt, observer, "review", trust, attachments, signed_as_of, proof_max_age),
    )
    missing = [*source.missing(), *(name for name in ("received", "usable") if getattr(clocks, name) is None)]
    if missing:
        return Provenance(frozenset({source.role}), source.lineage, None,
                          tuple("missing_" + name for name in missing), evidence)
    available = [source.publication, source.version_available, ClockWindow(origin["issued_at"], origin["issued_at"])]
    if source.kind == "observation":
        available.append(source.event)
    if clocks.delivered is not None:
        require(max(window.latest for window in available) <= clocks.delivered.earliest
                and clocks.delivered.latest <= clocks.received.earliest, "SCIENTIFIC_PROVENANCE_CHRONOLOGY")
    require(max(window.latest for window in available) <= clocks.received.earliest
            and clocks.received.latest <= clocks.usable.earliest and clocks.usable.latest <= receipt["issued_at"],
            "SCIENTIFIC_PROVENANCE_CHRONOLOGY")
    return Provenance(frozenset({source.role}), source.lineage, clocks.usable, (), evidence)


def derive(parents, *, completed):
    """Accumulate all operands, including fit/selection inputs and condition dependencies."""
    parents = tuple(parents)
    require(all(type(item) is Provenance for item in parents)
            and (completed is None or type(completed) is ClockWindow), "SCIENTIFIC_PROVENANCE_DERIVATION")
    roles = frozenset().union(*(item.roles for item in parents))
    lineage = frozenset().union(*(item.lineage for item in parents))
    evidence = tuple(sorted({pin for item in parents for pin in item.evidence}))
    reasons = {reason for item in parents for reason in item.reasons}
    if completed is None:
        reasons.add("transformation_completion_unknown")
    if completed is None or any(item.availability is None for item in parents):
        return Provenance(roles, lineage, None, tuple(sorted(reasons)), evidence)
    clocks = [completed, *(item.availability for item in parents)]
    return Provenance(roles, lineage, ClockWindow(max(window.earliest for window in clocks),
                                                   max(window.latest for window in clocks)), (), evidence)


def eligibility(provenance, *, cutoff, phase, held_lineage=()):
    """Check roles and the latest possible readiness without opening an original."""
    require(type(provenance) is Provenance and (cutoff is None or _epoch(cutoff))
            and phase in {"predict", "fit", "develop", "score"}, "SCIENTIFIC_PROVENANCE_PHASE")
    prohibited = (HELD | {"development"}) if phase in {"predict", "fit"} else (HELD if phase == "develop" else ())
    if any(role in prohibited for role in provenance.roles):
        return {"status": "EXCLUDED_ROLE", "reasons": ["phase_role"]}
    if phase != "score" and not provenance.lineage.isdisjoint(held_lineage):
        return {"status": "EXCLUDED_ROLE", "reasons": ["held_original_or_acquisition_family"]}
    if cutoff is None or provenance.availability is None:
        reasons = list(provenance.reasons)
        if provenance.availability is None and not reasons:
            reasons.append("availability_unknown")
        if cutoff is None:
            reasons.append("cutoff_missing")
        return {"status": "OPEN", "reasons": reasons}
    window = provenance.availability
    if cutoff < window.earliest:
        return {"status": "EXCLUDED_LATE", "reasons": ["after_cutoff"]}
    if cutoff < window.latest:
        return {"status": "OPEN", "reasons": ["readiness_straddles_cutoff"]}
    return {"status": "AVAILABLE", "reasons": []}
