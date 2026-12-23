"""Host-only reconciliation of two independent findings and one release review."""
from dataclasses import dataclass

from ..core.codec import canonical, decode, ingress, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import verify_attestation
from ..policy.trust_snapshot import TrustSnapshot
from .claim_records import SOURCES, SCOPE, _fields, _index, publication, read_candidate
from .resources import address, identity, label

PACKET = "scicert-rsi-claims-packet/1"
RELEASE = "RSI-CORE-CLAIMS"
ROLES = (*SOURCES, RELEASE)
RESTRICTED = {"checkpoint_learning", "promotion", "deployment"}


def statement(role, doc):
    """The only payload a reviewer signs for this interface."""
    require(role in ROLES, "CLAIMS_ROLE")
    return {"format": "scicert-rsi-review/1", "role": role,
            "candidate": doc["candidate"], "subject": identity(doc),
            "action": "publish_scoped_findings" if role == RELEASE else "record_finding"}


def packet(doc, proofs):
    """Produce claims.json bytes. Signatures and exact originals are external inputs."""
    _fields(proofs, ROLES, "CLAIMS_SIGNERS")
    return canonical({"format": PACKET, "record": ingress(doc), "attestations": ingress(proofs)})


@dataclass(frozen=True)
class Selection:
    """Operator inputs held outside the submitted packet. Reacquire before each decision."""
    build: dict
    integrated: str
    dependency: str
    configuration: str
    selection: str
    advertising: list
    signers: dict
    producers: tuple
    reviewed: dict
    current: frozenset
    approvals: dict
    trust: TrustSnapshot
    now: int
    max_age: int


def _authorize(role, doc, proof, attachments, host, blocked):
    signer = host.signers[role]
    require(type(proof) is dict and proof.get("signer_id") == signer == doc["signer"]
            and identity(proof) not in blocked and identity(doc) not in blocked, "CLAIMS_SIGNER")
    subject = identity(doc)
    value = verify_attestation(proof, attachments, host.trust.issuers, subject=subject,
                               purpose="review", evaluation_time=host.now, max_age=host.max_age,
                               withdrawn=blocked)
    require(value == statement(role, doc) and
            host.trust.issuers[signer]["valid_until"] >= host.now, "CLAIMS_AUTHORIZATION")


def _reader(raw, attachments, host):
    require(type(host) is Selection and type(host.trust) is TrustSnapshot
            and host.trust.fresh(host.now, host.max_age), "CLAIMS_TRUST")
    blocked = host.trust.withdrawn | host.trust.advisories
    data = decode(raw)
    require(raw_digest(raw) == host.selection and host.selection not in blocked, "CLAIMS_REPLACED")
    _fields(data, ("format", "record", "attestations"), "CLAIMS_PACKET")
    require(data["format"] == PACKET and canonical(data) == raw, "CLAIMS_PACKET")
    build = read_candidate(host.build)
    doc = data["record"]
    _fields(doc, ("format", "candidate", "signer", "findings", "advertised", "exclusions"),
            "CLAIMS_RECORD")
    _fields(data["attestations"], ROLES, "CLAIMS_PROOFS")
    _fields(host.signers, ROLES, "CLAIMS_ROLES")
    require(type(host.producers) is tuple and host.producers, "CLAIMS_PRODUCERS")
    actors = [*host.signers.values(), *host.producers]
    issuers = host.trust.issuers
    require(all(label(a) and a in issuers for a in actors)
            and len({issuers[a]["public_key"] for a in actors}) == len(actors), "CLAIMS_INDEPENDENCE")
    for name in actors:
        key = issuers[name]["public_key"]
        require(not blocked.intersection({name, "issuer:"+name, key, "issuer-key:"+key}),
                "CLAIMS_WITHDRAWN")
    require(address(host.integrated) and host.dependency == build["artifacts"]["installed"]
            and host.configuration == identity(build)
            and doc["candidate"] == host.configuration, "CLAIMS_DEPENDENCY")
    require(doc == publication(build, doc["findings"], signer=host.signers[RELEASE],
                               advertised=host.advertising), "CLAIMS_ADVERTISING")
    require(not blocked.intersection({host.integrated, host.configuration, *build["artifacts"].values()}),
            "CLAIMS_STALE_BUILD")
    for role in ROLES:
        material = doc if role == RELEASE else doc["findings"][role]
        _authorize(role, material, data["attestations"][role], attachments, host, blocked)
    require(all(data["attestations"][role]["issued_at"] <= data["attestations"][RELEASE]["issued_at"]
                for role in SOURCES), "CLAIMS_REVIEW_ORDER")
    rows = _index(build, doc["findings"])
    # Immutable, independently selected findings prevent replacement with older signed rows.
    require(host.reviewed == {k: identity(v) for k, v in doc["findings"].items()},
            "CLAIMS_STALE_FINDING")
    require(type(host.current) is frozenset and type(host.approvals) is dict, "CLAIMS_CURRENT")
    advertised = {a["scope"]["id"] for a in host.advertising}
    result = []
    for key, (source, row) in sorted(rows.items()):
        s = row["scope"]
        refs = {*(s[k] for k in SCOPE), *row["evidence"]}
        available = refs <= host.current and not refs.intersection(blocked)
        available &= not bool({identity(row), identity(s)} & blocked)
        category = s["kind"]
        state = row["disposition"]
        # These exact authorizations are supplied by the existing upstream gates.
        # A mention of a decision, even a signed one, cannot replace those gates.
        if category in RESTRICTED and state == "supported":
            authorization = host.approvals.get(identity(row))
            available &= (address(authorization) and authorization in row["evidence"]
                          and authorization in host.current and authorization not in blocked)
        supported = state == "supported" and available
        public = key in advertised
        result.append({"id": key, "source": source, "row": identity(row), "kind": category,
                       "finding": state, "advertised": public, "current": available,
                       "positive_wording": supported and public,
                       "action": "exclude" if not public else "block" if not available
                                 else "include" if supported else "report_disposition_only"})
    return {"format": "scicert-rsi-intake/1", "integrated": host.integrated,
            "core": host.configuration, "packet": raw_digest(raw), "review": identity(doc),
            "trust": host.trust.identity(), "at": host.now, "items": result,
            "blocked": [r["id"] for r in result if r["action"] == "block"],
            "access_granted": False, "promotion_authorized": False, "deployment_authorized": False,
            "release_authorized": False}


def consume(raw, *, attachments, host):
    """Verify the complete packet before returning any item. No I/O or stored approvals."""
    try:
        require(type(raw) is bytes and type(attachments) is dict, "CLAIMS_WIRE")
        return _reader(raw, attachments, host)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError, RecursionError) as exc:
        raise VerificationError("CLAIMS_MALFORMED") from exc


def omitted(*, integrated, reviewed_manifest, publishing_inventory, advertised, includes_core_rsi):
    """Record an exclusion only when the independently reviewed distribution omits both."""
    require(all(map(address, (integrated, reviewed_manifest, publishing_inventory)))
            and includes_core_rsi is False and advertised == [], "CLAIMS_OMISSION")
    return {"format": "scicert-rsi-omission/1", "integrated": integrated,
            "manifest": reviewed_manifest, "publications": publishing_inventory,
            "disposition": "outside_scope", "release_authorized": False}
