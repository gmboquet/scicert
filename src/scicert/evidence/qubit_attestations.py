"""Bound canonical qubit evidence bodies to their detached attestations."""
import re

from ..core.codec import canonical, digest, raw_digest
from ..core.errors import require
from .attestations import verify_attestation

_SIGNATURE = re.compile(r"[0-9a-f]{128}")


def require_fields(document, names, code):
    require(type(document) is dict and set(document) == names, code)


def check_signed_capsule(capsule, signer, purpose, plan_sha256, issuers, blocked, now, max_age, *,
                         limits, diagnostic):
    require_fields(capsule, {"body", "attestation", "signature_hex"}, diagnostic + "_CAPSULE")
    envelope = capsule["attestation"]
    require_fields(envelope, {"subject", "purpose", "signer_id", "issued_at", "payload", "signature"},
                   diagnostic + "_ATTESTATION")
    require(envelope["signer_id"] == signer, diagnostic + "_SIGNER")
    text = capsule["signature_hex"]
    require(type(text) is str and _SIGNATURE.fullmatch(text), diagnostic + "_SIGNATURE")
    signature = bytes.fromhex(text)
    body = canonical(capsule["body"], limits)
    attachments = {}
    for key, raw, media_type in (("payload", body, "application/json"),
                                 ("signature", signature, "application/octet-stream")):
        identity = raw_digest(raw)
        require(envelope[key] == {"sha256": identity, "bytes": len(raw), "media_type": media_type},
                diagnostic + "_SIGNED_INPUTS")
        attachments[identity] = raw
    envelope_sha256 = raw_digest(canonical(envelope))
    roots = {signer, raw_digest(bytes.fromhex(issuers[signer]["public_key"])), envelope_sha256,
             digest({"kind": "attestation", "schema_version": "0.2", "payload": envelope}),
             *attachments}
    require(roots.isdisjoint(blocked), diagnostic + "_WITHDRAWN")
    verified = verify_attestation(envelope, attachments, issuers, subject=plan_sha256, purpose=purpose,
                                  evaluation_time=now, max_age=max_age, withdrawn=blocked)
    return verified, raw_digest(body), envelope_sha256, envelope["issued_at"], roots
