"""Independent origin witness for a fixed-N confirmation word transcript."""
from dataclasses import dataclass
import io
from pathlib import Path
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import attachment_bytes, verify_attestation
from ..policy.trust_snapshot import TrustSnapshot, read_trust_snapshot
from .database import Database, append_event, audit_chain


EVENT = "fixed-n-confirmation-words-witnessed"
WORD = re.compile(r"[0-9a-f]{16}")
WORD_DOCUMENT_LIMITS = Limits(bytes=65_536, string_chars=32_768)
APPROVAL_FORMAT = "scicert-confirmation-word-approval/1"
REWARD_POLICY_FORMAT = "scicert-confirmation-word-reward-policy/1"


def identity(value):
    return raw_digest(canonical(value))


def has_witness(path):
    """Identify retained witnessed ledgers before replacing any output."""
    if not path.is_file():
        return False
    with Database(path, read_only=True).read_transaction() as con:
        if con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='audit'").fetchone() is None:
            return False
        return con.execute("SELECT 1 FROM audit WHERE kind=?", (EVENT,)).fetchone() is not None


@dataclass(frozen=True)
class ConfirmationWordAuthority:
    """Host-pinned source, issuer and verification time for one confirmation run."""

    issuer: str
    source_sha256: str
    trust: TrustSnapshot
    now: int
    max_age: int

    def plan(self, local_issuers):
        require(isinstance(self.trust, TrustSnapshot) and self.trust.fresh(self.now, self.max_age)
                and type(self.issuer) is str and type(self.source_sha256) is str
                and re.fullmatch(r"sha256:[0-9a-f]{64}", self.source_sha256) is not None,
                "CONFIRMATION_WORD_AUTHORITY")
        issuer = self.trust.issuers.get(self.issuer)
        require(issuer is not None and "origin" in issuer["purposes"], "CONFIRMATION_WORD_AUTHORITY")
        require(self.issuer not in local_issuers and
                all(row["public_key"] != issuer["public_key"] for row in local_issuers.values()),
                "CONFIRMATION_WORD_ROLE_SEPARATION")
        fingerprint = raw_digest(bytes.fromhex(issuer["public_key"]))
        require({self.issuer, self.source_sha256, fingerprint}.isdisjoint(
            self.trust.withdrawn | self.trust.advisories), "CONFIRMATION_WORD_WITHDRAWN")
        return {
            "format": "scicert-confirmation-word-origin-plan/1",
            "issuer": self.issuer, "source_sha256": self.source_sha256,
            "key_sha256": fingerprint,
            "encoding": "one-u64-big-endian-or-unavailable-per-registered-confirmation-slot",
        }


def add_authority_options(parser):
    parser.add_argument("--confirmation-word-approval", type=Path, help="Host-selected confirmation word authority")
    parser.add_argument("--confirmation-word-approval-sha256", help="Independent digest of the authority file")


def read_authority(path, expected_sha256):
    """Load the independently selected word-source approval and current trust snapshot."""
    code = "CONFIRMATION_WORD_AUTHORITY"
    require((path is None) == (expected_sha256 is None), code,
            "Supply the confirmation word approval and its independently selected digest together")
    if path is None:
        return None
    with path.open("rb") as stream:
        raw = stream.read(WORD_DOCUMENT_LIMITS.bytes + 1)
    require(len(raw) <= WORD_DOCUMENT_LIMITS.bytes and raw_digest(raw) == expected_sha256, code,
            "The confirmation word approval differs from its approved bytes")
    value = decode(raw, WORD_DOCUMENT_LIMITS)
    require(type(value) is dict and set(value) == {"format", "issuer", "source_sha256", "trust_snapshot", "now", "max_age"}
            and value["format"] == APPROVAL_FORMAT, code)
    trust = read_trust_snapshot(io.BytesIO(canonical(value["trust_snapshot"], WORD_DOCUMENT_LIMITS)), error_code=code)
    authority = ConfirmationWordAuthority(value["issuer"], value["source_sha256"], trust, value["now"], value["max_age"])
    authority.plan({})
    return authority


def read_response(stream):
    """Read the original signed response over the existing line-based ingress."""
    return decode_response(stream.readline(WORD_DOCUMENT_LIMITS.bytes + 1))


def decode_response(raw):
    """Decode all bytes of one detached response and check both attachment identities."""
    code = "CONFIRMATION_WORD_RESPONSE"
    require(type(raw) is bytes and 0 < len(raw) <= WORD_DOCUMENT_LIMITS.bytes,
            code, "Missing or oversized response")
    value = decode(raw, WORD_DOCUMENT_LIMITS)
    require(type(value) is dict and set(value) == {"attestation", "attachments"}, code)
    envelope, attachments = value["attestation"], value["attachments"]
    require(type(envelope) is dict and type(attachments) is dict and len(attachments) == 2 and all(
        type(envelope.get(key)) is dict and type(envelope[key].get("sha256")) is str for key in ("payload", "signature")
    ), code)
    require(set(attachments) == {envelope[key]["sha256"] for key in ("payload", "signature")} and
            all(type(item) is str and re.fullmatch(r"(?:[0-9a-f]{2})+", item) for item in attachments.values()), code)
    decoded = {pin: bytes.fromhex(item) for pin, item in attachments.items()}
    for key in ("payload", "signature"):
        attachment_bytes(envelope[key], decoded)
    return envelope, decoded


def reward_policy(procedure, plan=None):
    """Bind a fixed-N procedure and its explicit witness plan before registration.

    This policy identifies a general campaign. A policy from a different
    protocol cannot be reused by changing only its campaign declaration.
    """
    return identity({
        "format": REWARD_POLICY_FORMAT,
        "procedure": identity(procedure),
        "confirmation_word_plan": plan,
    })


def _registrations(con, procedure, campaign, plan, before):
    """Bind the entire frozen roster to registration events preceding the witness."""
    frozen = con.execute("SELECT declaration FROM fixed_n_protocol WHERE singleton=1").fetchone()
    require(frozen is not None and frozen[0] == canonical(campaign), "CONFIRMATION_WORD_CAMPAIGN")
    generation = con.execute(
        "SELECT declaration FROM lineage_generations WHERE generation=?", (campaign["generation"],),
    ).fetchone()
    require(generation is not None and raw_digest(generation[0]) == campaign["generation"]
            and decode(generation[0]).get("reward_policy") == reward_policy(procedure, plan),
            "CONFIRMATION_WORD_PLAN_REQUIRED")
    campaign_id = identity(campaign)
    samples = [row for partition in ("fit", "calibration", "confirmation")
               for row in procedure["sample_identities"][partition]]
    rows = con.execute(
        "SELECT seq, payload FROM audit WHERE kind='fixed-n-run-registered' ORDER BY seq"
    ).fetchall()
    require(len(rows) == len(samples) and
            len(rows) == campaign["stopping"]["sample_size"], "CONFIRMATION_WORD_ROSTER")
    for index, (sample, (sequence, raw)) in enumerate(zip(samples, rows, strict=True)):
        row = decode(raw)
        require(sequence < before and row["sample_index"] == index and row["protocol"] == campaign_id
                and row["generation"] == campaign["generation"] and row["run_id"] == sample["record_id"]
                and row["specimen"] == sample["specimen_identity"], "CONFIRMATION_WORD_ROSTER")


def _request(procedure, campaign, plan, registration_head):
    return {
        "format": "scicert-confirmation-word-origin-request/1",
        "campaign_sha256": identity(campaign), "procedure_sha256": identity(procedure),
        "generation_sha256": campaign["generation"],
        "word_origin_plan": plan, "registration_head": registration_head,
        "confirmation_sample_sha256": identity(procedure["sample_identities"]["confirmation"]),
        "word_count": len(procedure["sample_identities"]["confirmation"]),
    }


def _before_opening(con, before):
    require(con.execute(
        "SELECT 1 FROM audit WHERE seq < ? AND kind IN "
        "('training-exposure-recorded','fixed-n-run-exposed','fixed-n-outcome-recorded','fixed-n-campaign-sealed')",
        (before,),
    ).fetchone() is None, "CONFIRMATION_WORD_OPENING_ORDER")


def pending_request(ledger, procedure, campaign, plan):
    """Read the unopened registered prefix. A response becomes stale if it moves."""
    with ledger.read_transaction() as con:
        return _pending(con, procedure, campaign, plan)


def _pending(con, procedure, campaign, plan):
    audit = audit_chain(con)
    _registrations(con, procedure, campaign, plan, audit["events"])
    _before_opening(con, audit["events"])
    require(con.execute("SELECT 1 FROM audit WHERE kind=?", (EVENT,)).fetchone() is None,
            "CONFIRMATION_WORD_ALREADY_WITNESSED")
    return _request(procedure, campaign, plan, audit["head"])


def _checked_body(authority, request, envelope, attachments, *, max_age):
    require(type(envelope) is dict and envelope.get("signer_id") == authority.issuer,
            "CONFIRMATION_WORD_SIGNER")
    subject = identity(request)
    unavailable = authority.trust.withdrawn | authority.trust.advisories
    require({identity(envelope), request["campaign_sha256"], request["procedure_sha256"],
             request["registration_head"]}.isdisjoint(unavailable), "CONFIRMATION_WORD_WITHDRAWN")
    body = verify_attestation(
        envelope, attachments, authority.trust.issuers, subject=subject, purpose="origin",
        evaluation_time=authority.now, max_age=max_age, withdrawn=unavailable,
    )
    require(type(body) is dict and set(body) == {"format", "request_sha256", "words"}
            and body["format"] == "scicert-confirmation-word-origin-transcript/1"
            and body["request_sha256"] == subject and type(body["words"]) is list
            and len(body["words"]) == request["word_count"]
            and all(word is None or (type(word) is str and WORD.fullmatch(word)) for word in body["words"]),
            "CONFIRMATION_WORD_TRANSCRIPT")
    require(attachment_bytes(envelope["payload"], attachments) == canonical(body), "CONFIRMATION_WORD_TRANSCRIPT")
    return body


def _receipt(event, request, envelope, body):
    return {
        "format": "scicert-confirmation-word-origin-receipt/1",
        "event": event, "request_sha256": identity(request),
        "transcript_sha256": identity(body), "attestation_sha256": identity(envelope),
        "issuer": request["word_origin_plan"]["issuer"],
        "source_sha256": request["word_origin_plan"]["source_sha256"],
        "issued_at": envelope["issued_at"], "confirmation_slots": len(body["words"]),
        "unavailable_slots": sum(word is None for word in body["words"]),
        "independent_issuer_verified": True, "uniform_word_independence_established": False,
    }


def record(ledger, procedure, campaign, plan, authority, local_issuers, envelope, attachments):
    """Commit the independently signed transcript before opening any observation."""
    require(plan == authority.plan(local_issuers), "CONFIRMATION_WORD_AUTHORITY")
    with ledger.transaction() as con:
        request = _pending(con, procedure, campaign, plan)
        body = _checked_body(authority, request, envelope, attachments, max_age=authority.max_age)
        event = append_event(con, EVENT, {
            "envelope": envelope,
            "body": body,
            "signature": attachment_bytes(envelope["signature"], attachments).hex(),
            "registered_at": authority.now,
        })
        return body["words"], _receipt(event, request, envelope, body)


def _confirmation_openings(con, sequence, outcomes):
    expected = {row["record_id"]: row["encoding_digest"] for row in outcomes}
    exposed, completed = {}, set()
    for position, kind, raw in con.execute(
        "SELECT seq,kind,payload FROM audit WHERE kind IN "
        "('fixed-n-run-exposed','fixed-n-outcome-recorded') ORDER BY seq"
    ):
        row = decode(raw)
        record_id = row["run_id"]
        if record_id not in expected:
            continue
        require(position > sequence, "CONFIRMATION_WORD_OPENING_ORDER")
        if kind == "fixed-n-run-exposed":
            require(row["partition"] == "confirmation" and record_id not in exposed,
                    "CONFIRMATION_WORD_OPENING_ORDER")
            exposed[record_id] = row["run"]
        else:
            require(exposed.get(record_id) == row["run"] and record_id not in completed
                    and row["reward_id"] == expected[record_id], "CONFIRMATION_WORD_OUTCOME_BINDING")
            completed.add(record_id)
    require(completed == expected.keys(), "CONFIRMATION_WORD_OUTCOME_BINDING")


def _replay_originals(con, procedure, campaign, plan, authority, local_issuers, outcomes):
    rows = con.execute("SELECT seq, previous, payload, digest FROM audit WHERE kind=?", (EVENT,)).fetchall()
    if plan is None:
        require(authority is None and not rows, "CONFIRMATION_WORD_PLAN_REQUIRED")
        return None, {}
    require(isinstance(authority, ConfirmationWordAuthority) and plan == authority.plan(local_issuers),
            "CONFIRMATION_WORD_AUTHORITY")
    audit_chain(con)
    require(len(rows) == 1, "CONFIRMATION_WORD_WITNESS_REQUIRED")
    sequence, previous, payload, event = rows[0]
    _registrations(con, procedure, campaign, plan, sequence)
    _before_opening(con, sequence)
    request = _request(procedure, campaign, plan, previous)
    retained = decode(payload)
    require(type(retained) is dict and set(retained) == {"envelope", "body", "signature", "registered_at"}
            and type(retained["signature"]) is str and re.fullmatch(r"[0-9a-f]{128}", retained["signature"]),
            "CONFIRMATION_WORD_HISTORY")
    envelope, body = retained["envelope"], retained["body"]
    require(type(envelope) is dict and all(type(envelope.get(key)) is dict
                and type(envelope[key].get("sha256")) is str for key in ("payload", "signature")),
            "CONFIRMATION_WORD_HISTORY")
    attachments = {envelope["payload"]["sha256"]: canonical(body),
                   envelope["signature"]["sha256"]: bytes.fromhex(retained["signature"])}
    checked = _checked_body(authority, request, envelope, attachments, max_age=None)
    require(type(retained["registered_at"]) is int and envelope["issued_at"] <= retained["registered_at"] <= authority.now
            and event not in (authority.trust.withdrawn | authority.trust.advisories), "CONFIRMATION_WORD_HISTORY")
    require(len(checked["words"]) == len(outcomes), "CONFIRMATION_WORD_OUTCOME_BINDING")
    for word, row in zip(checked["words"], outcomes, strict=True):
        draw = row["history_draw"]
        if word is None:
            require(row["status"] == "FAILED" and draw is None, "CONFIRMATION_WORD_OUTCOME_BINDING")
        else:
            require(row["status"] == "COMPLETED" and type(draw) is dict and draw.get("uniform_u64_be") == word,
                    "CONFIRMATION_WORD_OUTCOME_BINDING")
    _confirmation_openings(con, sequence, outcomes)
    receipt = _receipt(event, request, envelope, checked)
    return receipt, {"request": canonical(request), "transcript": attachments[envelope["payload"]["sha256"]]}


def replay(con, procedure, campaign, plan, authority, local_issuers, outcomes):
    """Authenticate the committed words and compare every ordered confirmation outcome."""
    receipt, _ = _replay_originals(con, procedure, campaign, plan, authority, local_issuers, outcomes)
    return receipt
