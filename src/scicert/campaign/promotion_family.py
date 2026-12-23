"""Prospective finite allocation across named promotion campaigns in one store.

The independent allocator fixes the complete roster before any first freeze.
Each adopter signs its membership in those exact original bytes. Allocation is
irrevocable, including for unused campaigns, failed tests, and withdrawals.
"""
from fractions import Fraction

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational

FORMAT = "scicert-cross-campaign-promotion-risk/1"
ALLOCATE = "RESERVE_PROMOTION_FAMILY"
JOIN = "ENROLL_PROMOTION_CAMPAIGN"
SCHEMA = (
    "CREATE TABLE IF NOT EXISTS promotion_risk_family (singleton INTEGER PRIMARY KEY CHECK(singleton=1), "
    "id TEXT UNIQUE NOT NULL, declaration BLOB NOT NULL, approval BLOB NOT NULL, last_event_at INTEGER NOT NULL)",
    "CREATE TABLE IF NOT EXISTS promotion_risk_members (ordinal INTEGER PRIMARY KEY, "
    "campaign TEXT UNIQUE NOT NULL, first_protocol BLOB NOT NULL, enrollment BLOB NOT NULL)",
)


def enrollment_subject(family_digest, ordinal, campaign):
    """Subject of the campaign adopter's protocol-commitment signature."""
    return raw_digest(canonical({"family":family_digest, "ordinal":ordinal, "campaign":campaign, "action":JOIN}))


def _parse(raw):
    from .promotion import _digest, _fields, _name
    require(type(raw) is bytes and 0 < len(raw) <= 65536, "PROMOTION_FAMILY_BYTES")
    doc = decode(raw)
    _fields(doc, ("format","family","allocator","alpha","reserved_at","campaigns"), "PROMOTION_FAMILY_FIELDS")
    require(doc["format"] == FORMAT and type(doc["reserved_at"]) is int and doc["reserved_at"] >= 0,
            "PROMOTION_FAMILY_DECLARATION")
    _name(doc["family"])
    _name(doc["allocator"])
    require(0 < rational(doc["alpha"],128) < 1, "PROMOTION_FAMILY_ALPHA")
    roster = doc["campaigns"]
    require(type(roster) is list and 2 <= len(roster) <= 64, "PROMOTION_FAMILY_ROSTER")
    total = Fraction()
    for row in roster:
        _fields(row, ("campaign","adopter","weight","first_protocol_sha256"), "PROMOTION_FAMILY_MEMBER")
        _name(row["campaign"])
        _name(row["adopter"])
        _digest(row["first_protocol_sha256"])
        w = rational(row["weight"], 128)
        require(0 < w <= 1, "PROMOTION_FAMILY_WEIGHT")
        total += w
    for field in ("campaign","first_protocol_sha256"):
        require(len({r[field] for r in roster}) == len(roster), "PROMOTION_FAMILY_DUPLICATE")
    require(total <= 1, "PROMOTION_FAMILY_OVERSPENT")
    return doc


def _family(con):
    row = con.execute("SELECT id,declaration,approval FROM promotion_risk_family WHERE singleton=1").fetchone()
    if row is None:
        require(con.execute("SELECT 1 FROM promotion_risk_members LIMIT 1").fetchone() is None,
                "PROMOTION_FAMILY_HISTORY")
        return None
    key, raw, approval = row
    require(raw_digest(raw) == key, "PROMOTION_FAMILY_HISTORY")
    return key, _parse(raw), decode(approval)


def _share(doc, member):
    return format_q(rational(doc["alpha"],128) * rational(member["weight"],128))


def _allocated(doc):
    return sum((rational(doc["alpha"],128) * rational(m["weight"],128) for m in doc["campaigns"]), Fraction())


def _original(doc, member, raw, trust):
    from .promotion import _protocol, _roles
    require(type(raw) is bytes and raw_digest(raw) == member["first_protocol_sha256"],
            "PROMOTION_FAMILY_ORIGINAL")
    p = _protocol(raw)
    seq = p.get("paired_skill_test", {}).get("campaign_risk")
    require(p["campaign"] == member["campaign"] and p["adopter"] == member["adopter"] and
            seq is not None and seq["index"] == 1 and seq["familywise_alpha"] == _share(doc,member),
            "PROMOTION_FAMILY_ENROLLMENT")
    _independent(doc["allocator"], p, trust)
    _roles(p, trust)
    return p


def _independent(allocator, protocol, trust):
    issuers = trust.issuers
    roles = [protocol[k] for k in ("adopter","producer","evaluator","reviewer")]
    require(allocator in issuers and all(i in issuers for i in roles) and
            all(issuers[i]["public_key"] != issuers[allocator]["public_key"] for i in roles),
            "PROMOTION_FAMILY_INDEPENDENCE")


def reserve(gate, raw, attestation, attachments, *, enrollments, trust, now, max_age):
    """Reserve every share atomically. enrollments maps campaign to (original bytes, adopter envelope)."""
    from . import decision_fit, decision_study
    from .promotion import _signed
    gate._fresh(trust, now, max_age)
    doc, key = _parse(raw), raw_digest(raw)
    require(type(enrollments) is dict and set(enrollments) == {m["campaign"] for m in doc["campaigns"]},
            "PROMOTION_FAMILY_ROSTER")
    approved = _signed(key, doc["allocator"], "risk-allocation", ALLOCATE, attestation, attachments, trust, now, max_age)
    members = []
    for i, m in enumerate(doc["campaigns"], 1):
        value = enrollments[m["campaign"]]
        require(type(value) in (list,tuple) and len(value) == 2, "PROMOTION_FAMILY_ENROLLMENT")
        original, envelope = value
        p = _original(doc, m, original, trust)
        witness = _signed(enrollment_subject(key,i,m["campaign"]), m["adopter"], "protocol-commitment",
                          JOIN, envelope, attachments, trust, now, max_age)
        require(envelope["issued_at"] <= doc["reserved_at"], "PROMOTION_FAMILY_ORDER")
        members.append((i, m["campaign"], original, canonical(witness), p))
    require(attestation["issued_at"] <= doc["reserved_at"], "PROMOTION_FAMILY_ORDER")
    with gate._transaction() as con:
        current = _family(con)
        if current is None:
            require(now == doc["reserved_at"], "PROMOTION_FAMILY_ORDER")
            require(con.execute("SELECT 1 FROM promotion_freezes WHERE "
                                "json_type(CAST(receipt AS TEXT), '$.campaign_risk.registered_family') IS NOT NULL LIMIT 1"
                                ).fetchone() is None, "PROMOTION_FAMILY_HISTORY")
            for _, campaign, _, _, p in members:
                require(con.execute("SELECT 1 FROM promotion_freezes WHERE campaign=? LIMIT 1",
                                    (campaign,)).fetchone() is None, "PROMOTION_FAMILY_LATE")
                decision_study.check_risk_enrollment(con, p)
                if "decision_transfer" in p:
                    decision_fit.promotion_binding(gate, p, trust, now, max_age, cutoff=doc["reserved_at"])
                gate._confirmation(con, p, trust)
            con.execute("INSERT INTO promotion_risk_family VALUES (1,?,?,?,?)", (key,raw,canonical(approved),now))
            con.executemany("INSERT INTO promotion_risk_members VALUES (?,?,?,?)", (m[:4] for m in members))
        else:
            require(current[0] == key and current[2] == approved, "PROMOTION_FAMILY_RESET")
            recorded = con.execute("SELECT * FROM promotion_risk_members ORDER BY ordinal").fetchall()
            require(recorded == [m[:4] for m in members], "PROMOTION_FAMILY_RETRY")
        deps = authority(con, key, trust, now, lineage=gate.lineage)
        return {"family":doc["family"], "family_digest":key, "reserved_at":doc["reserved_at"],
                "familywise_alpha":doc["alpha"], "allocated_alpha":format_q(_allocated(doc)),
                "authority_dependencies":sorted(deps),
                "campaign_allocations":[{"campaign":m["campaign"],"ordinal":i,"campaign_alpha":_share(doc,m)}
                                        for i,m in enumerate(doc["campaigns"],1)]}


def _scientific_roots(con, p, trust, lineage, cutoff):
    roots = {p["baseline"], p["candidate"]}
    from .decision_transfer import custody_checkpoint
    from .promotion import original_dependencies
    roots.update(original_dependencies(p))
    if "confirmation" in p:
        require(lineage is not None, "PROMOTION_CONFIRMATION_LEDGER_REQUIRED")
        for case in p["confirmation"]["cases"]:
            proof = lineage._promotion_commitment(
                con, case["holdout"], trust, checkpoint=custody_checkpoint(p), generation=p["confirmation"]["generation"],
                suite_digest=p["suite_digest"], source=case["source"], evaluator=p["evaluator"], agent=p["producer"],
                cutoff=cutoff)
            roots.update(proof["authority_dependencies"])
    return roots


def authority(con, key, trust, now, *, lineage, protocol=None):
    """Recheck every original and every signature under the currently supplied trust policy."""
    from .promotion import _authority_dependencies, _restore, _signed, identity
    family = _family(con)
    require(family is not None and family[0] == key, "PROMOTION_FAMILY_HISTORY")
    _, doc, approval = family
    require(now >= doc["reserved_at"], "PROMOTION_FAMILY_ORDER")
    def recheck(witness, subject, signer, purpose, action):
        envelope, attachments = _restore(witness)
        _signed(subject, signer, purpose, action, envelope, attachments, trust, now, None)
        require(envelope["issued_at"] <= doc["reserved_at"], "PROMOTION_FAMILY_ORDER")
        return _authority_dependencies(witness)
    deps = {key, doc["family"]} | recheck(approval,key,doc["allocator"],"risk-allocation",ALLOCATE)
    rows = con.execute("SELECT ordinal,campaign,first_protocol,enrollment FROM promotion_risk_members "
                       "ORDER BY ordinal").fetchall()
    require(len(rows) == len(doc["campaigns"]), "PROMOTION_FAMILY_HISTORY")
    for i, (member, row) in enumerate(zip(doc["campaigns"], rows), 1):
        ordinal, campaign, original, witness = row
        require((ordinal,campaign) == (i,member["campaign"]), "PROMOTION_FAMILY_HISTORY")
        p = _original(doc, member, original, trust)
        deps.update((raw_digest(original),identity(p),p["suite_digest"],p["harness_digest"],
                     p["adopter"],p["producer"],p["evaluator"],p["reviewer"]))
        deps.update(_scientific_roots(con, p, trust, lineage, doc["reserved_at"]))
        deps.update(recheck(decode(witness),enrollment_subject(key,i,campaign),p["adopter"],"protocol-commitment",JOIN))
    if protocol is not None:
        _independent(doc["allocator"], protocol, trust)
    require(not deps.intersection(trust.withdrawn), "PROMOTION_FAMILY_WITHDRAWN")
    return deps


def allocation(con, p, sequence, original):
    """Recover the fixed share independently of cached comparison receipts."""
    family = _family(con)
    if family is None:
        return None
    key, doc, _ = family
    for i, member in enumerate(doc["campaigns"],1):
        if member["campaign"] != p["campaign"]:
            continue
        require(sequence is not None and sequence["familywise_alpha"] == _share(doc,member)
                and p["adopter"] == member["adopter"], "PROMOTION_FAMILY_ENROLLMENT")
        if sequence["index"] == 1:
            require(type(original) is bytes and raw_digest(original) == member["first_protocol_sha256"],
                    "PROMOTION_FAMILY_ORIGINAL")
        return {"family":doc["family"],"family_digest":key,"reserved_at":doc["reserved_at"],"ordinal":i,
                "campaign_count":len(doc["campaigns"]),"familywise_alpha":doc["alpha"],"weight":member["weight"],
                "campaign_alpha":_share(doc,member),"first_protocol_sha256":member["first_protocol_sha256"],
                "allocation_scope":"all and only campaigns in the original roster of this store",
                "conditional_fwer_upper_bound":format_q(_allocated(doc)),
                "unallocated_alpha":format_q(rational(doc["alpha"],128) - _allocated(doc)),
                "sampling_premise":"each true-null local p-value is superuniform conditional on all prior family information",
                "joint_sampling_premise_established":False,"external_attempt_completeness_established":False}
    return None


def audit(gate, key, *, trust, now, max_age):
    """Export the exact signed originals after checking the independently selected family digest."""
    gate._fresh(trust, now, max_age)
    with gate._transaction() as con:
        deps = authority(con,key,trust,now,lineage=gate.lineage)
        raw, approval = con.execute("SELECT declaration,approval FROM promotion_risk_family WHERE id=?", (key,)).fetchone()
        rows = con.execute("SELECT ordinal,campaign,first_protocol,enrollment FROM promotion_risk_members ORDER BY ordinal")
        return {"family_digest":key, "declaration_bytes":raw, "signed_allocation":decode(approval),
                "members":[{"ordinal":i,"campaign":name,"first_protocol_bytes":original,"signed_enrollment":decode(join)}
                           for i,name,original,join in rows], "authority_dependencies":sorted(deps)}


def advance(con, campaign, now):
    """Maintain the enrolled family's logical clock within the writing transaction."""
    if con.execute("SELECT 1 FROM promotion_risk_members WHERE campaign=?", (campaign,)).fetchone():
        row = con.execute("UPDATE promotion_risk_family SET last_event_at=? WHERE singleton=1 AND last_event_at<=?",
                          (now,now))
        require(row.rowcount == 1, "PROMOTION_FAMILY_BACKDATED_EVENT")
