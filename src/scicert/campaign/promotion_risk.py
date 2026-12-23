"""Prospective summable testing levels across every frozen comparison in a campaign."""
from . import promotion_family
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational

RULE = "campaign-alpha-over-i-times-i-plus-one/v1"


def validate(plan):
    sequence = plan["campaign_risk"]
    require(type(sequence) is dict and set(sequence) in ({"rule", "familywise_alpha", "index"},
            {"rule", "familywise_alpha", "index", "shared_family"})
            and sequence["rule"] == RULE, "PROMOTION_CAMPAIGN_RISK")
    if "shared_family" in sequence:
        from .promotion import _digest
        _digest(sequence["shared_family"])
        require("finite_panel" in plan,"SHARED_RISK_PANEL_REQUIRED")
    level = rational(sequence["familywise_alpha"], 128)
    index = sequence["index"]
    require(0 < level < 1 and type(index) is int and 1 <= index <= 2**31, "PROMOTION_CAMPAIGN_RISK")
    require(rational(plan["alpha"], 128) == level / (index * (index+1)), "PROMOTION_CAMPAIGN_TEST_LEVEL")


def enrollment(con, p, *, stored=False, original=None):
    """Allocate a signed local level, or rederive its original position in the immutable freeze log."""
    sequence = p.get("paired_skill_test", {}).get("campaign_risk")
    if stored and sequence and sequence["index"] == 1:
        row = con.execute("SELECT protocol FROM promotion_freezes WHERE id=?", (raw_digest(canonical(p)),)).fetchone()
        require(row is not None, "PROMOTION_CAMPAIGN_RISK_HISTORY")
        original = row[0]
    family = promotion_family.allocation(con, p, sequence, original)
    reservation = con.execute("SELECT enrollment,comparisons FROM promotion_risk_campaigns WHERE campaign=?",
                              (p["campaign"],)).fetchone()
    if reservation is None:
        if sequence is None:
            return None
        require(not stored and not con.execute("SELECT 1 FROM promotion_freezes WHERE campaign=? LIMIT 1",
                                               (p["campaign"],)).fetchone(), "PROMOTION_CAMPAIGN_RISK_ENROLLMENT")
        require(sequence["index"] == 1, "PROMOTION_CAMPAIGN_RISK_ORDER")
        first_id = raw_digest(canonical(p))
    else:
        first_id, comparisons = reservation
        row = con.execute("SELECT protocol FROM promotion_freezes WHERE id=? AND campaign=?",
                          (first_id,p["campaign"])).fetchone()
        require(row is not None, "PROMOTION_CAMPAIGN_RISK_HISTORY")
        if family:
            require(raw_digest(row[0]) == family["first_protocol_sha256"], "PROMOTION_FAMILY_ORIGINAL")
        original = decode(row[0])
        require(raw_digest(canonical(original)) == first_id, "PROMOTION_CAMPAIGN_RISK_HISTORY")
        enrolled = original.get("paired_skill_test", {}).get("campaign_risk")
        require(enrolled is not None and sequence is not None and enrolled["index"] == 1
                and enrolled["familywise_alpha"] == sequence["familywise_alpha"]
                and enrolled.get("shared_family") == sequence.get("shared_family")
                and enrolled["rule"] == sequence["rule"] and original["adopter"] == p["adopter"],
                "PROMOTION_CAMPAIGN_RISK_ENROLLMENT")
        if stored:
            row = con.execute("SELECT ordinal FROM promotion_risk_comparisons WHERE protocol=? AND campaign=?",
                              (raw_digest(canonical(p)), p["campaign"])).fetchone()
            require(row == (sequence["index"],) and row[0] <= comparisons, "PROMOTION_CAMPAIGN_RISK_HISTORY")
        else:
            require(sequence["index"] == comparisons+1, "PROMOTION_CAMPAIGN_RISK_ORDER")
    level = rational(sequence["familywise_alpha"],128)
    index = sequence["index"]
    return {**sequence, **({"registered_family":family} if family else {}), "campaign":p["campaign"], "enrollment":first_id, "adopter":p["adopter"],
            "local_alpha":p["paired_skill_test"]["alpha"], "cumulative_alpha_allocated":format_q(level*index/(index+1)),
            "remaining_alpha":format_q(level/(index+1)),
            "sampling_premise":"each true-null p-value is superuniform conditional on prior campaign information",
            "joint_sampling_premise_established":False, "cross_campaign_control_established":False}


def record(con, protocol, allocation):
    campaign, index = allocation["campaign"], allocation["index"]
    if index == 1:
        con.execute("INSERT INTO promotion_risk_campaigns VALUES (?,?,0)", (campaign, protocol))
    advanced = con.execute("UPDATE promotion_risk_campaigns SET comparisons=? WHERE campaign=? AND comparisons=?",
                           (index, campaign, index-1))
    require(advanced.rowcount == 1, "PROMOTION_CAMPAIGN_RISK_ORDER")
    con.execute("INSERT INTO promotion_risk_comparisons VALUES (?,?,?)", (campaign,index,protocol))
