"""Assess a model-conditional historical posterior under calibrated fossil observation laws.

A fixed family reserves risk for every eligible calibration attempt, including
attempts that produce no usable result. The custodian attests the complete run
and earliest outcome access. Timestamps, trial independence and transfer of the
response law to the named deposits remain scientific or organizational premises.
"""
from fractions import Fraction
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import attachment_bytes, verify_attestation
from ..evidence.calibrated_fossil_history import PINS, REQUEST
from ..language.v1 import modules, scientific
from ..language.v1.ast import LanguageError
from ..numerics.rational import format_q, probability, rational
from .gates import gate
from .trust_snapshot import TrustSnapshot

METHOD = "source-calibrated-fossil-history/v1"
FORMAT = "scicert-fossil-history-use-criterion/1"
FAMILY = "scicert-fossil-calibration-selection-family/1"
POSTERIOR = "conditional-target-posterior-at-least"
AMBIGUITY = "opposite-posterior-preferences-in-calibrated-set"
MEDIA = {role:"application/vnd.scicert.fossil-" + role for role in ("review", "allocation", "origin")}
TARGET = {"claim", "intended_use", "taxon", "regime", "target_history", "chronology", "prior", "procedure",
          "calibration_plan", "calibration_register", "calibration_risk", "metric", "threshold"}
_SCOPE = {"historical_occurrence_established":False, "structural_nonidentification_established":False,
          "physical_qualification_established":False, "prospective_holdout_performance_established":False,
          "training_admission_authorized":False, "checkpoint_promotion_authorized":False}


def _fields(doc, expected):
    require(type(doc) is dict and doc.keys() == set(expected), "FOSSIL_REQUIREMENT_FIELDS")


def _pin(value):
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value), "FOSSIL_REQUIREMENT_DIGEST")
    return value


def _raw(files, identity):
    raw = files.get(_pin(identity))
    require(type(raw) is bytes, "FOSSIL_REQUIREMENT_ORIGINAL_MISSING")
    require(raw_digest(raw) == identity, "FOSSIL_REQUIREMENT_ORIGINAL_CHANGED")
    return raw


def requirement_id(criterion):
    return "fossil:" + raw_digest(criterion)[7:]


def family_id(family):
    return "fossil-family:" + raw_digest(family)[7:]


def approval_statement(criterion, role):
    require(role in ("adopter","reviewer"), "FOSSIL_REQUIREMENT_ROLE")
    return {"format":"scicert-fossil-history-use-approval/1", "method":METHOD, "criterion":raw_digest(criterion),
            "role":role, "action":"ADOPT_SCOPED_CRITERION" if role == "adopter" else "ACCEPT_SCOPED_CRITERION"}


def allocation_statement(family):
    return {"format":"scicert-fossil-calibration-family-lock/1", "family":raw_digest(family),
            "all_selectable_calibration_procedures_listed":True, "one_attempt_per_plan":True,
            "roster_and_allocations_locked_before_any_outcome_access":True}


def origin_statement(family, plan, register, first_access_at, sealed_at):
    return {"format":"scicert-fossil-calibration-origin/1", "family":raw_digest(family), "calibration_plan":plan,
            "complete_calibration_register":register, "family_first_outcome_access_at":first_access_at,
            "sealed_at":sealed_at, "single_prespecified_attempt":True, "all_attempted_opportunities_reported":True}


def _signed(envelope, files, trust, now, age, signer, purpose, subject, roots):
    issuers = trust.issuers
    require(type(signer) is str and signer in issuers and type(envelope) is dict and envelope.get("signer_id") == signer,
            "FOSSIL_REQUIREMENT_SIGNER")
    require(issuers[signer]["valid_from"] <= now <= issuers[signer]["valid_until"], "FOSSIL_REQUIREMENT_EXPIRED")
    for field in ("payload", "signature"):
        require(type(envelope.get(field)) is dict and type(envelope[field].get("sha256")) is str, "FOSSIL_REQUIREMENT_SIGNATURE")
    body = verify_attestation(envelope, files, issuers, subject=subject, purpose=purpose, evaluation_time=now,
                              max_age=age, withdrawn=trust.withdrawn | trust.advisories)
    key = raw_digest(bytes.fromhex(issuers[signer]["public_key"]))
    roots.update((key, signer, raw_digest(canonical(envelope)), envelope["payload"]["sha256"], envelope["signature"]["sha256"],
                  digest({"kind":"attestation", "schema_version":"0.2", "payload":envelope})))
    return body, key


def _risk(family_raw, criterion, envelopes, files, trust, now, age, roots):
    family = decode(family_raw)
    _fields(family, ("format","intended_use","allocator","custodian","plans"))
    target = criterion["target"]
    require(family["format"] == FAMILY and family["intended_use"] == target["intended_use"], "FOSSIL_RISK_FAMILY_SCOPE")
    plans = family["plans"]
    require(type(plans) is dict and 1 <= len(plans) <= 256, "FOSSIL_RISK_ROSTER")
    total = Fraction()
    for plan, amount in plans.items():
        _pin(plan)
        risk = rational(amount, 128)
        require(0 < risk < 1, "FOSSIL_RISK_ALLOCATION")
        total += risk
        require(total.denominator.bit_length() <= Limits().input_integer_bits, "FOSSIL_RISK_PRECISION")
    selected, register = target["calibration_plan"], target["calibration_register"]
    require(plans.get(selected) == target["calibration_risk"] and total < 1, "FOSSIL_RISK_ALLOCATION")
    roots.update(plans)
    body, allocation_key = _signed(envelopes["allocation"], files, trust, now, age, family["allocator"], "risk-allocation",
                                   raw_digest(family_raw), roots)
    require(body == allocation_statement(family_raw), "FOSSIL_RISK_UNCOMMITTED")
    body, origin_key = _signed(envelopes["origin"], files, trust, now, age, family["custodian"], "origin", register, roots)
    require(type(body) is dict and allocation_key != origin_key, "FOSSIL_RISK_CUSTODY")
    first, sealed = body.get("family_first_outcome_access_at"), body.get("sealed_at")
    require(type(first) is int and type(sealed) is int and envelopes["allocation"]["issued_at"] < first <= sealed <=
            envelopes["origin"]["issued_at"] <= envelopes["review"]["issued_at"], "FOSSIL_RISK_ACCESS_ORDER")
    require(body == origin_statement(family_raw, selected, register, first, sealed), "FOSSIL_RISK_CUSTODY")
    return {"family":raw_digest(family_raw), "allocated_plans":plans, "family_risk_upper":format_q(total),
            "selected_plan":selected, "selected_register":register, "family_first_outcome_access_at":first}


def _recompute(subject, target, files):
    _fields(subject, ("source","dependencies","binding","request","originals","checker_build"))
    for k, limit in (("dependencies", modules.MAX_MODULES-1), ("originals", scientific.MAX_ATTACHMENTS)):
        roster = subject[k]
        require(type(roster) is list and len(roster) <= limit and all(_pin(key) for key in roster)
                and roster == sorted(set(roster)), "FOSSIL_REQUIREMENT_ROSTER")
    _pin(subject["checker_build"])
    require(type(subject["binding"]) is str and subject["binding"].strip(), "FOSSIL_REQUIREMENT_BINDING")
    module = scientific.bind_source(_raw(files, subject["source"]), dependencies=tuple(_raw(files,key) for key in subject["dependencies"]))
    named = module.binding(subject["binding"])
    require(named.category == "validation" and named.profile == "calibrated_fossil_history", "FOSSIL_REQUIREMENT_BINDING")
    request = _raw(files, subject["request"])
    q = decode(request)
    _fields(q, ("format", *PINS, "regime", "target_history", "risk"))
    require(q["format"] == REQUEST and all(q[k] == target[k] for k in ("calibration_plan","calibration_register","regime","target_history"))
            and q["risk"] == target["calibration_risk"], "FOSSIL_REQUIREMENT_TARGET")
    originals = {k:_raw(files,k) for k in subject["originals"]}
    result = named.verify(attachments=originals, request=request)
    require(result["checker_build"] == subject["checker_build"], "FOSSIL_REQUIREMENT_CHECKER")
    report = result["calibrated_fossil_history"]
    posterior = decode(_raw(originals, q["posterior_request"]))
    require(report["originals"] == subject["originals"] and report["request"] == subject["request"], "FOSSIL_REQUIREMENT_ROSTER")
    require(all(report[k] == target[k] for k in ("chronology","regime","target_history")) and
            posterior["prior"] == target["prior"] and all(report["calibration"][k] == target[k] for k in ("procedure","taxon")) and
            report["calibration"]["risk"] == target["calibration_risk"], "FOSSIL_REQUIREMENT_TARGET")
    return report, raw_digest(canonical(result)), module.module_lock_sha256


def _verdict(report, target):
    threshold = probability(target["threshold"])
    if not report["positive_fit_proved_throughout"]:
        return gate("candidate","UNRESOLVED","Positive conditioning is unproved for part of the calibrated response set")
    lo, hi = (rational(x, Limits().arithmetic_bits) for x in report["target_posterior_outer"])
    if target["metric"] == POSTERIOR:
        if lo >= threshold:
            return gate("candidate","SATISFIED","Every response in the calibrated confidence set meets the conditional posterior criterion")
        if hi < threshold:
            return gate("candidate","VIOLATED","Every response in the calibrated confidence set falls below the conditional posterior criterion")
    else:
        witnesses = report["witnesses"]
        if all(k in witnesses for k in ("lower","upper")):
            low, high = (rational(witnesses[k]["target_posterior"], Limits().arithmetic_bits) for k in ("lower","upper"))
            if low < threshold < high:
                return gate("candidate","SATISFIED","Two admissible joint response laws place the conditional posterior on opposite sides of the threshold")
        if hi <= threshold or lo >= threshold:
            return gate("candidate","VIOLATED","The calibrated response set cannot exhibit opposite preferences at this threshold")
    return gate("candidate","UNRESOLVED","Posterior bounds and attainable witnesses leave the registered comparison open")


def assess_evidence(verifier, spec, ref, policy, attachments, trust, now):
    selection = {}
    try:
        require(type(trust) is TrustSnapshot and trust.fresh(now, spec["max_age_seconds"]), "FOSSIL_REQUIREMENT_EXPIRED")
        age = spec["max_age_seconds"]
        ev = verifier.payload(ref)
        require(ev["evidence_type"] == "calibration" and ev["observations"] == [] and
                ev["claim"] == spec["required_statement"] and ev["scope"] == policy["intended_use"] and ev["protocol"]["kind"] == "attestation",
                "FOSSIL_REQUIREMENT_SCOPE")
        ids = spec["requirement_ids"]
        by_kind = {}
        for value in ids:
            require(type(value) is str and re.fullmatch(r"(fossil|fossil-family):[0-9a-f]{64}",value), "FOSSIL_REQUIREMENT_UNREGISTERED")
            name, suffix = value.split(":")
            by_kind[name] = "sha256:" + suffix
        require(len(ids) == 2 and set(by_kind) == {"fossil","fossil-family"}, "FOSSIL_REQUIREMENT_UNREGISTERED")
        refs = ev["artifacts"]
        files = {r["sha256"]:attachment_bytes(r,attachments) for r in refs}
        require(len(files) == len(refs), "FOSSIL_REQUIREMENT_ROSTER")
        envelopes = {"adoption":verifier.payload(ev["protocol"])}
        for role, media in MEDIA.items():
            tagged = [r["sha256"] for r in refs if r["media_type"] == media]
            require(len(tagged) == 1, "FOSSIL_REQUIREMENT_AUTHORITY")
            envelopes[role] = decode(files[tagged[0]])
        for field in ("payload", "signature"):
            item = envelopes["adoption"][field]
            files[item["sha256"]] = attachment_bytes(item,attachments)
        attachment_bytes(ev["limitations"],attachments)
        criterion = _raw(files,by_kind["fossil"])
        doc = decode(criterion)
        _fields(doc, ("format","family","subject","target","adopter","reviewer","valid_from","valid_until"))
        require(doc["format"] == FORMAT and doc["family"] == by_kind["fossil-family"], "FOSSIL_REQUIREMENT_UNREGISTERED")
        require(type(doc["valid_from"]) is int and type(doc["valid_until"]) is int and 0 <= doc["valid_from"] <= now <= doc["valid_until"],
                "FOSSIL_REQUIREMENT_EXPIRED")
        target = doc["target"]
        _fields(target, TARGET)
        require(target["claim"] == ev["claim"]["digest"] and target["intended_use"] == ev["scope"]["digest"] and
                target["metric"] in (POSTERIOR,AMBIGUITY), "FOSSIL_REQUIREMENT_SCOPE")
        for key in ("chronology","prior","procedure","calibration_plan","calibration_register"):
            _pin(target[key])
        for key in ("taxon","regime","target_history"):
            require(type(target[key]) is str and target[key].strip() == target[key] and target[key], "FOSSIL_REQUIREMENT_TARGET")
        require(0 < probability(target["calibration_risk"]) < 1, "FOSSIL_RISK_ALLOCATION")
        probability(target["threshold"])
        roots = set(verifier.graph.order(ref)) | set(files) | set(ids) | {ev["limitations"]["sha256"]}
        keys = set()
        for role, label, purpose in (("adopter","adoption","protocol-commitment"),("reviewer","review","review")):
            body, key = _signed(envelopes[label],files,trust,now,age,doc[role],purpose,raw_digest(criterion),roots)
            require(body == approval_statement(criterion,role), "FOSSIL_REQUIREMENT_SIGNATURE")
            keys.add(key)
        require(len(keys) == 2 and envelopes["adoption"]["issued_at"] <= envelopes["review"]["issued_at"], "FOSSIL_REQUIREMENT_AUTHORITY")
        allocation = _risk(_raw(files,doc["family"]),doc,envelopes,files,trust,now,age,roots)
        require(not roots.intersection(trust.withdrawn | trust.advisories), "FOSSIL_REQUIREMENT_WITHDRAWN")
        # An unusable scientific comparison still exposes an authenticated
        # attempt. Retain it for contradiction and family-wide spending checks.
        selection = {"calibration_selection":allocation}
        report, witness, lock = _recompute(doc["subject"], target, files)
        roots.update((witness, doc["subject"]["checker_build"]))
        if lock is not None:
            roots.add(lock)
        require(not roots.intersection(trust.withdrawn | trust.advisories), "FOSSIL_REQUIREMENT_WITHDRAWN")
        verdict = _verdict(report,target)
        comparison = verdict["state"]
        require("maximum_risk" in policy, "FOSSIL_POLICY_RISK_REQUIRED")
        if rational(allocation["family_risk_upper"]) > probability(policy["maximum_risk"]):
            verdict = gate("candidate","INADMISSIBLE","The complete declared selection family exceeds the adopted risk budget")
        return {**verdict, "method":METHOD, "criterion":raw_digest(criterion), "target":target, "recomputed_witness":witness,
                "subject":doc["subject"], "scientific_comparison_state":comparison, "calibration_selection":allocation, "authority_dependencies":sorted(roots),
                "posterior_outer":report["target_posterior_outer"], "positive_conditioning_uniform":report["positive_fit_proved_throughout"],
                "witnesses":report["witnesses"], "assumptions":report["assumptions"],
                "risk_scope":"simultaneous calibration coverage conditional on independent reference opportunities, valid response-law transfer and complete attested selection family",
                "selected_requirement_satisfied":verdict["state"] == "SATISFIED", **_SCOPE}
    except (VerificationError, LanguageError) as error:
        state = "INADMISSIBLE"
        if error.code in ("FOSSIL_REQUIREMENT_EXPIRED","STALE_ATTESTATION"):
            state = "STALE"
        elif error.code in ("FOSSIL_REQUIREMENT_ORIGINAL_MISSING","ATTACHMENT_MISSING"):
            state = "MISSING"
        return {**gate("candidate",state,error.code), "method":METHOD, "selected_requirement_satisfied":False, **selection, **_SCOPE}


def compose(allocations):
    """Each complete family costs its entire union bound, even for one published slot."""
    families = {a["family"] for a in allocations}
    first_access = {a["family_first_outcome_access_at"] for a in allocations}
    bindings = {(a["selected_plan"],a["selected_register"]) for a in allocations}
    plans = {p for p,_ in bindings}
    if len(families) != 1 or len(first_access) != 1 or len(bindings) != len(plans):
        return Fraction(1), gate("mandatory.fossil-selection-family","INADMISSIBLE",
                                 "Fossil candidates conflict about the complete selection family, origin or unique calibration attempt")
    # Equal family digests bind exactly the same finite roster and spending.
    return rational(allocations[0]["family_risk_upper"]), None
