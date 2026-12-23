"""Signed, scoped research dispositions. External hosts retain every side effect."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from threading import RLock

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import attestation_dependencies, attachment_bytes, require_independent_reviewer
from ..language.v1.compiler import canonical, digest
from ..policy.trust_snapshot import TrustSnapshot
from .blind_editors import Access, Proof, _proof
from .promotion import ROLLBACK
from .resources import address, label, natural
from .revision_history import RevisionHistory
from .scientific_decision_inputs import Fit, Selection
from .scientific_matched_decision import Matched, reconcile as reconcile_matched


class Claim(str, Enum):
    MATH = "mathematics"
    FIELD = "field_adequacy"
    REWARD = "reward_eligibility"
    GAIN = "descriptive_gain"
    SUPPORTED = "independent_improvement"
    PROMOTION = "checkpoint_promotion"
    RELEASE = "operational_release"


class Finding(str, Enum):
    ACCEPT = "ACCEPT"
    REJECT = "REJECT"
    OPEN = "UNRESOLVED"


C = Claim
NEEDS = {C.MATH: (), C.FIELD: (C.MATH,), C.REWARD: (C.MATH,), C.GAIN: (),
         C.SUPPORTED: (C.FIELD, C.GAIN), C.PROMOTION: (C.SUPPORTED,),
         C.RELEASE: (C.FIELD, C.PROMOTION)}
# Each listed role identifies an original inspected under the independent signature.
ORIGINALS = {C.MATH: ("statement", "hypotheses", "derivation", "checker"),
             C.FIELD: ("field_observations", "applicability", "uncertainty", "physical_tolerance"),
             C.REWARD: ("fit_policy", "fit_exposure"),
             C.GAIN: ("matched_reference", "observed_effects"),
             C.SUPPORTED: ("precommitment", "independence", "common_support", "power",
                           "simultaneous_intervals", "comparison", "harm_review"),
             C.PROMOTION: ("training_to_source_binding", "checkpoint_regressions"),
             C.RELEASE: ("external_disposition", "operating_envelope", "monitoring", "recovery")}
LIMITED = frozenset((C.FIELD, C.SUPPORTED, C.PROMOTION, C.RELEASE))


@dataclass(frozen=True)
class Charter:
    study: str
    source: str
    producer: str
    # Ordered by Claim. Authority is host-selected, never obtained from the study.
    reviewers: tuple[str, ...]
    # Predeclared maximum increases in signed harm ticks. The rule fixes the units.
    rule: str
    limits: tuple[tuple[str, int], ...]
    campaign: str
    record: str | None = None
    trainer_attempt: str | None = None
    checkpoint: str | None = None
    matched: Matched | None = None

    def body(self):
        require(all(map(address, (self.study, self.source, self.rule)))
                and label(self.producer) and label(self.campaign)
                and all(x is None or address(x) for x in (self.record, self.trainer_attempt, self.checkpoint))
                and (self.checkpoint is None) == (self.trainer_attempt is None)
                and type(self.reviewers) is tuple and len(self.reviewers) == len(Claim)
                and all(map(label, self.reviewers)) and self.producer not in self.reviewers
                and type(self.limits) is tuple and 0 < len(self.limits) <= 128
                and all(label(k) and type(v) is int and abs(v) < 2**60 for k,v in self.limits)
                and len(dict(self.limits)) == len(self.limits), "SCIENCE_CHARTER")
        body = dict(format="scicert-scientific-decisions/1", study=self.study, source=self.source,
                    producer=self.producer, rule=self.rule, campaign=self.campaign, limits=dict(self.limits),
                    reviewers={c.value: name for c, name in zip(Claim, self.reviewers, strict=True)},
                    record=self.record, trainer_attempt=self.trainer_attempt, checkpoint=self.checkpoint)
        if self.matched is not None:
            require(type(self.matched) is Matched, "SCIENCE_MATCHED_ENROLLMENT")
            body["matched"] = self.matched.statement(body["limits"])
        return body


@dataclass(frozen=True)
class Review:
    claim: Claim
    finding: Finding
    expires: int
    originals: tuple[tuple[str, str], ...]
    harms: tuple[tuple[str, int], ...] = ()
    unresolved: tuple[str, ...] = ()
    reason: str = ""

    def validate(self, now):
        require(type(self.claim) is Claim and type(self.finding) is Finding and natural(self.expires)
                and now <= self.expires and type(self.originals) is tuple and type(self.harms) is tuple
                and len(dict(self.originals)) == len(self.originals)
                and dict(self.originals).keys() <= set(ORIGINALS[self.claim])
                and all(address(x) for _, x in self.originals)
                and len(dict(self.harms)) == len(self.harms)
                and all(label(k) and type(v) is int and abs(v) < 2**60 for k,v in self.harms)
                and type(self.unresolved) is tuple and all(map(label, self.unresolved))
                and type(self.reason) is str and 0 < len(self.reason.strip()) <= 1024, "SCIENCE_REVIEW")


def _decision(review, charter, parents, live, matched=None):
    issues = list(review.unresolved)
    if dict(review.originals).keys() != set(ORIGINALS[review.claim]):
        issues.append("ORIGINALS_INCOMPLETE")
    if any(x is None for x in parents.values()):
        issues.append("PREREQUISITE_OPEN")
    harmful = False
    if review.claim is C.SUPPORTED and "matched" in charter:
        if matched is None:
            issues.append("MATCHED_COMPARISON_UNAVAILABLE")
        else:
            issues.extend(matched["supported_issues"])
            harmful = any(row["status"] == "EXCEEDS" for row in matched["guards"].values())
    elif review.claim in LIMITED:
        increments = dict(review.harms)
        if increments.keys() != charter["limits"].keys():
            issues.append("REGRESSION_MEASUREMENTS_INCOMPLETE")
        else:
            harmful = any(increments[name] > max_change for name, max_change in charter["limits"].items())
    if review.claim in (C.REWARD, C.PROMOTION) and (not live or not live["eligible"]):
        issues.append("NO_CURRENT_TRAINING_OR_SELECTION_EVIDENCE")
    if harmful:
        issues.append("REGRESSION_LIMIT_EXCEEDED")
    if review.finding is Finding.REJECT or harmful:
        return Finding.REJECT.value, issues
    if issues or review.finding is Finding.OPEN:
        return Finding.OPEN.value, issues
    return Finding.ACCEPT.value, issues


def _current(events, access, charter, supplied, missing):
    """Walk ancestors in causal order. A later negative finding never revives an earlier approval."""
    latest, rows = {}, []
    denied = access.trust.withdrawn | access.trust.advisories
    for event in events:
        body = event["body"]
        latest[body["statement"]["claim"]] = event["id"]
    good = {}
    for event in events:
        key, body = event["id"], event["body"]
        s = body["statement"]
        name = s["claim"]
        signer = charter["reviewers"][name]
        issuer = access.trust.issuers.get(signer)
        dependencies = set(body["dependencies"]) | {key, body["receipt"], digest(s), charter["source"],
                                                    charter["study"], charter["rule"], *s["originals"].values()}
        issues = []
        if latest[name] != key:
            issues.append("SUPERSEDED")
        if s["disposition"] != Finding.ACCEPT.value:
            issues.append(s["disposition"])
        if access.now > s["expires"] or access.now - s["at"] > access.max_age:
            issues.append("EXPIRED")
        if (not issuer or issuer["public_key"] != body["key"] or "review" not in issuer["purposes"]
                or not issuer["valid_from"] <= access.now <= issuer["valid_until"]):
            issues.append("AUTHORITY_UNAVAILABLE")
        if not issues and missing(s["originals"]):
            issues.append("RECEIPT_UNAVAILABLE")
        if not issues and s.get("matched") is not None and missing({"plan": charter["rule"]}):
            issues.append("MATCHED_PLAN_UNAVAILABLE")
        if denied & dependencies:
            issues.append("WITHDRAWN")
        if any(pin is None or good.get(parent) != pin for parent,pin in s["parents"].items()):
            issues.append("ANCESTOR_UNAVAILABLE")
        if s["live"] is not None:
            now = supplied.get(name)
            if not now or not now["eligible"] or now != s["live"]:
                issues.append("LIVE_EVIDENCE_UNAVAILABLE")
        if not issues:
            good[name] = key
        rows.append(dict(id=key, statement=s, current=not issues, limits=issues))
    return dict(current=good, history=rows, research_available=True, checkpoint_learning_established=False,
                grants_credit=False, authorizes_promotion=False, authorizes_deployment=False)


class Decisions:
    def __init__(self, path, charter, *, read_receipt=None, expected_head=None):
        require(type(charter) is Charter, "SCIENCE_CHARTER")
        self._charter = charter.body()
        require(read_receipt is None or callable(read_receipt), "SCIENCE_DECISION_HOST")
        self._receipts = read_receipt
        self._journal = RevisionHistory(path, self._charter, originals=(), expected_head=expected_head)
        self._lock = RLock()

    @property
    def head(self):
        return self._journal.head

    def _receipt(self, pin):
        # Reader is restricted to enrolled derived evidence, never a reference-opening capability.
        try:
            raw = None if self._receipts is None else self._receipts(pin)
        except FileNotFoundError:
            raw = None
        require(raw is None or type(raw) is bytes and 0 < len(raw) <= 16_000_000 and raw_digest(raw) == pin,
                "SCIENCE_DECISION_RECEIPT")
        return raw

    def _missing(self, originals):
        return any(self._receipt(pin) is None for pin in originals.values())

    def _matched(self, review, report):
        role = "observed_effects" if review.claim is C.GAIN else "comparison"
        pin = dict(review.originals).get(role)
        rule = self._receipt(self._charter["rule"])
        raw = None if pin is None else self._receipt(pin)
        if rule is None or raw is None:
            return None
        matched = reconcile_matched(rule, raw, self._charter)
        if review.claim is C.SUPPORTED:
            gain = report["current"].get(C.GAIN.value)
            prior = next((row["statement"].get("matched") for row in report["history"] if row["id"] == gain), None)
            if prior is None or prior["paired_original"] != matched["paired_original"]:
                matched["supported_issues"].append("MATCHED_GAIN_ORIGINAL_UNBOUND")
        return matched

    def _read(self, access, fit, selection):
        events = self._journal.events()[1:]
        minimum = events[-1]["body"]["statement"]["at"] if events else 0
        require(type(access) is Access and access.head == self.head and type(access.trust) is TrustSnapshot
                and access.trust.fresh(access.now, access.max_age) and access.now >= minimum,
                "SCIENCE_DECISION_CONTEXT")
        live = {}
        for c, obj, expected, field in ((C.REWARD, fit, Fit, "record"),
                                         (C.PROMOTION, selection, Selection, "checkpoint")):
            if obj is not None and self._charter[field] is not None:
                require(type(obj) is expected, "SCIENCE_DECISION_HOST")
                try:
                    live[c.value] = (obj.read(self._charter) if c is C.REWARD else obj.read(self._charter, access))
                except (VerificationError, FileNotFoundError) as error:
                    live[c.value] = dict(eligible=False, diagnostic=getattr(error, "code", "ORIGINAL_UNAVAILABLE"))
        return _current(events, access, self._charter, live, self._missing), live, minimum

    def report(self, *, access, fit=None, selection=None):
        with self._lock:
            report, _, _ = self._read(access, fit, selection)
            return dict(head=self.head, **report)

    def prepare(self, review, *, access, fit=None, selection=None, at=None):
        """Return exactly what the authorized reviewer would sign, retaining unresolved findings."""
        with self._lock:
            require(type(review) is Review, "SCIENCE_REVIEW")
            report, live, minimum = self._read(access, fit, selection)
            review.validate(access.now)
            if at is None:
                at = access.now
            require(natural(at) and minimum <= at <= access.now <= review.expires, "SCIENCE_DECISION_CLOCK")
            parents = {c.value: report["current"].get(c.value) for c in NEEDS[review.claim]}
            name = review.claim.value
            inputs = live.get(name)
            enrolled = "matched" in self._charter and review.claim in (C.GAIN, C.SUPPORTED)
            matched = self._matched(review, report) if enrolled else None
            outcome, issues = _decision(review, self._charter, parents, inputs, matched)
            harms = dict(review.harms)
            if enrolled and review.claim is C.SUPPORTED:
                computed = {} if matched is None else {name: item["worst_ticks"]
                           for name, item in matched["guards"].items() if item["worst_ticks"] is not None}
                require(not harms or harms == computed, "SCIENCE_MATCHED_HARM_SUBSTITUTION")
                harms = computed
            if enrolled and review.claim is C.GAIN:
                if matched is None:
                    issues.append("MATCHED_COMPARISON_UNAVAILABLE")
                elif not any(row["matched_units"] for row in matched["contrasts"]):
                    issues.append("MATCHED_OBSERVATIONS_UNAVAILABLE")
                if issues and outcome == Finding.ACCEPT.value:
                    outcome = Finding.OPEN.value
            if self._missing(dict(review.originals)):
                issues.append("RECEIPT_UNAVAILABLE")
                if outcome == Finding.ACCEPT.value:
                    outcome = Finding.OPEN.value
            dependencies = {self._charter["source"], self._charter["rule"], self._charter["study"],
                            *dict(review.originals).values(), *(inputs or {}).get("dependencies", []),
                            *(matched or {}).get("dependencies", [])}
            if dependencies & (access.trust.withdrawn | access.trust.advisories):
                issues.append("WITHDRAWN")
                if outcome == Finding.ACCEPT.value:
                    outcome = Finding.OPEN.value
            statement = dict(format="scicert-scientific-disposition/1", charter=digest(self._charter),
                             previous=self.head, claim=name, requested=review.finding.value, disposition=outcome,
                             parents=parents, issues=issues, originals=dict(review.originals), live=inputs,
                             reason=review.reason, harms=harms, at=at, expires=review.expires)
            if enrolled:
                statement["matched"] = matched
            return statement

    def record(self, review, statement, *, access, proof, fit=None, selection=None):
        with self._lock:
            require(type(proof) is Proof and type(statement) is dict, "SCIENCE_REVIEW_SIGNATURE")
            s = self.prepare(review, access=access, fit=fit, selection=selection, at=statement.get("at"))
            require(canonical(statement) == canonical(s), "SCIENCE_DISPOSITION_CHANGED")
            signer = self._charter["reviewers"][s["claim"]]
            issuers = access.trust.issuers
            require(self._charter["producer"] in issuers and signer in issuers and issuers[signer]["valid_from"] <= access.now <= issuers[signer]["valid_until"],
                    "SCIENCE_DECISION_AUTHORITY")
            independent = [self._charter["producer"]]
            if review.claim in (C.SUPPORTED, C.RELEASE):
                independent.extend(self._charter["reviewers"][c.value] for c in NEEDS[review.claim])
            require_independent_reviewer(issuers, signer, *independent)
            receipt = _proof(None, access, proof, s, signer, "review", s["at"])
            deps = set(attestation_dependencies(proof.envelope, issuers[signer]))
            deps.update((s["live"] or {}).get("dependencies", []))
            deps.update((s.get("matched") or {}).get("dependencies", []))
            materials = [canonical(proof.envelope)]
            for item in ("payload", "signature"):
                materials.append(attachment_bytes(proof.envelope[item], proof.attachments))
            return self._journal.append("disposition", dict(statement=s, receipt=receipt,
                key=issuers[signer]["public_key"], dependencies=sorted(deps)), *materials)

    def rollback_request(self, *, access, selection, restore, reviewer, reason):
        """Draft for separate CheckpointPromotionGate.rollback review. Does not move the head."""
        with self._lock:
            report, inputs, _ = self._read(access, None, selection)
            chosen = inputs.get(C.PROMOTION.value, {})
            require(any(row["statement"]["claim"] in (C.PROMOTION.value, C.RELEASE.value)
                        and not row["current"] for row in report["history"])
                    and (C.PROMOTION.value not in report["current"] or C.RELEASE.value not in report["current"]),
                    "SCIENCE_ROLLBACK_NO_DISPOSITION")
            require(address(restore) and chosen.get("checkpoint") == self._charter["checkpoint"]
                    and address(chosen.get("checkpoint")) and restore != chosen["checkpoint"]
                    and chosen.get("revision", 0) > 0 and label(reviewer) and type(reason) is str
                    and 0 < len(reason.strip()) <= 512, "SCIENCE_ROLLBACK_REQUEST")
            return {"format": ROLLBACK, "campaign": self._charter["campaign"], "from": chosen["checkpoint"],
                    "to": restore, "revision": chosen["revision"], "reviewer": reviewer, "reason": reason}
