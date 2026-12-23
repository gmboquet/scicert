"""Host-only adapters. No confirmation opening, dataset insertion or checkpoint selection."""
from __future__ import annotations

from dataclasses import dataclass

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..policy.training_admission import validated_admission
from .resources import address
from .trainer_updates import TrainerUpdates


def _pins(value):
    if type(value) is dict:
        for item in value.values():
            yield from _pins(item)
    elif type(value) in (list, tuple):
        for item in value:
            yield from _pins(item)
    elif address(value):
        yield value


@dataclass(frozen=True)
class Fit:
    """The host obtains a fresh capability with TrainingAdmission.admit in the fit partition."""
    row: dict
    capability: object

    def read(self, subject):
        key = self.row["record_digest"]
        receipt = validated_admission(self.capability, key)
        require(raw_digest(canonical(self.row)) == receipt["record_bytes_digest"], "SCIENCE_REWARD_ROW")
        deps = receipt["dependencies"]
        require(subject["source"] in deps["source"] and subject["record"] == key, "SCIENCE_REWARD_SCOPE")
        eligible = (self.row["reward_eligibility"]["eligible"] is True
                    and receipt["custody"]["authenticated_training_exposure"] is True
                    and receipt["generation_lock"]["authenticated_reward_policy"] is True)
        return dict(eligible=eligible, record=key, receipt=receipt["admission_digest"],
                    dependencies=sorted(set(_pins(deps))), credit_issued=False)


@dataclass(frozen=True)
class Selection:
    """Live view of the existing trainer and gate. Supply only from the trusted process."""
    updates: TrainerUpdates
    checkpoints: dict
    ablations: dict

    def read(self, subject, access):
        require(type(self.updates) is TrainerUpdates, "SCIENCE_TRAINER")
        gate = self.updates.gate
        campaign = subject["campaign"]
        options = dict(trust=access.trust, now=access.now, max_age=access.max_age)
        before = gate.current(campaign, **options)
        decisions = gate.decisions(campaign)
        history, reviews = self.updates.release_review(
            campaign, checkpoints=self.checkpoints, ablations=self.ablations, **options)
        head = gate.current(campaign, **options)
        require(before == head and gate.decisions(campaign) == decisions, "SCIENCE_SELECTION_CHANGED")
        attempts = []
        eligible = False
        selected = None
        for record, (_, assessment, failure) in zip(history["attempts"], reviews, strict=True):
            attempt = record["attempt"]
            attempts.append(dict(attempt=attempt, status=record["status"], receipt=record.get("receipt"),
                                 checkpoint=record.get("post"), failure=failure,
                                 decision=None if not assessment else assessment.get("promotion_status")))
            if (record.get("post") != subject["checkpoint"] or attempt != subject["trainer_attempt"]
                    or record["status"] != "completed" or not assessment):
                continue
            require(assessment["attempt"] == attempt, "SCIENCE_WRONG_ATTEMPT")
            matches = [d for d in decisions if d["protocol"] == assessment.get("protocol")
                       and d["candidate"] == subject["checkpoint"] and d["campaign"] == campaign
                       and d["report"] == assessment.get("report") and d["baseline"] == record["pre"]]
            if len(matches) != 1:
                continue
            selected = matches[0]
            eligible = (history["ancestry_current"] is True and head["usable"] is True
                        and head["checkpoint"] == subject["checkpoint"] and head["revision"] == selected["revision"]
                        and selected["status"] == assessment["promotion_status"] == "PROMOTED"
                        and not selected["reasons"]
                        and all(assessment.get(flag) is True for flag in (
                            "currently_selected", "protected_confirmation_checked",
                            "prospective_promotion_roster_matched", "training_protocol_scientific_criteria_established",
                            "evaluation_observations_excluded_from_trainer_materials")))
        return dict(eligible=eligible, checkpoint=head["checkpoint"], revision=head["revision"],
                    current=head["usable"], attempts=attempts,
                    selected=None if selected is None else raw_digest(canonical(selected)),
                    decisions=[dict(candidate=d["candidate"], status=d["status"], revision=d["revision"],
                                    protocol=d["protocol"], receipt=raw_digest(canonical(d))) for d in decisions],
                    dependencies=sorted(set(_pins(selected)) | {subject["checkpoint"], subject["trainer_attempt"]}), learning_established=False)
