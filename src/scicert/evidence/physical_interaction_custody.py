"""Authenticate independent original specimen and instrument records for a source trace."""

from collections.abc import Mapping

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..policy.trust_snapshot import TrustSnapshot
from .geolean_handoff_common import LIMITS, authenticate, fields, original_reader
from .physical_interaction import review_physical_interaction
from .statistical_decision_review import _reserve, _signers


SELECTION = "scicert-physical-interaction-custody-selection/1"
CAPTURE = "scicert-physical-interaction-custody-capture/1"
SPECIMEN_LOG = "scicert-physical-interaction-specimen-log/1"
INSTRUMENT_LOG = "scicert-physical-interaction-instrument-log/1"
OPERATOR = "scicert-physical-interaction-custody-origin/1"
OBSERVER = "scicert-physical-interaction-custody-review/1"
RESULT = "scicert-physical-interaction-custody-review-result/1"
_CODE = "PHYSICAL_INTERACTION_CUSTODY"
_LOG_PINS = ("specimen_log_sha256", "instrument_log_sha256")
_BINDINGS = ("source_sha256", "contract_sha256", "trace_sha256")
_ATTEMPTS = ("request_sha256", "operation", "apparatus_revision", "specimen_sha256", "specimen_revision", "children")


def custody_statement(capture_sha256, *, operator_attestation_sha256=None):
    """Prepare the exact detached statement for either enrolled authority."""
    if operator_attestation_sha256 is None:
        return {"format": OPERATOR, "capture_sha256": capture_sha256}
    return {"format": OBSERVER, "capture_sha256": capture_sha256,
            "operator_attestation_sha256": operator_attestation_sha256}


def _compare_logs(capture, report, read):
    specimen_pin, instrument_pin = (capture[key] for key in _LOG_PINS)
    scope = {key: capture[key] for key in ("interaction_selection_sha256", "apparatus_sha256", "lease_sha256")}
    specimen_log = fields(decode(read(specimen_pin, LIMITS.bytes), LIMITS),
                          ("format", *scope, "apparatus_revision", "specimens", "attempts"),
                          _CODE + "_SPECIMEN_LOG")
    instrument_log = fields(decode(read(instrument_pin, LIMITS.bytes), LIMITS),
                            ("format", *scope, "acquisitions"), _CODE + "_INSTRUMENT_LOG")
    attempts, acquisitions = [], []
    for attempt in report["attempts"]:
        resolution = attempt.get("reconciliation")
        effective = resolution or attempt
        attempts.append({
            **{key: attempt[key] for key in _ATTEMPTS},
            "original_status": attempt["status"], "original_outcome_sha256": attempt["outcome_sha256"],
            "original_apparatus_record_sha256": attempt.get("apparatus_record_sha256"),
            "terminal_status": effective["status"], "consumed": effective.get("consumed"),
            "reconciliation_sha256": resolution["reconciliation_sha256"] if resolution is not None else None,
            "resolved_outcome_sha256": resolution["outcome_sha256"] if resolution is not None else None,
            "resolved_apparatus_record_sha256": (
                resolution["apparatus_record_sha256"] if resolution is not None else None
            ),
        })
        if attempt["operation"] != "assay":
            continue
        acquisition = attempt["acquisition_id"]
        checked = report["acquisitions"][acquisition]
        measurement = checked["measurement_sha256"]
        reading = decode(read(measurement, LIMITS.bytes), LIMITS)["reading_sha256"] if measurement is not None else None
        acquisitions.append({
            "acquisition_id": acquisition, "request_sha256": attempt["request_sha256"],
            "specimen_sha256": attempt["specimen_sha256"], "status": effective["status"],
            "measurement_sha256": measurement, "reading_sha256": reading, "value": checked.get("value"),
            "unit": checked.get("unit"),
        })

    expected_specimens = {"format": SPECIMEN_LOG, **scope, "apparatus_revision": report["apparatus_revision"],
                          "attempts": attempts, "specimens": report["specimens"]}
    expected_acquisitions = {"format": INSTRUMENT_LOG, **scope, "acquisitions": acquisitions}
    require(canonical(specimen_log, LIMITS) == canonical(expected_specimens, LIMITS), _CODE + "_SPECIMEN_LOG")
    require(canonical(instrument_log, LIMITS) == canonical(expected_acquisitions, LIMITS), _CODE + "_INSTRUMENT_LOG")


def review_observation_custody(selection, *, adopted_sha256, interaction, interaction_sha256, candidate,
                               attachments, trust, now, max_age, compiled_limits):
    """Verify signed custody and compare original state records without dispatching apparatus."""
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    require(type(selection) is bytes and raw_digest(selection) == adopted_sha256
            and type(interaction) is bytes and raw_digest(interaction) == interaction_sha256
            and isinstance(attachments, Mapping), _CODE + "_SELECTION")
    chosen = fields(decode(selection, LIMITS), ("format", "capture_sha256", "operator", "observer",
                                               "operator_attestation_sha256", "observer_attestation_sha256"),
                    _CODE + "_SELECTION")
    require(chosen["format"] == SELECTION, _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    read = original_reader(attachments.__getitem__, blocked, prefix=_CODE)
    capture_pin, origin_pin, review_pin = (chosen[key] for key in (
        "capture_sha256", "operator_attestation_sha256", "observer_attestation_sha256",
    ))
    fields(candidate, ("checker_build", "registry_digest"), _CODE + "_CANDIDATE")
    occupied = {trust.identity(), *candidate.values()}
    _reserve([adopted_sha256, interaction_sha256, capture_pin, origin_pin, review_pin], occupied, _CODE)
    capture = fields(decode(read(capture_pin, LIMITS.bytes), LIMITS), (
        "format", "candidate", "interaction_selection_sha256", *_BINDINGS, "apparatus_sha256", "lease_sha256",
        *_LOG_PINS, "opened_at", "closed_at",
    ), _CODE + "_CAPTURE")
    opened, closed = capture["opened_at"], capture["closed_at"]
    require(capture["format"] == CAPTURE and capture["candidate"] == candidate
            and capture["interaction_selection_sha256"] == interaction_sha256
            and type(opened) is int and type(closed) is int and 0 <= opened <= closed <= now,
            _CODE + "_CAPTURE")
    _reserve([*(capture[key] for key in _BINDINGS), capture["apparatus_sha256"], capture["lease_sha256"],
              *(capture[key] for key in _LOG_PINS)], occupied, _CODE)
    require(occupied.isdisjoint(blocked), _CODE + "_RESTRICTED")
    operator, observer = chosen["operator"], chosen["observer"]
    _signers(trust, [operator], [observer], _CODE)
    require(all(trust.issuers[issuer]["valid_from"] <= now <= trust.issuers[issuer]["valid_until"]
                for issuer in (operator, observer)), _CODE + "_ISSUERS")
    observed, origin = authenticate(
        origin_pin, custody_statement(capture_pin), signer=operator, purpose="origin", subject=capture_pin,
        trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE,
    )
    reviewed, independent = authenticate(
        review_pin, custody_statement(capture_pin, operator_attestation_sha256=origin_pin), signer=observer,
        purpose="review", subject=capture_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied,
        prefix=_CODE,
    )
    require(closed <= observed <= reviewed, _CODE + "_CHRONOLOGY")
    report = review_physical_interaction(interaction, adopted_sha256=interaction_sha256, attachments=attachments,
                                         unavailable=blocked, trust=trust, now=now, max_age=max_age,
                                         compiled_limits=compiled_limits)
    contract = decode(read(report["contract_sha256"], LIMITS.bytes), LIMITS)
    require(all(report[key] == capture[key] for key in (*_BINDINGS, "lease_sha256"))
            and contract["apparatus_sha256"] == capture["apparatus_sha256"], _CODE + "_CONTEXT")
    _compare_logs(capture, report, read)
    return {
        **report, "custody_authenticated": True,
        "observed_custody": {
            "format": RESULT, "selection_sha256": adopted_sha256, "capture_sha256": capture_pin,
            "apparatus_sha256": capture["apparatus_sha256"], **{key: capture[key] for key in _LOG_PINS},
            "opened_at": opened, "closed_at": closed,
            "operator": {"issuer": operator, "issued_at": observed, **origin},
            "observer": {"issuer": observer, "issued_at": reviewed, **independent},
        },
    }
