"""Check an independently observed prediction run before opening validation measurements."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, fields
from .workload_measurement import _digest, _protocol, validate_workload_report


INPUT = "scicert-interval-checkpoint-run-input/1"
RUN = "scicert-interval-checkpoint-observed-run/1"
STATEMENT = "scicert-interval-checkpoint-observed-run-statement/1"
_CODE = "LANGUAGE_INTERVAL_CHECKPOINT_EXECUTION"


def checkpoint_run_statement(run_sha256, role):
    """Exact body for the producer origin or the independent observer review."""
    require(_digest(run_sha256) and role in ("producer", "observer"), _CODE + "_STATEMENT")
    return {"format": STATEMENT, "run_sha256": run_sha256, "role": role}


def verify_checkpoint_workload(protocol, report, *, checkpoint, input_pin, implementation, started, finished):
    """Check the cold producer attempt and match its exact output to the checkpoint."""
    protocol_pin = raw_digest(protocol)
    cases = _protocol(protocol, protocol_pin)["cases"]
    require(len(cases) == 1, _CODE + "_WORKLOAD")
    case = cases[0]
    require((case["role"], case["implementation"], case["input"], case["reference"],
             case["sessions"], case["warm_repetitions"]) == ("producer", implementation, input_pin, checkpoint, 1, 0),
            _CODE + "_WORKLOAD")
    measured = validate_workload_report(protocol, adopted_digest=protocol_pin, report=report)
    startup, = measured["startups"]
    attempt, = measured["attempts"]
    require(startup["status"] == "READY" and attempt["status"] == "COMPLETED" and attempt["phase"] == "cold"
            and attempt["result_digest"] == checkpoint and attempt["diagnostic"] is None
            and 0 < attempt["wall_time_ns"] <= attempt["parent_ns"]
            and startup["elapsed_ns"] + attempt["parent_ns"] <= (finished - started + 1) * 1_000_000_000,
            _CODE + "_WORKLOAD")


def verify_checkpoint_execution(selection, *, checkpoint, model, checker, authorities, adoption, calibration,
                                original, witness, occupied, trust, predictions=None):
    """Tie a single measured cold run to the signed pre-acquisition checkpoint."""
    fields(selection, ("run", "implementation_sha256", "observer", "producer_origin", "observer_review"), _CODE)
    implementation, observer = selection["implementation_sha256"], selection["observer"]
    require(_digest(implementation) and _digest(checker), _CODE + "_IMPLEMENTATION")
    issuers, blocked = trust.issuers, trust.withdrawn | trust.advisories
    require(type(observer) is str and observer in issuers, _CODE + "_OBSERVER")
    require_independent_reviewer(issuers, observer, *authorities.values())
    key = issuers[observer]["public_key"]
    require(blocked.isdisjoint({implementation, checker, observer, "issuer:" + observer, key, "issuer-key:" + key,
                                raw_digest(bytes.fromhex(key))}), _CODE + "_RESTRICTED")

    def distinct(reference):
        fields(reference, ("sha256", "bytes"), _CODE + "_ORIGINALS")
        pin = reference["sha256"]
        require(_digest(pin) and pin not in occupied, _CODE + "_ORIGINALS")
        pin, raw = original(reference)
        occupied.add(pin)
        return pin, raw

    run_pin, run_raw = distinct(selection["run"])
    run = fields(decode(run_raw, LIMITS), (
        "format", "checkpoint_sha256", "checker_sha256", "input", "protocol", "report", "started_at", "finished_at",
    ), _CODE + "_RUN")
    require(run["format"] == RUN and run["checkpoint_sha256"] == checkpoint and run["checker_sha256"] == checker,
            _CODE + "_RUN")
    producer = authorities["candidate_producer"]
    started, finished = run["started_at"], run["finished_at"]
    require(type(started) is int and type(finished) is int and calibration
            and max(release["issued_at"] for release in calibration) <= started <= finished <= adoption["issued_at"]
            and all(issuers[signer]["valid_from"] <= started <= finished <= issuers[signer]["valid_until"]
                    for signer in (producer, observer)), _CODE + "_CHRONOLOGY")
    origin = witness(selection["producer_origin"], checkpoint_run_statement(run_pin, "producer"),
                     producer, "origin", run_pin)
    reviewed = witness(selection["observer_review"], checkpoint_run_statement(run_pin, "observer"),
                       observer, "review", run_pin)
    require(finished <= origin["issued_at"] <= reviewed["issued_at"] <= adoption["issued_at"], _CODE + "_CHRONOLOGY")

    station_releases = [release for release in calibration if "station_fit" in release]
    if station_releases:
        require(len(calibration) == 1 and type(station_releases[0]["station_fit"]) is dict,
                _CODE + "_STATION_CALIBRATION")
    model_pin, model_raw = distinct(model)
    input_pin, input_raw = distinct(run["input"])
    station_fit = station_releases[0]["station_fit"] if station_releases else None
    if station_fit is not None:
        from .station_calibration_lineage import station_checkpoint_input

        require(station_fit.get("normalized_source_sha256") == calibration[0]["released_measurements_sha256"],
                _CODE + "_STATION_CALIBRATION")
        expected_input = station_checkpoint_input(model_raw, station_fit, predictions)
    else:
        expected_input = canonical({
            "format": INPUT, "model_sha256": model_pin,
            "calibration_sources": {row["session"]: row["released_measurements_sha256"] for row in calibration},
        }, LIMITS)
    require(input_raw == expected_input, _CODE + "_INPUT")
    protocol_pin, protocol = distinct(run["protocol"])
    report_pin, report = distinct(run["report"])
    verify_checkpoint_workload(protocol, report, checkpoint=checkpoint, input_pin=input_pin,
                               implementation=implementation, started=started, finished=finished)
    return {"status": "AUTHENTICATED_PRE_ADOPTION_CHECKPOINT_OBSERVATION", "run_sha256": run_pin,
            "checkpoint_sha256": checkpoint, "model_sha256": model_pin, "implementation_sha256": implementation,
            "input_sha256": input_pin, "protocol_sha256": protocol_pin, "report_sha256": report_pin,
            "started_at": started, "finished_at": finished, "producer_origin": origin, "observer_review": reviewed,
            **({"station_fit_raw_sources_bound": True} if station_fit is not None else {}),
            "independent_timestamp_established": False, "native_proof_established": False}
