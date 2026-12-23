"""Bind the original observation, predictions and warrant for each historical exclusion."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .historical_identification import verify_historical_identification

REQUEST = "scicert-historical-identification-warrant-request/1"
MEASUREMENT = "scicert-historical-discriminating-measurement/1"
PREDICTION = "scicert-historical-discriminating-prediction/1"
WARRANT = "scicert-historical-exclusion-warrant/1"
RESULT = "scicert-historical-identification-warrant-result/1"
_PREFIX = "HISTORICAL_IDENTIFICATION_WARRANT"


def verify_adopted_historical_identification(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Reopen all discriminator attachments and recompute the conditional identified set."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_REQUEST"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    pin = raw_digest(request)
    blocked = set(restricted)
    require(pin == adopted_digest and pin not in blocked, code)
    selected = fields(decode(request, limits), ("format", "candidate", "discriminators"), code)
    require(selected["format"] == REQUEST, code)
    read = original_reader(attachments.__getitem__, blocked | {pin}, prefix=_PREFIX)

    def original(ref):
        digest = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return digest, read(digest, ref["bytes"])

    def bound_document(ref, expected_digest, expected, diagnostic):
        digest, raw = original(ref)
        require(digest == expected_digest and canonical(decode(raw, limits), limits) == canonical(expected, limits),
                diagnostic)
        return digest

    candidate_pin, raw = original(selected["candidate"])
    candidate = decode(raw, limits)
    require(type(candidate) is dict and "target_transport" not in candidate, _PREFIX + "_OBSERVATIONAL_SCOPE")
    # Coherent world and interval semantics are owned by the existing historical reader.
    finding = verify_historical_identification(candidate, attachments=attachments, budget=budget)
    require(finding["causal_argument"] == "none/v1", _PREFIX + "_OBSERVATIONAL_SCOPE")
    observations = {row["observation_id"]: row for row in candidate["discriminating_observations"]}
    worlds = {row["world_id"]: row for row in candidate["worlds"]}
    chosen = fields(selected["discriminators"], observations, _PREFIX + "_ROSTER")
    model = candidate["model"]
    scope = {"model_sha256": model["source_digest"], "target_sha256": raw_digest(canonical(model["target"], limits))}
    baseline = {model["source_digest"], model["target"]["source_digest"],
                *finding["baseline_observation_source_digests"],
                *(digest for world in worlds.values() for digest in world["assumptions"].values())}
    require(candidate_pin not in baseline, _PREFIX + "_ALIAS")
    for digest in baseline:
        read(digest)
    occupied = baseline | {candidate_pin, pin}
    releases, acquisitions = [], set()

    for name, observation in observations.items():
        selection = fields(chosen[name], ("measurement", "acquisition", "predictions", "exclusion"), _PREFIX + "_ROSTER")
        acquisition, _ = original(selection["acquisition"])
        measurement = bound_document(selection["measurement"], observation["source_digest"], {
            "format": MEASUREMENT, "scope": scope, "observation_id": name,
            "observed_value": observation["observed_value"], "observation_error": observation["observation_error"],
            "acquisition": selection["acquisition"],
        }, _PREFIX + "_MEASUREMENT")
        predictions = fields(selection["predictions"], worlds, _PREFIX + "_ROSTER")
        prediction_pins = {}
        for world_id, world in worlds.items():
            value = world["predictions"][name]
            prediction_pins[world_id] = bound_document(predictions[world_id], value["source_digest"], {
                "format": PREDICTION, "scope": scope, "observation_id": name,
                "world_id": world_id, "history_id": world["history_id"], "assumptions": world["assumptions"],
                "predicted_value": value["predicted_value"], "prediction_error": value["prediction_error"],
            }, _PREFIX + "_PREDICTION")
        exclusion = bound_document(selection["exclusion"], observation["exclusion_assumption_digest"], {
            "format": WARRANT, "method": "closed-interval-disjointness/v1", "scope": scope,
            "observation_id": name, "measurement_sha256": measurement, "predictions": prediction_pins,
        }, _PREFIX + "_EXCLUSION")
        resources = {measurement, exclusion, *prediction_pins.values()}
        require(len(resources) == len(worlds) + 2
                and resources.isdisjoint(occupied | acquisitions | {acquisition}) and acquisition not in occupied,
                _PREFIX + "_ALIAS")
        # A common acquisition may supply multiple selected markers. Distinct
        # marker rows never confer additional independent-sample authority.
        occupied.update(resources)
        acquisitions.add(acquisition)
        releases.append({"observation_id": name, "measurement_sha256": measurement,
                         "acquisition_sha256": acquisition, "predictions": prediction_pins,
                         "exclusion_sha256": exclusion})

    return {
        "format": RESULT, "status": "OPEN", "request_sha256": pin, "candidate_sha256": candidate_pin, "scope": scope,
        "retained_worlds": finding["retained_worlds"],
        "identified_target_values": [format_q(value) for value in finding["identified_target_values"]],
        "target_identification": finding["target_identification"], "mechanism_selection": finding["mechanism_selection"],
        "nonempty_world_class": finding["nonempty_world_class"], "discriminator_releases": releases,
        "excluded_worlds": {world["world_id"]: world["excluded_by"]
                            for world in finding["worlds"] if world["excluded_by"]},
        "qualification_status": "NOT_QUALIFIED", "empirical_causal_identification_established": False,
    }
