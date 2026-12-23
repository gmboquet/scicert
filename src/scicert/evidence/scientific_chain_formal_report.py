"""Project the checked original chain into GeoLean's conditional report wire."""

from ..core.codec import canonical
from ..core.errors import require
from ..numerics.rational import format_q, rational


_CHANNEL_ORDER = ("numerical", "closure", "chronology", "measurement", "sampling", "structural")
_CODE = "SCIENTIFIC_CHAIN_FORMAL_REPORT"


def _measured_row(role, record, key):
    return {
        "role": role, "record_id": record[key], "partition": record["partition"],
        "measurement_replayed": record.get("measurement_values_replayed", False),
        "content_digests": record.get("acquisition_content_digests", []),
    }


def _forcing_row(original_stages, checked_stages, row):
    stage, micro = (row[key] for key in ("stage_index", "micro_state_index"))
    start = rational(original_stages[stage]["start"])
    count = checked_stages[stage]["micro_steps"]
    time = start + (checked_stages[stage]["end_time"] - start) * micro / count
    return {
        "stage_index": stage, "micro_state_index": micro, "time": format_q(time),
        "fast_state": format_q(row["fast_state"]), "mapped_forcing": format_q(row["mapped_forcing"]),
        "source_digest": row["derived_observation_source_digest"],
    }


def compare_conditional_report(reported, *, source, outcome, physics, dated, calibrated, fossil, identification):
    """Require exact agreement on the formal report supported by the selected proof profile."""
    target, enclosure = outcome["target"], outcome["identified_target_enclosure"]
    width = outcome["identified_target_width"]
    usefulness = ("EMPTY" if width is None else
                  "WITHIN_LIMIT" if outcome["task_useful_accuracy_met"] else "OVER_WIDE")
    acquisitions = [
        _measured_row(role, row, key)
        for role, key, rows in (
            ("dated-chronology", "control_id", dated["dated_controls"]),
            ("fossil-observations", "observation_id", fossil["observations"]),
        )
        for row in rows
    ]
    recovered = []
    for row in fossil["observations"]:
        likelihood = row["observed_interval_probability"]
        recovered.append({
            "record_id": row["observation_id"], "compatible": row["compatible"],
            "observed_count_interval": row["observed_count_interval"],
            "support_mass": None if likelihood is None else format_q(likelihood),
            "classification_compatible": row["classification_compatible"],
        })
    original_stages, checked_stages = source["coupled_physics"]["stages"], physics["stage_bounds"]
    affine_checked = physics["status"] == "BOUND_VERIFIED"
    expected = {
        "status": outcome["status"], "resolution": outcome["resolution"], "request_id": outcome["request_id"],
        "study_sampling": outcome["study_sampling"], "target_id": target["target_id"], "horizon_id": target["horizon_id"],
        "horizon": {edge: format_q(target[edge]) for edge in ("start", "end")},
        "branch_digests": outcome["supporting_document_digests"],
        "shared_error_groups": list(dict.fromkeys(
            outcome["uncertainties"][channel]["shared_error_group"] for channel in _CHANNEL_ORDER
        )),
        "inverse_forcing": _forcing_row(original_stages, checked_stages, outcome["forcing_map"]["inverse_state"]),
        "held_out_forcing": _forcing_row(original_stages, checked_stages, outcome["forcing_map"]["held_out_state"]),
        "affine_accuracy_checked": affine_checked,
        "trajectory_error": format_q(physics["trajectory_error"]) if affine_checked else None,
        "dated_controls_compatible": dated["all_controls_compatible"],
        "calibration_supports_inference": calibrated,
        "fossil_observations": recovered,
        "baseline_worlds": identification["baseline_compatible_worlds"],
        "retained_worlds": outcome["retained_worlds"],
        "target_enclosure": None if enclosure is None else {edge: format_q(enclosure[edge]) for edge in ("lower", "upper")},
        "target_width": None if width is None else format_q(width),
        "maximum_useful_width": format_q(outcome["maximum_useful_width"]),
        "target_usefulness": usefulness,
        "acquisitions": acquisitions,
        "unmet_obligations": outcome["unmet_obligations"],
        "requested_scope": source["reward"]["requested_scope"],
        "requested_eligible": outcome["requested_reward_eligible"],
        "eligible_scopes": outcome["reward_eligibility"],
    }
    if "climate_proxy" in source:
        records = [row for row in outcome["verified_acquisition_records"] if row["role"] == "climate-proxy"]
        require(len(records) == 1 and records[0]["measurement_values_replayed"] is True, _CODE + "_CLIMATE_PROXY")
        proxy = records[0]
        identity = {name: proxy[name] for name in ("record_id", "partition", "content_digests")}
        acquisitions.append({"role": "climate-proxy", **identity, "measurement_replayed": True})
        expected["climate_proxy"] = {
            **identity,
            **{name: proxy["measurement"][name] for name in ("support", "time_unit", "time_datum", "age")},
            "observed_model_interval": {edge: format_q(proxy["observed_model_interval"][edge])
                                        for edge in ("lower", "upper")},
        }
    if "propagated_forcing_target" in outcome:
        from ..core.scientific_chain_observation_kernel import _project_forcing, project_target_readout
        from .scientific_chain_semantic import _json

        forcing_transport = _project_forcing(outcome)
        if "window" in forcing_transport:
            forcing_transport["window"]["stages"] = outcome["forcing_map"]["held_out_state"]["window_stage_enclosures"]
        expected["forcing_transport"] = _json(forcing_transport)
        expected["propagated_target"] = _json(project_target_readout(outcome))
    require(type(reported) is dict and reported.keys() == expected.keys(), _CODE + "_FIELDS")
    for field, value in expected.items():
        require(canonical(reported[field]) == canonical(value), _CODE + "_MISMATCH", path=field)
