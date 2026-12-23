"""Reopen the prospective law and intended use for a held-out generation member."""

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.geolean_handoff_common import LIMITS
from ..evidence.scientific_chain_replay import _premise_digests


LAW = "scicert-empirical-generation-acquisition-law/1"
INTENDED_USE = "scicert-empirical-generation-intended-use/1"
_LAW_CODE = "EMPIRICAL_GENERATION_MEMBER_ACQUISITION_LAW"
_INTENT_CODE = "EMPIRICAL_GENERATION_MEMBER_INTENDED_USE"
_METHODS = {
    "dated-chronology": (
        "chronology_observations", ("model", "time_axis", "calibration"),
        "dated_controls", "control_id", ("depth", "calibration_group", "source_likelihood_digest", "dependence"),
    ),
    "fossil-observations": (
        "fossil_observations", ("model", "observation_processes", "taxonomic_model", "prediction_coverage"),
        "observations", "observation_id", ("process_id", "specimen_group", "site_group", "source_family",
                                           "deposit", "laboratory", "instrument", "preservation_regime", "dependence"),
    ),
}
_REWARD_FIELDS = ("request_digest", "required_profile", "required_backend", "required_kernel_scope", "credit_scope",
                  "ceilings", "resource_budget")


def _project(value, names):
    require(type(value) is dict and set(names) <= value.keys(), _LAW_CODE)
    return {name: value[name] for name in names}


def project_acquisition_law(source_raw):
    """Prepare the exact declared method and record support without measurement values."""
    source = decode(source_raw, LIMITS)
    root = _project(source, ("request", *[row[0] for row in _METHODS.values()]))
    request = _project(root["request"], ("request_id", "study_sampling"))
    models, roster = {}, []
    for role, (section, method_fields, record_key, id_key, context_fields) in _METHODS.items():
        model = _project(root[section], method_fields)
        require(_project(model["model"], ("study_sampling",))["study_sampling"] == request["study_sampling"],
                _LAW_CODE)
        models[role] = raw_digest(canonical(model, LIMITS))
        records = _project(root[section], (record_key,))[record_key]
        require(type(records) is list and 0 < len(records) <= 32, _LAW_CODE)
        for original in records:
            identity = _project(original, (id_key, "partition"))
            require(type(identity[id_key]) is str and identity[id_key]
                    and identity["partition"] in ("calibration", "withheld"), _LAW_CODE)
            roster.append({"role": role, "record_id": identity[id_key], "partition": identity["partition"],
                           "method_context": _project(original, context_fields)})
    roster.sort(key=lambda row: (row["role"], row["record_id"]))
    require(len(roster) <= 32 and len({(row["role"], row["record_id"]) for row in roster}) == len(roster), _LAW_CODE)
    return {"format": LAW, "task_id": request["request_id"], "study_sampling": request["study_sampling"],
            "measurement_model_sha256": models, "roster": roster}


def project_intended_use(design, reward):
    """State the target and reward limits a study owner adopts prospectively."""
    return {"format": INTENDED_USE, "task_id": design["task_id"], "target": design["target"],
            "study_sampling": design["study_sampling"], "conditional_premises": design["conditional_premises"],
            "reward_policy": {name: reward[name] for name in _REWARD_FIELDS}}


def review_adopted_member_policy(law_raw, intent_raw, *, source_raw, design, design_roster, reward, unavailable):
    """Check the exact policy selected by the signed design before detached evidence is opened."""
    law = project_acquisition_law(source_raw)
    require(canonical(decode(law_raw, LIMITS), LIMITS) == canonical(law, LIMITS)
            and (law["task_id"], law["study_sampling"]) == (design["task_id"], design["study_sampling"])
            and {(row["role"], row["record_id"]): row["partition"] for row in law["roster"]} == design_roster,
            _LAW_CODE)
    require(canonical(decode(intent_raw, LIMITS), LIMITS) == canonical(project_intended_use(design, reward), LIMITS),
            _INTENT_CODE)
    require(_premise_digests(law).isdisjoint(unavailable), _LAW_CODE + "_RESTRICTED")
    return {"status": "SCOPED_PROSPECTIVE_BINDING_CHECKED", "authority": "HOLDOUT_ASSESSMENT_WITHOUT_UPDATE",
            "measurement_model_sha256": law["measurement_model_sha256"],
            "physical_acquisition_independence_established": False}
