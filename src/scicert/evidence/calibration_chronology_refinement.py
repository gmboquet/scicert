"""Refine the joint normalized window masses before weighting or conditioning."""
from ..core.codec import canonical, raw_digest
from ..core.errors import VerificationError, require
from . import calibration_chronology_attainment as attainment, calibration_chronology_posterior as chronology
from . import calibration_mixture_posterior as mixture, coupled_posterior_refinement as refinement
from . import continuous_history as history, finite_world_measurements as model


REQUEST = "scicert-coupled-calibration-mixture-posterior-request/5"
RESULT = "scicert-coupled-calibration-mixture-posterior-result/5"
METHOD = "intersection-of-conditional-calibration-world-window-masses/v1"
BINDING = "JOINT_CHRONOLOGY_REFINEMENT_BINDING"
PHASES = ("coarse", "fine")
_SHARED = ("law", "target_id", "protocol_digest", "physical_model", "originals", "calibrations", "worlds",
           "common_target", "common_measurements", "chronology", "chronology_modes", "event", "withheld_channels",
           "calibration_chains", "calibration_chains_by_calibration", "future_reading", "future_reading_calibrations",
           "calibration_choice_shared_across_readings", "chronology_mode_shared_across_readings", "prior_scope",
           "within_calibration_world_law", "prior_family", chronology.ORDER_QUERY, attainment.FIELD)


def step_counts(doc):
    coarse, fine = (doc[phase + "_steps"] for phase in PHASES)
    require(type(coarse) is int and type(fine) is int and 1 <= coarse < fine <= 4096 and fine % coarse == 0,
            "JOINT_CHRONOLOGY_REFINEMENT_NESTED_STEPS")
    return coarse, fine


def requests(value, doc, budget):
    optional = {"future_reading", chronology.ORDER_QUERY, "prior_family", attainment.FIELD}
    fields = {"format", "protocol_digest", "target_id", "coarse_steps", "fine_steps", "law", "joint_priors", "event",
              "withheld_channels", "chronology"} | (optional & doc.keys())
    model._fields(doc, fields)
    require(doc["format"] == REQUEST and doc["law"] == chronology.LAW
            and all(doc[k] == value[k] for k in ("protocol_digest", "target_id")), BINDING)
    counts = step_counts(doc)
    shared = {k: v for k, v in doc.items() if k not in ("format", "coarse_steps", "fine_steps")}
    return {phase: canonical({**shared, "format": mixture.CHRONOLOGY_REQUEST, "steps": steps}, budget.limits)
            for phase, steps in zip(PHASES, counts, strict=True)}


def _combined(coarse, fine, budget):
    require(all(coarse.get(k) == fine.get(k) for k in _SHARED), BINDING)
    totals, rows = {}, {}
    for calibration in sorted(coarse["calibrations"]):
        rows[calibration] = {}
        for world in sorted(coarse["worlds"]):
            left, right = (x["component_masses"][calibration][world] for x in (coarse, fine))
            require(left.keys() == right.keys() == coarse["chronology_modes"].keys(), BINDING)
            results = rows[calibration][world] = {}
            for mode, cell in sorted(left.items()):
                budget.tick()
                volume = cell["prior_volume_fraction"]
                require(volume == right[mode]["prior_volume_fraction"], BINDING)
                a, b = cell["conditional_masses"], right[mode]["conditional_masses"]
                if a is None or b is None:
                    require(a is b is None, BINDING)
                    joined = None
                else:
                    require(a.keys() == b.keys(), BINDING)
                    joined = {k: refinement._intersection(a[k], b[k], budget) for k in a}
                totals[calibration, world, mode] = joined
                results[mode] = {"prior_volume_fraction": volume, "conditional_masses": None if joined is None else
                                 {k: history._wire(mass) for k, mass in joined.items()}}
    return totals, rows


def evaluate(value, store, request, doc, budget, *, materials=None):
    adopted = requests(value, doc, budget)
    result = {"format": RESULT, "protocol_digest": value["protocol_digest"], "target_id": value["target_id"],
              "law": doc["law"], **({"prior_family": doc["prior_family"]} if "prior_family" in doc else {}),
              "request_sha256": raw_digest(request), "status": "OPEN", "result_kind": "unresolved", "method": METHOD,
              "mesh_inputs": {}, "originals": [], "component_masses": None, "posteriors": None,
              "empirical_prior_or_likelihood_validity_established": False, "discrepancy_probability_law_assumed": False,
              "withheld_observations_used_in_likelihood": False, "causal_identification_established": False,
              "kernel_checked": False, "training_reward_eligible": False}
    if attainment.FIELD in doc:
        result.update({attainment.FIELD: attainment.read_query(doc)}, **attainment.unresolved())
    inputs, size = {}, 0
    try:
        for phase, raw in adopted.items():
            children = {} if materials is not None else None
            steps = doc[phase + "_steps"]
            finding = mixture.evaluate_source(value, store, raw, budget=budget, findings=children)
            digest = raw_digest(raw)
            require(finding["format"] == mixture.CHRONOLOGY_RESULT and finding["steps"] == steps
                    and finding["request_sha256"] == digest, BINDING)
            encoded = canonical(finding, budget.limits)
            summary = {"steps": steps, "request_sha256": digest, "finding_sha256": raw_digest(encoded),
                       "status": finding["status"], "result_kind": finding["result_kind"]}
            result["mesh_inputs"][phase] = summary
            result["originals"] = sorted(set(result["originals"]) | set(finding["originals"]))
            if "diagnostic" in finding:
                error = finding["diagnostic"]
                raise VerificationError(error["code"], error["message"], error["path"])
            size += len(encoded)
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined joint chronology mesh findings")
            summary.update(child_findings=finding["child_findings"], propagated_error_bounds=finding["propagated_error_bounds"])
            inputs[phase] = raw, finding, children
        phase = "intersection"
        coarse, fine = (inputs[mesh][1] for mesh in PHASES)
        totals, rows = _combined(coarse, fine, budget)
        result.update({k: coarse[k] for k in _SHARED if k in coarse})
        result.update({f"{field}_over_priors": None for field in chronology.probability_fields(doc)})
        result["component_masses"] = rows
        priors, _ = chronology._read_priors(doc["joint_priors"], result["calibrations"], result["worlds"],
                                           result["chronology_modes"], budget)
        chronology._publish(doc, result, priors, totals, result["worlds"], result["chronology_modes"], budget)
        canonical(result, budget.limits)
        if materials is not None:
            materials.update(inputs)
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        kept = {k: result[k] for k in ("format", "protocol_digest", "target_id", "request_sha256", "method", "originals",
                                      "law", "prior_family") if k in result}
        return {**kept, "status": error.status, "result_kind": "unresolved", "incomplete_phase": phase,
                "diagnostic": error.diagnostic(), "component_masses": None, "posteriors": None,
                "mesh_inputs": {name: {k: row[k] for k in ("steps", "request_sha256", "finding_sha256", "status", "result_kind")}
                                for name, row in result["mesh_inputs"].items()},
                **({attainment.FIELD: result[attainment.FIELD], **attainment.unresolved()} if attainment.FIELD in result else {})}
