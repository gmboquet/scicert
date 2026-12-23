"""Intersect evidence bounds from nested Euler meshes of one original posterior."""
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.closed_intervals import endpoint
from . import continuous_history as history, coupled_chronology_mixture as chronology
from . import coupled_history, finite_world_measurements as model, physical_history_posterior as physical


OPERATOR = "refined_coupled_history_posterior"
REQUEST = "scicert-refined-coupled-history-posterior-request/1"
RESULT = "scicert-refined-coupled-history-posterior-result/1"
METHOD = "intersection-of-fitted-masses-before-normalization/v1"
_SHARED = ("model_digest", "target_id", "physical_model", "target_coordinate", "law",
           "calibrations", "originals", "simulation_digests", "measurement_digests", "chronology_prior",
           "target_event", "withheld_channels", "nuisance_axes", "instruments")
_MASS_FIELDS = {"evidence": "evidence", "event": "event_mass", "complement": "complement_mass"}


def _adopt(value, request, budget):
    doc = decode(request, budget.limits)
    model._fields(doc, ("format", "model_digest", "target_id", "coarse_steps", "fine_steps",
                        "law", "history_priors", "event", "withheld_channels", "chronology_prior"))
    require(doc["format"] == REQUEST and doc["law"] == chronology.CHRONOLOGY_LAW
            and all(doc[k] == value[k] for k in ("model_digest", "target_id")), "COUPLED_POSTERIOR_REFINEMENT_REQUEST")
    coarse, fine = doc["coarse_steps"], doc["fine_steps"]
    require(type(coarse) is int and type(fine) is int and 1 <= coarse < fine <= 4096 and fine % coarse == 0,
            "COUPLED_POSTERIOR_REFINEMENT_NESTED_STEPS")
    shared = {k: v for k, v in doc.items() if k not in ("format", "coarse_steps", "fine_steps")}
    requests = {
        phase: canonical({**shared, "format": coupled_history.CHRONOLOGY_REQUEST, "steps": count}, budget.limits)
        for phase, count in (("coarse", coarse), ("fine", fine))
    }
    return doc, requests


def mesh_report(child, encoded):
    target_errors = {
        name: {field: child["ode_traces"][world["dynamics"]]["target"][field]
               for field in ("solver_error", "chronology_error", "structural_error")}
        for name, world in child["histories"].items()
    }
    fields = ("originals", "request_sha256", "steps", "result_kind", "target_event_probability_over_priors",
              "propagated_error_bounds")
    return {**{key: child[key] for key in fields}, "finding_sha256": raw_digest(encoded),
            "target_error_components": target_errors}


def _mesh(value, store, request, steps, summary, budget):
    summary.update(steps=steps, request_sha256=raw_digest(request))
    child = coupled_history.evaluate_source(value, store, request, posterior=True, budget=budget)
    encoded = canonical(child, budget.limits)
    if "diagnostic" in child:
        summary.update(originals=child["originals"], finding_sha256=raw_digest(encoded))
        error = child["diagnostic"]
        raise VerificationError(error["code"], error["message"], error["path"])
    require(child["format"] == coupled_history.CHRONOLOGY_RESULT and child["status"] == "OPEN"
            and child["steps"] == steps and child["request_sha256"] == summary["request_sha256"],
            "COUPLED_POSTERIOR_REFINEMENT_CHILD")
    summary.update(mesh_report(child, encoded))
    return child, len(encoded)


def _intersection(a, b, budget):
    lower = max(endpoint(a[0]), endpoint(b[0]))
    upper = min(endpoint(a[1]), endpoint(b[1]))
    require(0 <= lower <= upper, "COUPLED_POSTERIOR_REFINEMENT_DISJOINT_BOUNDS")
    return budget.fraction(lower), budget.fraction(upper)


def _combine(coarse, fine, budget):
    require(all(coarse[k] == fine[k] for k in _SHARED)
            and coarse["histories"].keys() == fine["histories"].keys(), "COUPLED_POSTERIOR_REFINEMENT_ORIGINALS")
    totals, worlds = {}, {}
    for name, a in sorted(coarse["histories"].items()):
        b = fine["histories"][name]
        left, right = a["component_masses"], b["component_masses"]
        budget.tick(1 + len(left))
        require(a["dynamics"] == b["dynamics"] and left.keys() == right.keys()
                and all(left[label]["prior_mass"] == right[label]["prior_mass"] for label in left),
                "COUPLED_POSTERIOR_REFINEMENT_ORIGINALS")
        masses = {key: _intersection(a[field], b[field], budget) for key, field in _MASS_FIELDS.items()}
        totals[name] = masses
        worlds[name] = {"dynamics": a["dynamics"], **{field: history._wire(masses[key])
                                                    for key, field in _MASS_FIELDS.items()}}
    return totals, worlds


def evaluate_source(value, store, request, *, budget=None, materials=None):
    from ..packages.measurement_inference import check_arguments

    check_arguments(OPERATOR, value)
    selected = {key: value[key] for key in ("model_digest", "target_id")}
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(type(request) is bytes and isinstance(budget, Budget), "COUPLED_POSTERIOR_REFINEMENT_REQUEST")
    result = {"format": RESULT, "model_digest": value["model_digest"], "target_id": value["target_id"],
              "request_sha256": raw_digest(request), "method": METHOD, "status": "OPEN",
              "mesh_inputs": {}, "originals": [], "posteriors": None, "histories": None,
              "target_event_probability_over_priors": None, "world_probabilities_over_priors": None,
              "empirical_prior_or_likelihood_validity_established": False,
              "discrepancy_probability_law_assumed": False, "kernel_checked": False, "training_reward_eligible": False}
    token = history._budget.set(budget)
    phase = "admission"
    try:
        doc, requests = _adopt(value, request, budget)
        children, size = {}, 0
        for phase, original in requests.items():
            summary = result["mesh_inputs"][phase] = {}
            children[phase], count = _mesh(selected, store, original, doc[phase + "_steps"], summary, budget)
            size += count
            require(size <= budget.limits.bytes, "BYTE_LIMIT", "Combined chronology mesh findings")
        phase = "combination"
        coarse, fine = children["coarse"], children["fine"]
        totals, worlds = _combine(coarse, fine, budget)
        priors = physical._priors(doc["history_priors"], totals)
        reports, kind, world_hulls = chronology._posteriors(totals, priors, budget)
        result.update({key: coarse[key] for key in _SHARED})
        require(coarse.get("calibration_chains") == fine.get("calibration_chains"),
                "COUPLED_POSTERIOR_REFINEMENT_ORIGINALS")
        if "calibration_chains" in coarse:
            result["calibration_chains"] = coarse["calibration_chains"]
        result.update(histories=worlds, posteriors=reports, result_kind=kind,
                      world_probabilities_over_priors=world_hulls,
                      target_event_probability_over_priors=physical.probability_across_priors(reports))
        canonical(result, budget.limits)
        if materials is not None:
            materials.update({phase: (raw, children[phase]) for phase, raw in requests.items()})
        return result
    except VerificationError as error:
        if error.status != "RESOURCE_LIMIT" and error.code != "UNRESOLVED_OBLIGATION":
            raise
        meshes = {
            name: {k: row[k] for k in ("steps", "request_sha256", "finding_sha256") if k in row}
            for name, row in result["mesh_inputs"].items()
        }
        originals = sorted({pin for row in result["mesh_inputs"].values() for pin in row.get("originals", ())})
        result.pop("calibration_chains", None)
        return {**result, "status": error.status, "result_kind": "unresolved", "incomplete_phase": phase,
                "mesh_inputs": meshes, "originals": originals, "posteriors": None, "histories": None,
                "target_event_probability_over_priors": None, "world_probabilities_over_priors": None,
                "diagnostic": error.diagnostic()}
    finally:
        history._budget.reset(token)
