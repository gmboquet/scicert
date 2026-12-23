"""Estimate an original target from the paired-mesh attainable bounds of its shared histories."""
from ..core.codec import canonical
from ..core.errors import require
from ..evidence import coupled_mesh_refinement as refinement
from . import bounded_estimates


TASK = "scicert-identification-decision-task/6"
_BINDING = "IDENTIFICATION_REWARD_REFINEMENT_BINDING"


def _selection(task):
    require(type(task) is dict and task.get("format") == TASK and task.get("kind") == "estimate",
            "IDENTIFICATION_REWARD_KIND")
    coarse, fine = task.get("coarse_steps"), task.get("fine_steps")
    require(type(coarse) is int and type(fine) is int and 1 <= coarse < fine <= 4096 and fine % coarse == 0,
            "COUPLED_REFINEMENT_NESTED_STEPS")
    return {"format": refinement.REQUEST, "model_digest": task["reference_digest"], "target_id": task["target_id"],
            "coarse_steps": coarse, "fine_steps": fine}


def request(task):
    return canonical(_selection(task))


def assessable(task, finding):
    return bounded_estimates.assessable(_selection(task), task, finding, refinement.RESULT, "target", _BINDING)


def populate(task, finding, fact, worlds):
    bounded_estimates.populate(finding, fact, worlds, assessable(task, finding), "target", _BINDING)
