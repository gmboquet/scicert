"""Estimate the physical state mean over a time interval registered by the task."""
from ..core.codec import canonical
from ..core.errors import require
from ..evidence import coupled_horizon_mean
from ..numerics.rational import rational
from . import bounded_estimates


TASK = "scicert-identification-decision-task/7"
SUBWINDOW_TASK = "scicert-identification-decision-task/9"
REQUEST_FORMATS = {TASK: coupled_horizon_mean.REQUEST, SUBWINDOW_TASK: coupled_horizon_mean.SUBWINDOW_REQUEST}
RESULT_FORMATS = {TASK: coupled_horizon_mean.RESULT, SUBWINDOW_TASK: coupled_horizon_mean.SUBWINDOW_RESULT}
_BINDING = "IDENTIFICATION_REWARD_HORIZON_MEAN_BINDING"


def _selection(task):
    require(type(task) is dict and type(task.get("format")) is str and task["format"] in REQUEST_FORMATS
            and task.get("kind") == "estimate",
            "IDENTIFICATION_REWARD_KIND")
    steps, window = task.get("steps"), task.get("window")
    require(type(steps) is int and 1 <= steps <= 4096, "COUPLED_HISTORY_STEP_COUNT")
    require(type(window) is dict and set(window) == {"lower", "upper", "time_unit", "time_datum"}
            and window["time_unit"] == "s" and type(window["time_datum"]) is str and window["time_datum"]
            and rational(window["lower"], 256) < rational(window["upper"], 256), "COUPLED_HORIZON_MEAN_WINDOW")
    return {"format": REQUEST_FORMATS[task["format"]], "model_digest": task["reference_digest"],
            "target_id": task["target_id"], "steps": steps, "window": window}


def request(task):
    return canonical(_selection(task))


def assessable(task, finding):
    return bounded_estimates.assessable(_selection(task), task, finding, RESULT_FORMATS[task["format"]], "mean", _BINDING)


def populate(task, finding, fact, worlds):
    bounded_estimates.populate(finding, fact, worlds, assessable(task, finding), "mean", _BINDING)
