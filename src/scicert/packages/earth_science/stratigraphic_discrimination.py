"""Compare two adopted archive/world alternatives on independently selected date controls."""
from scicert.core.errors import require
from scicert.evidence import finite_world_measurements, joint_chronology

BINDING = "STRATIGRAPHIC_HELDOUT_DISCRIMINATION"


def read_pair(request):
    if "heldout_discrimination" not in request:
        return None
    pair = request["heldout_discrimination"]
    require(type(pair) is list and len(pair) == 2, BINDING)
    for candidate in pair:
        require(type(candidate) is dict and candidate.keys() == {"archive", "world"}, BINDING)
        joint_chronology._id(candidate["archive"])
        require(finite_world_measurements._name(candidate["world"]), BINDING)
    require(pair[0] != pair[1], BINDING)
    return pair


def _state(fit):
    if fit["attained_cells"]:
        return "attained"
    return "unresolved" if fit["possible_cells"] else "excluded"


def _states(archives, pair):
    states = []
    for candidate in pair:
        mode = archives.get(candidate["archive"])
        world = candidate["world"]
        require(mode is not None and world in mode["physical_fit_by_world"], BINDING)
        states.append(_state(mode["physical_fit_by_world"][world]))
    return states


def _verdict(fitted, heldout):
    if "excluded" in fitted:
        return "baseline-excluded"
    if "unresolved" in fitted or "unresolved" in heldout:
        return "unresolved"
    if heldout[0] == heldout[1]:
        return "both-retained" if heldout[0] == "attained" else "both-excluded"
    return "first-retained" if heldout[0] == "attained" else "second-retained"


def report(result, archives, pair):
    fitted = _states(archives, pair)
    result["heldout_discrimination"] = {"alternatives": pair, "fitted": fitted}
    validation = result.get("heldout_validation")
    if validation is not None:
        heldout = _states({name: mode["heldout_validation"] for name, mode in archives.items()}, pair)
        validation["heldout_discrimination"] = {**result["heldout_discrimination"], "heldout": heldout,
                                                 "status": _verdict(fitted, heldout)}
