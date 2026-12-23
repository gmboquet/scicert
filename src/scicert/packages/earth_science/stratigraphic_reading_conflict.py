"""Classify an adopted subset of readings in one dated physical world."""
from scicert.core.errors import require
from scicert.evidence import finite_world_measurements, joint_chronology, reading_conflict

QUERY = "STRATIGRAPHIC_READING_CONFLICT"


def read_query(request, *, history_set):
    if "reading_conflict" not in request:
        return None
    query = request["reading_conflict"]
    require(type(query) is dict and set(query) == {"archive", "world", "phase", "readings"}, QUERY)
    joint_chronology._id(query["archive"])
    require(finite_world_measurements._name(query["world"]), QUERY)
    phase = query["phase"]
    require(phase in ("fitted", "heldout"), QUERY)
    if not history_set:
        require(phase == "fitted" and query["archive"] == request["archive_history"], QUERY)
    if phase == "heldout":
        require(bool(request.get("heldout_controls")), QUERY)
    names = joint_chronology._rows(query["readings"], 64)
    require(all(map(finite_world_measurements._name, names)) and len(set(names)) == len(names), QUERY)
    return {**query, "readings": sorted(names)}


def evaluate(query, axes, responses, pin, indices, raw_cases, charge, budget, *, retain_certificates):
    cases = []
    for index, (rows, feasibility, worlds) in zip(indices, raw_cases, strict=True):
        probes = worlds[pin]["channels"] if "point" in feasibility else None
        cases.append(reading_conflict.prior_case(rows, feasibility, probes, responses, query["readings"], budget,
                                                 witness_fields={"calibration_cell": index}))
    result, certificates = reading_conflict.evaluate(query, axes, responses, cases, budget,
                                                     retain_certificates=retain_certificates,
                                                     tree_limit_message="Dated reading exclusion certificates")
    charge(result)
    return result, certificates
