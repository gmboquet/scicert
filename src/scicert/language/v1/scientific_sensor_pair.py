"""Private, conditional comparisons on an original scientific sensor support."""

from fractions import Fraction

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.errors import require

from .compiler import validate_compilation
from .exact_wire import format_rational, parse_rational
from .scientific_observation_comparison import compare_same_reading
from .scientific_sensor import enclose_sensor_reading, project_sensor


def _pair(instrument, label, pieces):
    require(type(pieces) is dict and pieces.keys() == {"numerical", "total"}, "SCI_RSI_SENSOR_PREDICTION")
    for support in pieces.values():
        require(type(support) is dict and all(value is None or
                (type(value) is tuple and len(value) == 2 and all(type(x) is Fraction for x in value)
                 and value[0] <= value[1]) for value in support.values()), "SCI_RSI_SENSOR_MODEL_ENCLOSURE")
    numerical = project_sensor(instrument, label, pieces["numerical"])
    total = project_sensor(instrument, label, pieces["total"])
    for key, inner in pieces["numerical"].items():
        outer = pieces["total"][key]
        require(outer is None or inner is None or outer[0] <= inner[0] <= inner[1] <= outer[1],
                "SCI_RSI_SENSOR_NESTING")
    return numerical, total if numerical is not None else None


def _comparison(measured, left, right, missing):
    if measured is None:
        return {"status": missing}
    if left is None or right is None:
        return {"status": "OPEN_PREDICTION"}
    comparison = compare_same_reading(measured, left, right)
    gaps = {side: comparison[side + "_absolute_error_si"][0] for side in ("old", "new")}
    return {"status": "CONDITIONAL_PAIRED_COMPARISON", **comparison, "gap_si": gaps,
            "disjoint": {side: parse_rational(gap) > 0 for side, gap in gaps.items()},
            "old_si": list(map(format_rational, left)), "new_si": list(map(format_rational, right))}


def compare_sensor_pair(source, artifact, *, operator, label, quality, old, new, reading_receipt,
                        raw_si=None, cutoff=None, dependencies=()):
    """Apply one declared instrument to supplied time pieces and one authorized code.

    The caller must be the private evaluator with authority to possess
    the sample and models. No read, fit, approval or publication here.
    A receipt is a reference, not proof that a sample is authentic.
    """
    graph = validate_compilation(source, artifact, dependencies)
    require(is_pin(reading_receipt) and is_pin(operator) and type(label) is Fraction,
            "SCI_RSI_SENSOR_PAIR")
    selected = [row for row in graph.get("scientific", {}).get("nodes", ())
                if row["identity"] == operator and row["category"] == "observation"
                and "instrument" in row["observation"]]
    require(len(selected) == 1, "SCI_RSI_SENSOR_PAIR_OPERATOR")
    observation = selected[0]["observation"]
    instrument = observation["instrument"]
    prior, prior_full = _pair(instrument, label, old)
    revised, revised_full = _pair(instrument, label, new)
    reading = enclose_sensor_reading(instrument, label, quality, raw_si=raw_si, cutoff=cutoff)
    center = reading.get("indicated_value_si")
    raw = reading["bounds_si"]
    full = None if raw is None else tuple(map(parse_rational, raw))
    point = None if center is None else (parse_rational(center),) * 2
    return {"format": "scicert-scientific-sensor-pair/1", "compiled": graph["identity"],
            "operator": operator, "source_port": instrument["source_port"], "reading_receipt": reading_receipt,
            "measurement": observation["measurement"], "instrument": instrument,
            "reading": reading, "validation_established": False, "adoption": "OPEN_ADOPTION",
            "numerical": _comparison(point, prior, revised, "NO_POINT_READING"),
            "full": _comparison(full, prior_full, revised_full, reading["status"])}
