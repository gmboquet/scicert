"""Attainable ratio bounds under convex joint calibration, world and chronology priors."""
from ..core.errors import require
from . import calibration_mixture_attainment, calibration_mixture_posterior as mixture
from . import coupled_component_posterior as orders, finite_world_measurements as model


FIELD = "probability_range_query"
ORDER_QUERY = "report_temporal_order"
QUANTITIES = {
    "target_event": ("target_event_probability", ()),
    "calibration": ("calibration_probabilities", ("calibration",)),
    "world": ("world_probabilities", ("world",)),
    "chronology_mode": ("chronology_mode_probabilities", ("component",)),
    "joint": ("joint_probabilities", ("calibration", "world")),
    "joint_chronology": ("joint_chronology_probabilities", ("calibration", "world", "component")),
    "future_reading": ("future_reading_probability", ()),
    "temporal_order": ("temporal_order_probabilities", ("direction",)),
}


def read_query(request):
    query = request.get(FIELD)
    require(request.get("prior_family") == mixture.PRIOR_FAMILY, "CALIBRATION_MIXTURE_PRIOR_FAMILY")
    require(type(query) is dict and type(query.get("quantity")) is str and query["quantity"] in QUANTITIES,
            "JOINT_CHRONOLOGY_RANGE_QUERY")
    quantity = query["quantity"]
    _, selectors = QUANTITIES[quantity]
    require(query.keys() == {"quantity", *selectors} and all(model._name(query[key]) for key in selectors),
            "JOINT_CHRONOLOGY_RANGE_QUERY")
    if quantity == "temporal_order":
        require(request.get(ORDER_QUERY) is True and query["direction"] in orders.ORDER_FIELDS.values(),
                "JOINT_CHRONOLOGY_RANGE_ORDER")
    elif quantity == "future_reading":
        require(type(request.get("future_reading")) is dict, "JOINT_CHRONOLOGY_RANGE_FORECAST")
    return query


def check_roster(query, finding):
    for key, roster in (("calibration", "calibrations"), ("world", "worlds"), ("component", "chronology_modes")):
        if key in query:
            require(query[key] in finding[roster], "JOINT_CHRONOLOGY_RANGE_ROSTER")


def unresolved():
    return {"probability_range": {"attainable_lower_bound": [], "attainable_upper_bound": None, "exact": False},
            "probability_range_status": "unresolved", "probability_range_witnesses": None}


def selected(report, query, *, prefix=""):
    field, selectors = QUANTITIES[query["quantity"]]
    block = report[prefix + field]
    for key in selectors:
        block = block[query[key]]
    return block


def publish(query, outer, generators, budget):
    eligible = ((name, selected(row, query)) for name, row in sorted(generators.items()) if row["status"] == "BOUNDED")
    band = None if not outer else selected(outer, query)
    status, bounds, witnesses = calibration_mixture_attainment.bracket(band, eligible, budget)
    return {"probability_range_status": status, "probability_range": bounds, "probability_range_witnesses": witnesses}
