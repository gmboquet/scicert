"""Source-bound exact dynamics targets and conditional regime enclosures."""

import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational
from scicert.numerics.reactive_split import ORIGINAL_ROLES as REACTIVE_ORIGINAL_ROLES


NAME = "dynamics"
VERSION = "1.0"
_DOUBLING_ROLES = ("model", "observable", "initial_or_law", "assumptions")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_REQUEST_AND_PACKET = ("request_digest", "packet_digest")

CONSTRUCTORS = {
    "doubling_horizon": (
        *_REQUEST_AND_PACKET, "model_digest", "observable_digest", "initial_or_law_digest",
        "assumptions_digest", "target_kind", "maximum_steps",
    ),
    "regime_window": (
        *_REQUEST_AND_PACKET, "clock_digest", "response_digest", "target_kind", "maximum_absolute_error",
    ),
    "quadratic_reduction": (
        *_REQUEST_AND_PACKET, "model_digest", "prior_state_digest", "prior_spread_digest", "maximum_mean_error",
    ),
    "reactive_split": (
        *_REQUEST_AND_PACKET, *REACTIVE_ORIGINAL_ROLES, "maximum_cells", "maximum_concentration_error",
    ),
    "reactive_unsplit": (
        *_REQUEST_AND_PACKET, "split_request_digest", "target_cell", "maximum_concentration_error",
    ),
    "coupled_exchange": (
        *_REQUEST_AND_PACKET, "clock_digest", "initial_source_digest", "maximum_stages", "maximum_error",
    ),
    "scientific_schedule": (*_REQUEST_AND_PACKET, "kind", "method_digest"),
    "registered_dynamics": (*_REQUEST_AND_PACKET, "profile", "maximum_result_radius"),
    "moving_box_history": (*_REQUEST_AND_PACKET, "geometry_request_digest", "model_digest"),
    "moving_box_intended_use": _REQUEST_AND_PACKET,
    "moving_box_ensemble": (*_REQUEST_AND_PACKET, "sampling_request_digest"),
    "vector_trajectory": (*_REQUEST_AND_PACKET, "final_time", "endpoint", "maximum_error"),
    "trajectory_readout": (*_REQUEST_AND_PACKET, "trajectory_request_digest", "statistic_accuracy_bound"),
    "nonlinear_system": (*_REQUEST_AND_PACKET, "system_digest", "maximum_scaled_error"),
    "static_coupling": _REQUEST_AND_PACKET,
    "regulated_model_relation": _REQUEST_AND_PACKET,
    "affine_model_reduction": _REQUEST_AND_PACKET,
    "analytic_derivative": _REQUEST_AND_PACKET,
    "relativistic_frame": _REQUEST_AND_PACKET,
    "stochastic_storage": (*_REQUEST_AND_PACKET, "model_digest"),
    "reservoir_transit": (
        *_REQUEST_AND_PACKET, "clock_digest", "forward_route_digest", "reverse_route_digest",
        "opening_digest", "roster_digest", "maximum_events",
    ),
    "reservoir_transit_windows": (*_REQUEST_AND_PACKET, "transit_request_digest", "clock_digest", "maximum_windows"),
}
INFERENCE = set(CONSTRUCTORS)
VALIDATION = set()


def _natural_limit(text, code):
    limit = rational(text, 63)
    require(limit.denominator == 1 and limit >= 0, code)
    return limit.numerator


def check_arguments(profile, value):
    require(type(profile) is str and profile in CONSTRUCTORS and type(value) is dict
            and value.keys() - {"format"} == set(CONSTRUCTORS[profile]),
            "DYNAMICS_SOURCE_ARGUMENTS")
    for name in CONSTRUCTORS[profile]:
        if name.endswith("_digest"):
            item = value[name]
            require(type(item) is str and _DIGEST.fullmatch(item) is not None,
                    "DYNAMICS_SOURCE_DIGEST", name)

    if profile == "doubling_horizon":
        require(value["target_kind"] in ("same_initial", "uniform_mean", "finite_history", "first_crossing"),
                "DYNAMICS_SOURCE_TARGET")
        _natural_limit(value["maximum_steps"], "DYNAMICS_SOURCE_STEP_LIMIT")
    elif profile == "regime_window":
        require(value["target_kind"] in ("mean", "point", "jump"), "DYNAMICS_SOURCE_TARGET")
        require(rational(value["maximum_absolute_error"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "quadratic_reduction":
        require(rational(value["maximum_mean_error"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "reactive_split":
        require(_natural_limit(value["maximum_cells"], "DYNAMICS_SOURCE_CELL_LIMIT") > 0,
                "DYNAMICS_SOURCE_CELL_LIMIT")
        require(rational(value["maximum_concentration_error"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "reactive_unsplit":
        cell = value["target_cell"]
        require(type(cell) is str and bool(cell) and cell == cell.strip(), "DYNAMICS_SOURCE_TARGET")
        require(rational(value["maximum_concentration_error"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "coupled_exchange":
        require(_natural_limit(value["maximum_stages"], "DYNAMICS_SOURCE_STEP_LIMIT") > 0,
                "DYNAMICS_SOURCE_STEP_LIMIT")
        maximum = value["maximum_error"]
        require(type(maximum) is list and len(maximum) == 2 and all(rational(raw) >= 0 for raw in maximum),
                "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "scientific_schedule":
        require(value["kind"] in ("static", "temporal"), "DYNAMICS_SOURCE_TARGET")
    elif profile == "vector_trajectory":
        endpoint = value["endpoint"]
        require(type(endpoint) is list and 0 < len(endpoint) <= 8, "DYNAMICS_SOURCE_TARGET")
        for item in endpoint:
            rational(item)
        rational(value["final_time"])
        require(rational(value["maximum_error"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "trajectory_readout":
        require(rational(value["statistic_accuracy_bound"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "nonlinear_system":
        require(rational(value["maximum_scaled_error"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")
    elif profile == "reservoir_transit":
        require(_natural_limit(value["maximum_events"], "DYNAMICS_SOURCE_EVENT_LIMIT") > 0,
                "DYNAMICS_SOURCE_EVENT_LIMIT")
    elif profile == "reservoir_transit_windows":
        require(_natural_limit(value["maximum_windows"], "DYNAMICS_SOURCE_WINDOW_LIMIT") > 0,
                "DYNAMICS_SOURCE_WINDOW_LIMIT")
    elif profile == "registered_dynamics":
        from scicert.numerics.registered_dynamics import FORMATS

        require(type(value["profile"]) is str and value["profile"] in FORMATS, "DYNAMICS_SOURCE_TARGET")
        require(rational(value["maximum_result_radius"]) >= 0, "DYNAMICS_SOURCE_ACCURACY")


def _original(store, pin):
    raw = store.get(pin)
    require(type(raw) is bytes and raw_digest(raw) == pin, "DYNAMICS_SOURCE_ORIGINAL", pin)
    return raw


def _selected_kind(document, kind):
    target = document.get("target")
    require(type(target) is dict and target.get("kind") == kind, "DYNAMICS_SOURCE_TARGET")


def _verify_doubling(value, document, store, request, packet):
    from scicert.numerics.language_models import verify_doubling_horizon

    declaration = document.get("declaration")
    require(type(declaration) is dict, "DYNAMICS_SOURCE_TARGET")
    _selected_kind(declaration, value["target_kind"])
    contexts = {}
    for role in _DOUBLING_ROLES:
        selected = declaration.get(role)
        pin = value[f"{role}_digest"]
        require(type(selected) is dict and selected.get("sha256") == pin,
                "DYNAMICS_SOURCE_CONTEXT", role)
        contexts[role] = _original(store, pin)
    return verify_doubling_horizon(
        request, packet, adopted_digest=value["request_digest"],
        contexts=contexts, maximum_steps=_natural_limit(value["maximum_steps"], "DYNAMICS_SOURCE_STEP_LIMIT"),
    )


def _verify_regime(value, document, store, request, packet):
    from scicert.numerics.long_horizon_dynamics import verify_regime_window

    _selected_kind(document, value["target_kind"])
    for role in ("clock_digest", "response_digest", "maximum_absolute_error"):
        require(document.get(role) == value[role], "DYNAMICS_SOURCE_CONTEXT", role)
    return verify_regime_window(
        request, packet, adopted_digest=value["request_digest"], attachments=store,
    )


def _verify_reduction(value, document, store, request, packet):
    from scicert.numerics.model_reduction import verify_quadratic_reduction

    for role in ("model_digest", "prior_state_digest", "prior_spread_digest", "maximum_mean_error"):
        require(document.get(role) == value[role], "DYNAMICS_SOURCE_CONTEXT", role)
    return verify_quadratic_reduction(
        request, packet, adopted_digest=value["request_digest"], attachments=store,
    )


def _verify_reactive_split(value, document, store, request, packet):
    from scicert.numerics.reactive_split import verify_reactive_split

    for role in (*REACTIVE_ORIGINAL_ROLES, "maximum_concentration_error"):
        require(document.get(role) == value[role], "DYNAMICS_SOURCE_CONTEXT", role)
    selected_limit = document.get("maximum_cells")
    source_limit = _natural_limit(value["maximum_cells"], "DYNAMICS_SOURCE_CELL_LIMIT")
    require(type(selected_limit) is int and selected_limit == source_limit,
            "DYNAMICS_SOURCE_CONTEXT", "maximum_cells")
    return verify_reactive_split(
        request, packet, adopted_digest=value["request_digest"], attachments=store,
    )


def _verify_reactive_unsplit(value, document, store, request, packet):
    from scicert.numerics.reactive_split import verify_reactive_unsplit

    for field in ("split_request_digest", "target_cell", "maximum_concentration_error"):
        require(document.get(field) == value[field], "DYNAMICS_SOURCE_CONTEXT", field)
    return verify_reactive_unsplit(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_coupled_exchange(value, document, store, request, packet):
    from scicert.numerics.coupled_exchange import verify_coupled_exchange

    for role in ("clock_digest", "initial_source_digest", "maximum_error"):
        require(document.get(role) == value[role], "DYNAMICS_SOURCE_CONTEXT", role)
    selected_limit = document.get("maximum_stages")
    source_limit = _natural_limit(value["maximum_stages"], "DYNAMICS_SOURCE_STEP_LIMIT")
    require(type(selected_limit) is int and selected_limit == source_limit,
            "DYNAMICS_SOURCE_CONTEXT", "maximum_stages")
    return verify_coupled_exchange(
        request, packet, adopted_digest=value["request_digest"], attachments=store,
    )


def _verify_scientific_schedule(value, document, store, request, packet):
    from scicert.evidence.scientific_schedule import verify_scientific_schedule

    return verify_scientific_schedule(
        request, packet, adopted_digest=value["request_digest"], adopted_kind=value["kind"],
        method_digest=value["method_digest"], attachments=store,
    )


def _verify_registered_dynamics(value, document, store, request, packet):
    from scicert.numerics.registered_dynamics import verify_registered_dynamics

    for field in ("profile", "packet_digest", "maximum_result_radius"):
        require(document.get(field) == value[field], "DYNAMICS_SOURCE_CONTEXT", field)
    return verify_registered_dynamics(
        request, packet, adopted_digest=value["request_digest"], attachments=store,
    )


def _verify_moving_box_history(value, document, store, request, packet):
    from scicert.numerics.moving_box_history import verify_moving_box_history

    for field in ("geometry_request_digest", "model_digest"):
        require(document.get(field) == value[field], "DYNAMICS_SOURCE_CONTEXT", field)
    return verify_moving_box_history(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_moving_box_intended_use(value, document, store, request, packet):
    from scicert.numerics.moving_box_intended_use import verify_moving_box_intended_use

    return verify_moving_box_intended_use(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_moving_box_ensemble(value, document, store, request, packet):
    from scicert.numerics.moving_box_ensemble import verify_moving_box_ensemble

    require(document.get("sampling_request_digest") == value["sampling_request_digest"],
            "DYNAMICS_SOURCE_CONTEXT", "sampling_request_digest")
    return verify_moving_box_ensemble(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_vector_trajectory(value, document, store, request, packet):
    from scicert.numerics.vector_trajectory import verify_vector_trajectory

    for field in ("final_time", "endpoint", "maximum_error"):
        require(document.get(field) == value[field], "DYNAMICS_SOURCE_CONTEXT", field)
    return verify_vector_trajectory(request, packet, adopted_digest=value["request_digest"])


def _verify_trajectory_readout(value, document, store, request, packet):
    from scicert.numerics.long_horizon_dynamics import verify_vector_trajectory_readout

    for field in ("trajectory_request_digest", "statistic_accuracy_bound"):
        require(document.get(field) == value[field], "DYNAMICS_SOURCE_CONTEXT", field)
    require(document.get("solver_digest") == value["packet_digest"], "DYNAMICS_SOURCE_CONTEXT", "solver_digest")
    demand = _original(store, value["trajectory_request_digest"])
    return verify_vector_trajectory_readout(request, demand, packet, adopted_digest=value["request_digest"])


def _verify_nonlinear_system(value, document, store, request, packet):
    from scicert.numerics.nonlinear_system import verify_nonlinear_system

    for field in ("system_digest", "maximum_scaled_error"):
        require(document.get(field) == value[field], "DYNAMICS_SOURCE_CONTEXT", field)
    system = _original(store, value["system_digest"])
    return verify_nonlinear_system(request, packet, system, adopted_digest=value["request_digest"])


def _verify_static_coupling(value, document, store, request, packet):
    from scicert.numerics.static_coupling import verify_static_coupling

    return verify_static_coupling(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_regulated_model_relation(value, document, store, request, packet):
    from scicert.numerics.model_relations import verify_regulated_model_relation

    return verify_regulated_model_relation(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_affine_model_reduction(value, document, store, request, packet):
    from scicert.numerics.model_relations import verify_affine_model_reduction

    return verify_affine_model_reduction(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_analytic_derivative(value, document, store, request, packet):
    from scicert.numerics.analytic_derivative import verify_analytic_derivative

    return verify_analytic_derivative(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_relativistic_frame(value, document, store, request, packet):
    from scicert.numerics.relativistic_frame import verify_relativistic_frame

    return verify_relativistic_frame(request, packet, adopted_digest=value["request_digest"])


def _verify_stochastic_storage(value, document, store, request, packet):
    from scicert.numerics.stochastic_storage import verify_stochastic_storage

    require(document.get("model_digest") == value["model_digest"], "DYNAMICS_SOURCE_CONTEXT", "model_digest")
    model = _original(store, value["model_digest"])
    return verify_stochastic_storage(request, packet, model, adopted_digest=value["request_digest"])


def _verify_reservoir_transit(value, document, store, request, packet):
    from scicert.numerics.reservoir_transit import verify_reservoir_transit

    for role in ("clock_digest", "forward_route_digest", "reverse_route_digest", "opening_digest", "roster_digest"):
        require(document.get(role) == value[role], "DYNAMICS_SOURCE_CONTEXT", role)
    maximum = _natural_limit(value["maximum_events"], "DYNAMICS_SOURCE_EVENT_LIMIT")
    require(type(document.get("maximum_events")) is int and document["maximum_events"] == maximum,
            "DYNAMICS_SOURCE_CONTEXT", "maximum_events")
    return verify_reservoir_transit(request, packet, adopted_digest=value["request_digest"], attachments=store)


def _verify_reservoir_transit_windows(value, document, store, request, packet):
    from scicert.numerics.reservoir_transit import verify_reservoir_transit_windows

    for role in ("clock_digest", "transit_request_digest", "packet_digest"):
        require(document.get(role) == value[role], "DYNAMICS_SOURCE_CONTEXT", role)
    maximum = _natural_limit(value["maximum_windows"], "DYNAMICS_SOURCE_WINDOW_LIMIT")
    require(type(document.get("maximum_windows")) is int and document["maximum_windows"] == maximum,
            "DYNAMICS_SOURCE_CONTEXT", "maximum_windows")
    transit = _original(store, value["transit_request_digest"])
    return verify_reservoir_transit_windows(
        request, transit, packet, adopted_digest=value["request_digest"], attachments=store,
    )


_VERIFIERS = {
    "doubling_horizon": _verify_doubling,
    "regime_window": _verify_regime,
    "quadratic_reduction": _verify_reduction,
    "reactive_split": _verify_reactive_split,
    "reactive_unsplit": _verify_reactive_unsplit,
    "coupled_exchange": _verify_coupled_exchange,
    "scientific_schedule": _verify_scientific_schedule,
    "registered_dynamics": _verify_registered_dynamics,
    "moving_box_history": _verify_moving_box_history,
    "moving_box_intended_use": _verify_moving_box_intended_use,
    "moving_box_ensemble": _verify_moving_box_ensemble,
    "vector_trajectory": _verify_vector_trajectory,
    "trajectory_readout": _verify_trajectory_readout,
    "nonlinear_system": _verify_nonlinear_system,
    "static_coupling": _verify_static_coupling,
    "regulated_model_relation": _verify_regulated_model_relation,
    "affine_model_reduction": _verify_affine_model_reduction,
    "analytic_derivative": _verify_analytic_derivative,
    "relativistic_frame": _verify_relativistic_frame,
    "stochastic_storage": _verify_stochastic_storage,
    "reservoir_transit": _verify_reservoir_transit,
    "reservoir_transit_windows": _verify_reservoir_transit_windows,
}


def verify(profile, value, store, request):
    check_arguments(profile, value)
    require(type(request) is bytes and raw_digest(request) == value["request_digest"],
            "DYNAMICS_SOURCE_REQUEST")
    packet = _original(store, value["packet_digest"])
    document = decode(request)
    require(type(document) is dict, "DYNAMICS_SOURCE_REQUEST")
    report = _VERIFIERS[profile](value, document, store, request, packet)
    return {"status": "OPEN", "request_sha256": value["request_digest"], profile: report}
