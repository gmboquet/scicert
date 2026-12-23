"""Transport a checked multirate forcing enclosure into a historical target.

Every use of a forcing radius is a deterministic overapproximation. The
unknown errors at different knots can be dependent. Auxiliary discrimination
bounds from the nominal study remain recorded as assumptions until checked
over the enlarged forcing domain.
"""
from ..core.errors import require
from ..core.types import unit_type
from ..numerics.closed_intervals import union
from ..numerics.multirate_coupling import fast_window_enclosures
from ..numerics.rational import rational
from . import scientific_chain_discriminators
from .statistical_procedures import _fields


METHOD = "verified-stage-error-through-affine-history/v1"
JOINT_METHOD = "verified-stage-error-through-joint-affine-history/v2"
CONTINUOUS_METHOD = "verified-stage-error-through-continuous-joint-history/v3"
METHODS = {METHOD, JOINT_METHOD, CONTINUOUS_METHOD}
INVERSE = "inverse_state"
HELD_OUT = "held_out_state"


def forcing_enclosure(stage, center, scale):
    # The verified growth and defect contributions have nonnegative rates.
    # The stage-end radius therefore bounds every microstate in that stage.
    error = stage["accumulated_error"]
    radius = abs(scale) * error
    return {"stage_state_error_upper": error, "forcing_error_upper": radius,
            "forcing_enclosure": {"lower": center - radius, "upper": center + radius}}


def _expand(band, radius):
    return {"lower": band["lower"] - radius, "upper": band["upper"] + radius}


def _hull(rows, field):
    return {"lower": min(row[field]["lower"] for row in rows),
            "upper": max(row[field]["upper"] for row in rows)}


def forcing_window(physics, initial_time, window, center, scale, offset):
    """Include motion across the observed time window and each stage error."""
    rows = []
    for piece in fast_window_enclosures(physics, initial_time, window):
        lo, hi = sorted(scale * value + offset for value in piece["nominal"].values())
        nominal = {"lower": lo, "upper": hi}
        state_error = piece["state_error_upper"]
        radius = abs(scale) * state_error
        rows.append({"stage_index": piece["stage_index"], "time": piece["time"],
                     "nominal_forcing": nominal, "stage_state_error_upper": state_error,
                     "numerical_forcing_error_upper": radius,
                     "forcing_enclosure": _expand(nominal, radius)})
    nominal = _hull(rows, "nominal_forcing")
    enclosing = _hull(rows, "forcing_enclosure")
    return {
        "time_window": {"lower": window[0], "upper": window[1]},
        "window_stage_enclosures": rows,
        "nominal_forcing_over_window": nominal,
        "forcing_time_variation_upper": max(abs(value - center) for value in nominal.values()),
        "numerical_forcing_error_upper": max(row["numerical_forcing_error_upper"] for row in rows),
        "stage_state_error_upper": max(row["stage_state_error_upper"] for row in rows),
        "forcing_error_upper": max(abs(value - center) for value in enclosing.values()),
        "forcing_enclosure": enclosing,
    }


def _intersection(first, second):
    lower, upper = max(first["lower"], second["lower"]), min(first["upper"], second["upper"])
    return {"lower": lower, "upper": upper} if lower <= upper else None


def _joint_observation_bands(history, state, inverse, prediction, observation):
    # Both observation equations contain w = uplift + coefficient * state.
    # Eliminate w before projecting back to uplift. This avoids using a
    # different chronology state at each observation.
    state_lower, state_upper = sorted(history["state_coefficient"] * value for value in state.values())
    fitted = {"lower": inverse["lower"] + state_upper, "upper": inverse["upper"] + state_lower}
    proxy = {"lower": prediction["lower"] - history["uplift"] - state_lower,
             "upper": prediction["upper"] - history["uplift"] - state_upper}
    compatible = _intersection(fitted, {"lower": observation["lower"] - proxy["upper"],
                                        "upper": observation["upper"] - proxy["lower"]})
    predicted = {"lower": fitted["lower"] + proxy["lower"], "upper": fitted["upper"] + proxy["upper"]}
    projected = (None if compatible is None else {"lower": compatible["lower"] - state_upper,
                                                   "upper": compatible["upper"] - state_lower})
    return predicted, projected


def _history_bounds(row, history, forcing, observation, *, state=None):
    gain = abs(history["forcing_gain"])
    inverse_error = gain * forcing[INVERSE]["forcing_error_upper"]
    held = forcing[HELD_OUT]
    prediction_error = gain * held["forcing_error_upper"]
    inverse = _expand(row["inverse_enclosure"], inverse_error)
    windowed = "time_window" in held
    if windowed:
        lo, hi = sorted(history["forcing_gain"] * (forcing_value - held["mapped_forcing"])
                        for forcing_value in held["forcing_enclosure"].values())
        nominal_prediction = {"lower": row["prediction_enclosure"]["lower"] + lo,
                              "upper": row["prediction_enclosure"]["upper"] + hi}
    else:
        nominal_prediction = _expand(row["prediction_enclosure"], prediction_error)
    # The held-out response contains the same additive inverse parameter.
    # Using only the nominal parameter could exclude compatible histories.
    shift = {side: inverse[side] - history["uplift"] for side in ("lower", "upper")}
    prediction = {side: nominal_prediction[side] + shift[side] for side in shift}
    result = {"inverse_enclosure": inverse, "prediction_enclosure": prediction, "prediction_parameter_shift": shift,
              "inverse_forcing_error": inverse_error, "prediction_forcing_error": prediction_error}
    if state is not None:
        prediction, joint = _joint_observation_bands(history, state, inverse, nominal_prediction, observation)
        result["prediction_enclosure"] = prediction
        result["joint_inverse_and_proxy_enclosure"] = joint
    elif windowed:
        # The same additive parameter explains the inverse result and held-out
        # proxy. Project the proxy interval back to that parameter before
        # intersecting. Extrema can be dependent, so this is an outer bound.
        proxy_lower = history["uplift"] + observation["lower"] - nominal_prediction["upper"]
        proxy_upper = history["uplift"] + observation["upper"] - nominal_prediction["lower"]
        result["joint_inverse_and_proxy_enclosure"] = _intersection(inverse, {"lower": proxy_lower, "upper": proxy_upper})
    return result


def _target_interval(band, scale, offset):
    if band is None:
        return None
    return tuple(sorted(scale * bound + offset for bound in band.values()))


def _interval_record(interval):
    return None if interval is None else {"lower": interval[0], "upper": interval[1]}


def _continuous_components(reference, histories, forcing, observation, *, shared_state, project, scale, offset,
                           discriminators):
    components = {}
    for row in reference["components"]:
        history = histories[row["history_id"]]
        item = {
            "history_id": row["history_id"], "age_enclosure": row["age_enclosure"],
            "unnormalized_mass": row["unnormalized_mass"],
            **_history_bounds(row, history, forcing, observation,
                              state=row["state_enclosure"] if shared_state else None),
        }
        if project:
            domain = item["joint_inverse_and_proxy_enclosure"]
            if discriminators is not None:
                conditioned = scientific_chain_discriminators.condition(domain, discriminators[row["history_id"]])
                item.update(conditioned)
                domain = conditioned["discriminator_conditioned_parameter_enclosure"]
            target = _target_interval(domain, scale, offset)
            item.update(age_mode_id=row["age_mode_id"], age_support=row["age_interval"],
                        state_enclosure=row["state_enclosure"], posterior_weight=row["posterior_weight"],
                        target_enclosure=_interval_record(target))
        components[row["component_id"]] = item
    return components


def _continuous_world(rows, *, conditioned):
    compatible = [row for row in rows if row["joint_inverse_and_proxy_enclosure"] is not None]
    surviving = [row for row in compatible if row["target_enclosure"] is not None]
    intervals = union((row["target_enclosure"]["lower"], row["target_enclosure"]["upper"]) for row in surviving)
    enclosure = (intervals[0][0], intervals[-1][1]) if intervals else None
    result = {
        **{name: _hull(rows, name) for name in ("inverse_enclosure", "prediction_enclosure", "prediction_parameter_shift")},
        "inverse_forcing_error": rows[0]["inverse_forcing_error"],
        "prediction_forcing_error": rows[0]["prediction_forcing_error"],
        "joint_inverse_and_proxy_enclosure": (_hull(compatible, "joint_inverse_and_proxy_enclosure")
                                              if compatible else None),
        "held_out_proxy_compatible": bool(compatible), "target_enclosure_intervals": intervals,
        "target_enclosure": _interval_record(enclosure),
    }
    if conditioned:
        result["discriminators_compatible"] = bool(surviving)
        result["discriminator_conditioned_parameter_enclosure"] = (
            _hull(surviving, "discriminator_conditioned_parameter_enclosure") if surviving else None
        )
    return result


def compose(identification, forcing, target_map, *, method=METHOD, discriminators=None):
    """Build an outer target enclosure without importing nominal exclusions."""
    require(type(method) is str and method in METHODS, "SCIENTIFIC_FORCING_PROPAGATION")
    target_map = _fields(target_map, {"target_id", "dimension", "scale", "offset"},
                         "SCIENTIFIC_INVERSE_TARGET_MAP")
    target = identification["target"]
    require(target_map["target_id"] == target["target_id"] and target_map["dimension"] == target["dimension"],
            "SCIENTIFIC_INVERSE_TARGET_MAP")
    unit_type(target_map["dimension"])
    scale, offset = rational(target_map["scale"]), rational(target_map["offset"])
    require(scale != 0, "SCIENTIFIC_INVERSE_TARGET_MAP")
    historical = identification["historical_uq_replay"]
    histories = {row["history_id"]: row for row in historical["history_results"]}
    worlds = identification["worlds"]
    require(histories.keys() == {world["history_id"] for world in worlds}, "SCIENTIFIC_FORCING_WORLD_ROSTER")
    observation = historical["held_out_observation"]["observation_enclosure"]
    continuous_target = method == CONTINUOUS_METHOD
    conditioned = discriminators is not None
    shared_state = method != METHOD
    state = historical["analysis_state_enclosure"] if method == JOINT_METHOD else None
    jointly_conditioned = shared_state or "time_window" in forcing[HELD_OUT]
    reference = historical["continuous_reference"]
    require(not continuous_target or reference is not None, "SCIENTIFIC_CONTINUOUS_HISTORY_REQUIRED")
    component_laws = ({world["history_id"]: discriminators[world["world_id"]] for world in worlds}
                      if continuous_target and conditioned else None)
    components = ({} if reference is None else
                  _continuous_components(reference, histories, forcing, observation, shared_state=shared_state,
                                         project=continuous_target, scale=scale, offset=offset,
                                         discriminators=component_laws))

    retained, possible = [], {}
    intervals = []
    for world in worlds:
        name = world["world_id"]
        history = histories[world["history_id"]]
        require(world["target_value"] == scale*history["uplift"] + offset, "SCIENTIFIC_INVERSE_TARGET_MAP")
        if continuous_target:
            bands = _continuous_world([row for row in components.values() if row["history_id"] == world["history_id"]],
                                      conditioned=conditioned)
            intervals.extend(bands["target_enclosure_intervals"])
        else:
            bands = _history_bounds(history, history, forcing, observation, state=state)
            inverse = bands["joint_inverse_and_proxy_enclosure"] if jointly_conditioned else bands["inverse_enclosure"]
            prediction = bands["prediction_enclosure"]
            compatible = (inverse is not None if jointly_conditioned else
                          prediction["lower"] <= observation["upper"] and observation["lower"] <= prediction["upper"])
            if conditioned:
                incoming = inverse if compatible else None
                bands.update(scientific_chain_discriminators.condition(incoming, discriminators[name]))
                inverse = bands["discriminator_conditioned_parameter_enclosure"]
            band = _target_interval(inverse, scale, offset)
            bands.update(held_out_proxy_compatible=compatible, target_enclosure=_interval_record(band))
            if bands.get("discriminators_compatible", compatible):
                intervals.append(band)
        if bands.get("discriminators_compatible", bands["held_out_proxy_compatible"]):
            retained.append(name)
        possible[name] = {**bands, "history_id": world["history_id"],
                          "nominal_discriminator_exclusions": world["excluded_by"]}

    intervals = union(intervals)
    enclosure = None if not intervals else {"lower": intervals[0][0], "upper": intervals[-1][1]}
    return {"method": method, "result_kind": "outer-enclosure", "target_map": target_map,
            "held_out_proxy_observation_enclosure": observation, "worlds": possible, "continuous_components": components,
            "possibly_retained_worlds": retained, "target_enclosure_intervals": intervals, "target_enclosure": enclosure,
            "nominal_discriminators_requiring_robust_bounds": [] if conditioned else sorted(
                {item for name in retained for item in possible[name]["nominal_discriminator_exclusions"]}),
            "model_conditional": True,
            **({"shared_inverse_parameter_conditioned_on_proxy": True} if jointly_conditioned else {}),
            **({"shared_chronology_state_conditioned_on_proxy": True} if shared_state else {}),
            **({"continuous_age_support_conditioned_on_proxy": True} if continuous_target else {}),
            **({"discriminator_method": scientific_chain_discriminators.METHOD} if conditioned else {})}
