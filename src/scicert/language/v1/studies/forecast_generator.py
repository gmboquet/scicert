"""Derive the conservative Euler generator and its error obligations from the submitted witness."""
from dataclasses import dataclass
from fractions import Fraction as Q

from ..ast import LanguageError, export
from ..compiler import digest
from .balance import wire
from .forecast_model import _FIELDS
from .forecast_polynomial import Source, add, constant, difference, need, scale


STORES = tuple(_FIELDS["Stores"])
SINKS = ("outlet", "export", "evaporation")
WEATHER = ("precipitation", "potential_evaporation")
BASIS = ("fixed", *WEATHER)


def _symbols(names):
    return {key: {(key,): Q(1)} for key in names}


def _equations(model, parameters):
    s = _symbols(STORES)
    w = _symbols(_FIELDS["Weather"])
    p = {k: constant(v) for k, v in parameters.items()}
    row = Source(model._checked).accepted(s, p, w)
    f = row["transfers"]
    routed = add(f["outlet"], f["export"])
    need(f["precipitation"] == {("duration", "precipitation"): Q(1)} and
         f["precipitation"] == add(f["direct"], f["infiltration"], f["saturation"]) and
         f["outlet"] == scale(routed, parameters["delivered_fraction"]), "partition or delivery identity")
    # Incidence only. The source supplies every constitutive expression.
    edges = {
        "soil": (("infiltration",), ("evaporation", "recharge")),
        "fast": (("direct", "saturation"), ("fast_to_channel",)),
        "groundwater": (("recharge",), ("base_to_channel",)),
        "channel": (("fast_to_channel", "base_to_channel"), ("outlet", "export")),
    }
    rates = {}
    for k, (plus, minus) in edges.items():
        change = difference(row["closing"][k], s[k])
        need(change == difference(add(*(f[n] for n in plus)), add(*(f[n] for n in minus))),
             f"{k} incidence identity")
        rates[k] = change
    return {**rates, **f}


def _factor(terms):
    """Keep degree two in the bounded stock on either weather ray."""
    rows = {key: {} for key in BASIS}
    for powers, q in terms.items():
        need(powers.count("duration") == 1, "only first-order duration increments supported")
        states = [k for k in powers if k in STORES]
        forcings = [k for k in powers if k in WEATHER]
        quadratic = states == ["soil", "soil"] and len(forcings) == 1
        need((len(states) <= 1 or quadratic) and len(forcings) <= 1 and
             len(powers) == 1 + len(states) + len(forcings), "unsupported non-affine store or weather response")
        label = "soil_squared" if quadratic else (states[0] if states else "bias")
        rows[forcings[0] if forcings else "fixed"][label] = q
    return rows


def _bernstein(row, cap):
    """Three control values on [0, cap]. Evaluations are convex combinations."""
    a = row.get("bias", Q(0))
    b = row.get("soil", 0) * cap
    c = row.get("soil_squared", 0) * cap * cap
    return a, a + b / 2, a + b + c


def _partial(row, store, x):
    return row.get(store, Q(0)) + (2*x*row.get("soil_squared", 0) if store == "soil" else 0)


def _nonnegative(row, cap):
    # The other stores have no finite upper limit.
    return (min(_bernstein(row, cap)) >= 0 and
            all(row.get(k, 0) >= 0 for k in STORES[1:]))


def _premises(rows, key, cap):
    # Linear in weather. Check the constant and both nonnegative rays separately.
    field = {k: term[key] for k, term in rows.items()}
    for name in _FIELDS["Transfers"]:
        need(_nonnegative(field[name], cap), f"unsigned {name} not established")
    vapor = {k: -q for k, q in field["evaporation"].items()}
    vapor["bias"] = vapor.get("bias", 0) + int(key == "potential_evaporation")
    need(_nonnegative(vapor, cap), "potential evaporation ceiling")
    for store in STORES:
        # Each partial is affine in soil and independent of the other stores.
        for x in (Q(0), cap):
            column = {k: _partial(field[k], store, x) for k in STORES + SINKS}
            need(sum(column.values()) == 0 and all(q >= 0 for k, q in column.items() if k != store),
                 "non-contracting or non-conservative augmented Jacobian")
    need(all(field[k].get("bias", 0) >= 0 for k in STORES + SINKS), "outward dry boundary")
    soil = field["soil"]
    need(not any(soil.get(k) for k in STORES[1:]) and
         _bernstein(soil, cap)[-1] <= 0, "outward soil capacity boundary")
    if key == "fixed":
        return
    need(not field["outlet"], "opening outlet needs independent weather support")
    vectors = [field[k] for k in STORES + SINKS]
    need(not any(row.get(k) for row in vectors for k in STORES[1:]),
         "weather sensitivity needs additional finite storage bounds")
    controls = zip(*(_bernstein(row, cap) for row in vectors), strict=True)
    return max(sum(map(abs, column)) for column in controls)


def _dot(row, state):
    return sum((q * (state["soil"]**2 if k == "soil_squared" else state[k])
                for k, q in row.items() if k != "bias"), Q(0))


@dataclass(frozen=True)
class Segment:
    rows: dict
    duration: Q
    jacobian_norm: Q | None



@dataclass(frozen=True)
class Generator:
    coefficients: dict
    weather_norms: dict
    request: dict
    span: object
    capacity: Q
    nonlinear: bool

    def initial(self, opening, errors, area):
        outlet = self.coefficients["outlet"]["fixed"]
        return (area * (_dot(outlet, opening) + outlet.get("bias", 0)),
                area * _dot({k: abs(q) for k, q in outlet.items()}, errors))

    def segment(self, weather):
        need(weather["duration"] > 0 and all(weather[k] >= 0 for k in WEATHER),
             "nonnegative forcing and positive duration required")
        result = {}
        for k, basis in self.coefficients.items():
            row = basis["fixed"].copy()
            for name in WEATHER:
                for variable, q in basis[name].items():
                    row[variable] = row.get(variable, 0) + weather[name] * q
            result[k] = row
        loss = Q(0)
        for store in STORES:
            for x in (Q(0), self.capacity):
                rate = -_partial(result[store], store, x)
                if weather["duration"] * rate > 1:
                    raise LanguageError("StepTooLong", f"Negative Euler retention for {store} at soil={x} m", self.span)
                loss = max(loss, rate)
        # Nonpositive diagonal and zero column sum give absolute column sum 2*loss.
        return Segment(result, weather["duration"], 2*loss if self.nonlinear else None)


def derive(model, parameters):
    cap = Q(parameters["capacity"])
    need(cap > 0 and 0 <= parameters["delivered_fraction"] <= 1, "capacity or delivered fraction")
    rows = {k: _factor(t) for k, t in _equations(model, parameters).items()}
    norms = {name: _premises(rows, name, cap) for name in BASIS}
    del norms["fixed"]
    span = model._spans["advance"]
    data = {"format": "scicert-forecast-generator/1", "source": model.source_sha256,
            "at": export(span), "parameters_si": {k: wire(q) for k, q in parameters.items()},
            "rates_si": {k: {b: {x: wire(q) for x, q in row.items()} for b, row in basis.items()}
                         for k, basis in rows.items()}, "augmented_rows": list(STORES + SINKS),
            "pointwise_rate_norms": {k: wire(q) for k, q in norms.items()},
            "mesh": "one_catchment", "scheme": "forward_euler_constant_weather",
            "stability": "nonnegative_retention_and_augmented_column_contraction",
            "local_error": "h^2*norm1(A*(A*x+b))/2", "residual_target_m": "0/1",
            "scope": "conditional_on_forcing_and_valid_physical_domain"}
    nonlinear = any("soil_squared" in row for basis in rows.values() for row in basis.values())
    if nonlinear:
        data.update({
            "format": "scicert-forecast-generator/2",
            "stability": "nonnegative_endpoint_retention_and_conservative_secant_jacobian",
            "local_error": "h^2*max_norm1(J)*norm1(F(opening))/2",
            "projection": "nearest_even_2^-96_m_clip_soil_to_capacity_add_actual_l1_distance",
            "soil_domain_m": ["0/1", wire(cap)],
            "loss_slope_per_basis_si": {
                key: [wire(-_partial(rows["soil"][key], "soil", x)) for x in (Q(0), cap)]
                for key in BASIS},
            "obligations": {
                "status": "pending_independent_proof",
                "requires": ["typed_path_matches_witness", "bernstein_flux_and_forcing_bounds",
                             "inward_soil_boundaries", "endpoint_jacobian_convex_interpolation",
                             "nonnegative_euler_retention_per_weather_segment",
                             "augmented_variational_flow_l1_contraction",
                             "taylor_integral_on_constant_forcing_slab",
                             "hourly_reset_and_signed_projection_transport"],
                "retired": ["constant_matrix_semigroup", "affine_second_derivative"]}})
    if getattr(model, "stages", 1) == 2:
        data["euler_stage_bound"] = data["local_error"]
        data.update(scheme="ssprk2_constant_weather",
                    local_error="first_euler_bound_plus_augmented_distance_to_first_euler_image",
                    stage_obligations=["two_admissible_euler_maps", "same_slab_and_parameters",
                                       "half_sum_conservation_for_stores_and_external_fluxes",
                                       "triangle_transport_to_the_continuous_target"],
                    order_certificate="no_second_order_global_error_claim")
    return Generator(rows, norms, {**data, "identity": digest(data)}, span, cap, nonlinear)


def defect(operator, opening, h, witness):
    """Bound the Taylor remainder on one constant weather slab."""
    need(h == operator.duration, "duration differs from stability calculation")
    rows = operator.rows
    rates = {k: _dot(row, opening) + row.get("bias", 0) for k, row in rows.items()}
    for k, value in witness.transfers.items():
        need(value == h * rates[k], f"Source and symbolic transfer disagree for {k}")
    for k in STORES:
        need(witness.closing[k] == opening[k] + h * rates[k],
             f"Source and symbolic increment disagree for {k}")
    if operator.jacobian_norm is not None:
        # Along the exact orbit F evolves by the variational equation J(t)F.
        return h*h * operator.jacobian_norm * sum(abs(rates[k]) for k in STORES + SINKS) / 2
    return h*h * sum(abs(_dot(rows[k], rates)) for k in STORES + SINKS) / 2


def bounded_step(model, parameters, state, weather, operator):
    """Two admissible Euler stages give the SSPRK(2,2) convex update.

    The returned witness covers one interval. The two stage evaluations
    see identical weather. Impulses and measured quantities occur once.
    """
    first = model.step(state, parameters, weather)
    radius = defect(operator,state,weather["duration"],first)
    if getattr(model, "stages", 1) == 1:
        return first, radius
    from .forecast_model import SegmentWitness
    second = model.step(first.closing, parameters, weather)
    # Confirm the second substitution too. Its continuous Euler error
    # is not the error of the convex update.
    defect(operator, first.closing, weather["duration"], second)
    closing = {k: (state[k]+second.closing[k])/2 for k in STORES}
    transfers = {k: (v+second.transfers[k])/2 for k,v in first.transfers.items()}
    correction = sum(abs(closing[k]-first.closing[k]) for k in STORES)
    correction += sum(abs(transfers[k]-first.transfers[k]) for k in SINKS)
    residual = sum(closing.values()) - sum(state.values()) - transfers["precipitation"]
    residual += sum(transfers[k] for k in SINKS)
    need(residual == 0, "Two-stage water balance is open")
    return SegmentWitness(state,closing,transfers,residual,model.source_sha256), radius+correction
