"""Original-byte checks for a periodic upwind and implicit quadratic split."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _digest, _fields
from .rational import format_q, rational


REQUEST = "scicert-periodic-reactive-split-request/1"
PACKET = "scicert-periodic-reactive-split-report/1"
RESULT = "scicert-periodic-reactive-split-result/1"
UNSPLIT_REQUEST = "scicert-periodic-reactive-unsplit-request/1"
UNSPLIT_RESULT = "scicert-periodic-reactive-unsplit-result/1"
CONTINUUM_REQUEST = "scicert-periodic-reactive-unsplit-request/2"
CONTINUUM_RESULT = "scicert-periodic-reactive-unsplit-result/2"
_ORIGINALS = {
    "grid": ("scicert-periodic-reactive-grid/1", {"width", "cells", "upstream"}),
    "clock": ("scicert-periodic-reactive-clock/1", {"start", "finish"}),
    "transport": ("scicert-periodic-upwind-method/1", {"grid_digest", "clock_digest", "velocity"}),
    "field": ("scicert-periodic-mobile-field/1", {"grid_digest", "averages"}),
    "schedule": (
        "scicert-reactive-cell-schedule/1",
        {"grid_digest", "clock_digest", "transport_digest", "field_digest", "cells"},
    ),
}
ORIGINAL_ROLES = tuple(role + "_digest" for role in _ORIGINALS)
_STATE_FIELDS = {"mobile", "product", "concentration"}
_STEP_FIELDS = {"id", "start", "finish", "volume", "rate", "residual_tolerance", "reset"}


def _number(value, budget):
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _label(value, code):
    require(type(value) is str and bool(value) and value == value.strip(), code)


def _same_report(observed, expected, budget, code):
    limits = budget.limits
    require(canonical(observed, limits) == canonical(expected, limits), code)


def _read_originals(request, attachments, remaining, budget):
    originals = {}
    for role, (document_format, fields) in _ORIGINALS.items():
        pin = _digest(request[role + "_digest"], "REACTIVE_SPLIT_DIGEST")
        raw = attachments.get(pin)
        require(type(raw) is bytes, "REACTIVE_SPLIT_ORIGINAL", role)
        remaining -= len(raw)
        require(remaining >= 0, "BYTE_LIMIT")
        require(raw_digest(raw) == pin, "REACTIVE_SPLIT_ORIGINAL_PIN", role)
        document = _fields(decode(raw, budget.limits), fields | {"format"}, "REACTIVE_SPLIT_ORIGINAL_FIELDS")
        require(document["format"] == document_format, "REACTIVE_SPLIT_ORIGINAL_FORMAT", role)
        require(all(document[name] == request[name] for name in fields.intersection(ORIGINAL_ROLES)),
                "REACTIVE_SPLIT_ORIGINAL_SCOPE", role)
        originals[role] = document
    return originals


def _upwind(grid, clock, method, field, maximum_cells, budget):
    cells = grid["cells"]
    require(type(cells) is list and bool(cells), "REACTIVE_SPLIT_GRID")
    require(type(maximum_cells) is int and 0 < len(cells) <= maximum_cells,
            "REACTIVE_SPLIT_CELL_LIMIT")
    for cell in cells:
        _label(cell, "REACTIVE_SPLIT_CELL_ID")
    require(len(cells) == len(set(cells)), "REACTIVE_SPLIT_CELL_ID")
    upstream = grid["upstream"]
    require(type(upstream) is list and len(upstream) == len(cells) and
            all(type(index) is int and index == (cell - 1) % len(cells)
                for cell, index in enumerate(upstream)), "REACTIVE_SPLIT_PERIODIC_STENCIL")
    width = _number(grid["width"], budget)
    start, finish = (_number(clock[role], budget) for role in ("start", "finish"))
    velocity = _number(method["velocity"], budget)
    require(width > 0 and start < finish and velocity >= 0, "REACTIVE_SPLIT_TRANSPORT_DOMAIN")
    courant = budget.fraction((finish - start) * velocity / width)
    require(courant <= 1, "REACTIVE_SPLIT_CFL")
    values = field["averages"]
    require(type(values) is list and len(values) == len(cells), "REACTIVE_SPLIT_FIELD")
    initial = [_number(raw, budget) for raw in values]
    require(all(value >= 0 for value in initial), "REACTIVE_SPLIT_FIELD")
    transported = [budget.fraction((1 - courant) * value + courant * initial[upstream[index]])
                   for index, value in enumerate(initial)]
    outgoing = [budget.fraction(velocity * value) for value in initial]
    report = {
        "values": [format_q(value) for value in transported],
        "outgoing": [format_q(value) for value in outgoing],
        "initially_wet": [value > 0 for value in initial],
        "finally_wet": [value > 0 for value in transported],
    }
    return start, finish, cells, width, initial, transported, courant, report


def _state(mobile, product, volume, budget):
    concentration = budget.fraction(mobile / volume)
    return {"mobile": format_q(mobile), "product": format_q(product),
            "concentration": format_q(concentration)}


def _check_reset(reset, time, previous_volume, next_volume, budget):
    if reset is None:
        require(previous_volume == next_volume, "REACTIVE_SPLIT_RESET_REQUIRED")
        return
    reset = _fields(reset, {"id", "time", "from_volume", "to_volume"}, "REACTIVE_SPLIT_RESET")
    _label(reset["id"], "REACTIVE_SPLIT_RESET")
    actual = tuple(_number(reset[key], budget) for key in ("time", "from_volume", "to_volume"))
    require(actual == (time, previous_volume, next_volume) and previous_volume != next_volume,
            "REACTIVE_SPLIT_RESET")


def _check_cell(cell, selected, observed, transported_mass, clock, maximum_error, budget):
    selected = _fields(selected, {"cell", "initial_volume", "stored_product", "maximum_substeps", "substeps"},
                       "REACTIVE_SPLIT_CELL_SELECTION")
    observed = _fields(observed, {"cell", "post_transport", "substeps", "terminal"},
                       "REACTIVE_SPLIT_CELL_OBSERVATIONS")
    require(cell == selected["cell"] == observed["cell"], "REACTIVE_SPLIT_CELL_SCOPE")
    time, finish = clock
    mobile = transported_mass
    volume, product = (_number(selected[key], budget) for key in ("initial_volume", "stored_product"))
    require(volume > 0 and product >= 0, "REACTIVE_SPLIT_CELL_INITIAL")
    total = budget.fraction(mobile + product)
    _same_report(observed["post_transport"], _state(mobile, product, volume, budget), budget,
                 "REACTIVE_SPLIT_POST_TRANSPORT")

    substeps, actual = selected["substeps"], observed["substeps"]
    require(type(substeps) is list and type(actual) is list and len(substeps) == len(actual),
            "REACTIVE_SPLIT_SUBSTEP_SEQUENCE")
    maximum_substeps = selected["maximum_substeps"]
    require(type(maximum_substeps) is int and 0 < len(substeps) <= maximum_substeps,
            "REACTIVE_SPLIT_SUBSTEP_LIMIT")
    mobile_radius = product_radius = Fraction(0)
    residuals = []
    for step, observation in zip(substeps, actual, strict=True):
        step = _fields(step, _STEP_FIELDS, "REACTIVE_SPLIT_SUBSTEP")
        _label(step["id"], "REACTIVE_SPLIT_SUBSTEP_ID")
        observation = _fields(observation, {"selected_sha256", "prepared", "after"},
                              "REACTIVE_SPLIT_SUBSTEP_OBSERVATION")
        require(observation["selected_sha256"] == raw_digest(canonical(step, budget.limits)),
                "REACTIVE_SPLIT_SUBSTEP_SCOPE")

        start, end, active, rate, tolerance = (_number(step[key], budget) for key in
                                               ("start", "finish", "volume", "rate", "residual_tolerance"))
        require(time == start < end <= finish, "REACTIVE_SPLIT_SUBSTEP_CLOCK")
        require(active > 0 and rate >= 0 and tolerance >= 0, "REACTIVE_SPLIT_REACTION_DOMAIN")
        _check_reset(step["reset"], time, volume, active, budget)
        _same_report(observation["prepared"], _state(mobile, product, active, budget), budget,
                     "REACTIVE_SPLIT_PREPARED_STATE")

        after = _fields(observation["after"], _STATE_FIELDS, "REACTIVE_SPLIT_REACTION_STATE")
        next_mobile, next_product = (_number(after[key], budget) for key in ("mobile", "product"))
        require(0 <= next_mobile <= mobile and next_product >= 0
                and budget.fraction(next_mobile + next_product) == total,
                "REACTIVE_SPLIT_REACTION_BALANCE")
        _same_report(after, _state(next_mobile, next_product, active, budget), budget,
                     "REACTIVE_SPLIT_CONCENTRATION")
        coefficient = budget.fraction((end - start) * rate / active ** 2)
        residual = budget.fraction(abs(next_mobile + coefficient * next_mobile ** 2 - mobile))
        require(residual <= tolerance, "REACTIVE_SPLIT_REACTION_RESIDUAL")
        residuals.append(format_q(residual))

        # Accumulate the independently selected error allowances. The product
        # error can include both the incoming mobile and its post-step error.
        product_radius = budget.fraction(product_radius + 2 * mobile_radius + tolerance)
        mobile_radius = budget.fraction(mobile_radius + tolerance)
        time, volume, mobile, product = end, active, next_mobile, next_product

    require(time == finish, "REACTIVE_SPLIT_TERMINAL_CLOCK")
    terminal = _state(mobile, product, volume, budget)
    _same_report(observed["terminal"], terminal, budget, "REACTIVE_SPLIT_TERMINAL_FIELD")
    concentration_radius = budget.fraction(mobile_radius / volume)
    require(concentration_radius <= maximum_error, "REACTIVE_SPLIT_ACCURACY")
    receipt = {
        "cell": cell, "terminal": terminal, "terminal_volume": format_q(volume),
        "mass_total": format_q(total), "observed_residuals": residuals,
        "radius": {"mobile": format_q(mobile_radius), "product": format_q(product_radius),
                   "concentration": format_q(concentration_radius)},
    }
    return receipt, budget.fraction(mobile + product)


def verify_reactive_split(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                          attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Check the selected finite split discretization and its real-reference radii."""
    result, _, _, _ = _check_split(request_raw, packet_raw, adopted_digest, attachments, Budget(limits))
    return result


def _check_split(request_raw, packet_raw, adopted_digest, attachments, budget, *, outer_bytes=0):
    limits = budget.limits
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "REACTIVE_SPLIT_ATTACHMENTS")
    remaining = limits.bytes - outer_bytes - len(request_raw) - len(packet_raw)
    require(remaining >= 0, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "REACTIVE_SPLIT_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), set(ORIGINAL_ROLES) |
                      {"format", "maximum_cells", "maximum_concentration_error"}, "REACTIVE_SPLIT_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "request_digest", "transport_report", "cells"},
                     "REACTIVE_SPLIT_PACKET")
    require(request["format"] == REQUEST and packet["format"] == PACKET, "REACTIVE_SPLIT_FORMAT")
    require(packet["request_digest"] == adopted_digest, "REACTIVE_SPLIT_REQUEST_BINDING")
    originals = _read_originals(request, attachments, remaining, budget)
    start, finish, cells, width, initial, transported, courant, report = _upwind(
        originals["grid"], originals["clock"], originals["transport"], originals["field"],
        request["maximum_cells"], budget,
    )
    _same_report(packet["transport_report"], report, budget, "REACTIVE_SPLIT_TRANSPORT_REPORT")
    selected, observed = originals["schedule"]["cells"], packet["cells"]
    require(type(selected) is list and type(observed) is list and len(selected) == len(observed) == len(cells),
            "REACTIVE_SPLIT_GRID_COVERAGE")
    maximum_error = _number(request["maximum_concentration_error"], budget)
    require(maximum_error >= 0, "REACTIVE_SPLIT_ACCURACY")
    cell_results = []
    terminal_total = Fraction(0)
    for cell, plan, capture, value in zip(cells, selected, observed, transported, strict=True):
        result, total = _check_cell(cell, plan, capture, budget.fraction(width * value),
                                    (start, finish), maximum_error, budget)
        cell_results.append(result)
        terminal_total = budget.fraction(terminal_total + total)
    initial_total = budget.fraction(width * sum(initial) +
                                   sum(_number(plan["stored_product"], budget) for plan in selected))
    require(initial_total == terminal_total, "REACTIVE_SPLIT_GRID_BALANCE")
    result = {
        "format": RESULT,
        "status": "CONDITIONAL_HOST_SPLIT_ENCLOSURE",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "originals": {key: request[key] for key in ORIGINAL_ROLES},
        "transport_report": report,
        "start": format_q(start), "finish": format_q(finish), "courant": format_q(courant),
        "mass_total": format_q(terminal_total),
        "maximum_concentration_error": request["maximum_concentration_error"],
        "cells": cell_results,
        "reference_scope": "periodic-upwind-then-per-cell-implicit-backward-euler",
        "native_kernel_checked": False,
        "continuum_and_splitting_error_established": False,
        "physical_qualification_established": False,
    }
    return result, originals, observed, (initial, transported)


def _comparison_path(plan, capture, opening_mass, transported_mass, start, finish, budget):
    previous_time, previous_mass = start, opening_mass
    duration = budget.fraction(finish - start)
    shift = budget.fraction(opening_mass - transported_mass)
    segments = []
    for step, recorded in zip(plan["substeps"], capture["substeps"], strict=True):
        end = _number(step["finish"], budget)
        candidate = _number(recorded["after"]["mobile"], budget)
        # Fade the displacement due to transport across the original macrostep.
        # Clip at the selected knots so the affine path stays nonnegative.
        adjusted_mass = max(Fraction(0), budget.fraction(candidate + (finish - end) * shift / duration))
        slope = budget.fraction((adjusted_mass - previous_mass) / (end - previous_time))
        rate = _number(step["rate"], budget)
        volume = _number(step["volume"], budget)
        coefficient = budget.fraction(rate / volume ** 2)
        segments.append((previous_time, end, previous_mass, slope, coefficient))
        previous_time, previous_mass = end, adjusted_mass
    return segments


def _interval_defect(cell, upstream, duration, transport, budget):
    left, slope, reaction = cell
    inlet_left, inlet_slope, _ = upstream

    # Coefficients on the unit interval, so endpoint and interior contact
    # values can be evaluated with rational arithmetic.
    change = budget.fraction(duration * slope)
    inlet_change = budget.fraction(duration * inlet_slope)
    constant = budget.fraction(slope - transport * (inlet_left - left) + reaction * left ** 2)
    linear = budget.fraction(-transport * (inlet_change - change) + 2 * reaction * left * change)
    quadratic = budget.fraction(reaction * change ** 2)
    right = budget.fraction(constant + linear + quadratic)
    maximum = max(abs(constant), abs(right))
    if -2 * quadratic < linear < 0:
        interior = budget.fraction(constant - linear ** 2 / (4 * quadratic))
        maximum = max(maximum, abs(interior))
    return maximum


def _characteristic_comparison(opening, index, upstream, courant, reaction_integral, volume, budget):
    # A spatially constant coefficient gives the same scalar decay along
    # each characteristic. The footprint crosses at most one cell boundary.
    def reacted(mass):
        denominator = budget.fraction(1 + reaction_integral * mass)
        return budget.fraction(mass / denominator / volume)

    local, inflow = reacted(opening[index]), reacted(opening[upstream])
    exact = budget.fraction((1 - courant) * local + courant * inflow)
    # The reacted initial extrema solve the same-grid ODE as constant
    # spatial states. Order preservation traps the same-grid endpoint
    # between these bounds regardless of the original split approximation.
    return exact, reacted(min(opening)), reacted(max(opening))


def verify_reactive_unsplit(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                            attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Bound the split endpoint on its grid, optionally against a continuum profile."""
    budget = Budget(limits)
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "REACTIVE_SPLIT_ATTACHMENTS")
    require(len(request_raw) + len(packet_raw) <= budget.limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "REACTIVE_UNSPLIT_REQUEST_PIN")
    request = _fields(decode(request_raw, budget.limits), {
        "format", "split_request_digest", "target_cell", "maximum_intervals", "maximum_concentration_error",
    }, "REACTIVE_UNSPLIT_REQUEST")
    require(request["format"] in (UNSPLIT_REQUEST, CONTINUUM_REQUEST), "REACTIVE_UNSPLIT_FORMAT")
    use_continuum = request["format"] == CONTINUUM_REQUEST
    _label(request["target_cell"], "REACTIVE_UNSPLIT_TARGET")
    maximum = _number(request["maximum_concentration_error"], budget)
    require(maximum >= 0, "REACTIVE_UNSPLIT_ACCURACY")
    interval_limit = request["maximum_intervals"]
    require(type(interval_limit) is int and interval_limit > 0, "REACTIVE_UNSPLIT_INTERVAL_LIMIT")

    split_request = _digest(request["split_request_digest"], "REACTIVE_UNSPLIT_SPLIT_DIGEST")
    split, originals, observed, (initial, transported) = _check_split(
        attachments.get(split_request), packet_raw, split_request, attachments, budget, outer_bytes=len(request_raw),
    )
    grid = originals["grid"]
    require(request["target_cell"] in grid["cells"], "REACTIVE_UNSPLIT_TARGET")
    index = grid["cells"].index(request["target_cell"])
    cell = split["cells"][index]
    width = _number(grid["width"], budget)
    start, finish = (_number(split[role], budget) for role in ("start", "finish"))
    transport = budget.fraction(_number(originals["transport"]["velocity"], budget) / width)
    opening = [budget.fraction(width * average) for average in initial]
    paths = [
        _comparison_path(plan, capture, mass, budget.fraction(width * average), start, finish, budget)
        for plan, capture, mass, average in zip(
            originals["schedule"]["cells"], observed, opening, transported, strict=True,
        )
    ]
    times = sorted({start} | {end for path in paths for _, end, _, _, _ in path})
    require(len(times) - 1 <= interval_limit, "REACTIVE_UNSPLIT_INTERVAL_LIMIT")

    # At a coordinate of largest absolute error, the cyclic transport generator
    # cannot increase that error. The diagonal reaction is dissipative between
    # nonnegative states. Integrate the max-norm defect across the union clock.
    cursors = [0] * len(paths)
    accumulated = reaction_integral = Fraction(0)
    intervals = []
    for left, right in zip(times, times[1:]):
        duration = budget.fraction(right - left)
        states = []
        for position, path in enumerate(paths):
            segment_start, end, mass, slope, coefficient = path[cursors[position]]
            if end == left:
                cursors[position] += 1
                segment_start, _, mass, slope, coefficient = path[cursors[position]]
            states.append((budget.fraction(mass + (left - segment_start) * slope), slope, coefficient))
        if use_continuum:
            active = states[0][2]
            require(all(state[2] == active for state in states), "REACTIVE_UNSPLIT_SPATIAL_COEFFICIENT")
            reaction_integral = budget.fraction(reaction_integral + duration * active)
        defect = max(_interval_defect(state, states[inlet], duration, transport, budget)
                     for state, inlet in zip(states, grid["upstream"], strict=True))
        accumulated = budget.fraction(accumulated + duration * defect)
        intervals.append({
            "start": format_q(left), "finish": format_q(right), "maximum_defect": format_q(defect),
            "accumulated_mobile_radius": format_q(accumulated),
        })

    # The constant box [0, max(opening)] is invariant under periodic transport
    # and nonnegative reaction. Intersect it with the defect enclosure.
    volume = _number(cell["terminal_volume"], budget)
    center = _number(cell["terminal"]["mobile"], budget)
    lower = budget.fraction(max(Fraction(0), center - accumulated) / volume)
    upper = budget.fraction(min(max(opening), center + accumulated) / volume)
    concentration = budget.fraction(center / volume)
    radius = budget.fraction(max(concentration - lower, upper - concentration))
    result = {
        "format": UNSPLIT_RESULT,
        "status": "CONDITIONAL_HOST_SEMIDISCRETE_ENCLOSURE",
        "request_digest": adopted_digest,
        "split_request_digest": split_request,
        "packet_digest": split["packet_digest"],
        "originals": split["originals"],
        "intervals": intervals,
        "target_cell": request["target_cell"],
        "terminal_volume": cell["terminal_volume"],
        "concentration": cell["terminal"]["concentration"],
        "reference_concentration": {"lower": format_q(lower), "upper": format_q(upper)},
        "concentration_radius": format_q(radius),
        "maximum_concentration_error": request["maximum_concentration_error"],
        "accuracy_status": "WITHIN_TOLERANCE" if radius <= maximum else "OPEN",
        "reference_scope": "simultaneous-periodic-upwind-semidiscretization-with-piecewise-quadratic-reaction",
        "native_kernel_checked": False,
        "continuum_spatial_error_established": False,
        "physical_qualification_established": False,
    }
    if use_continuum:
        courant = _number(split["courant"], budget)
        exact, minimum, maximum_reacted = _characteristic_comparison(
            opening, index, grid["upstream"][index], courant, reaction_integral, volume, budget,
        )
        lower, upper = max(lower, minimum), min(upper, maximum_reacted)
        require(lower <= upper, "REACTIVE_UNSPLIT_SPATIAL_ENCLOSURE")
        same_grid_radius = budget.fraction(max(abs(concentration - lower), abs(concentration - upper)))
        spatial_radius = budget.fraction(max(abs(exact - lower), abs(exact - upper)))
        combined_radius = budget.fraction(same_grid_radius + spatial_radius)
        result.update(
            format=CONTINUUM_RESULT,
            status="CONDITIONAL_HOST_CONTINUUM_ENCLOSURE",
            reference_concentration={"lower": format_q(lower), "upper": format_q(upper)},
            concentration_radius=format_q(combined_radius),
            accuracy_status="WITHIN_TOLERANCE" if combined_radius <= maximum else "OPEN",
            reference_scope="periodic-piecewise-constant-mobile-field-with-spatially-uniform-quadratic-loss",
            continuum_spatial_error_established=True,
            continuum_comparison={
                "reaction_integral": format_q(reaction_integral),
                "reference_concentration": format_q(exact),
                "reacted_extrema_concentration": {"lower": format_q(minimum), "upper": format_q(maximum_reacted)},
                "same_grid_radius": format_q(same_grid_radius),
                "spatial_radius": format_q(spatial_radius),
                "combined_radius": format_q(combined_radius),
            },
        )
    return result
