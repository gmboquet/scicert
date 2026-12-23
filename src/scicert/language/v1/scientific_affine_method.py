"""Exact Taylor defect and error work from a selected native affine inventory IVP."""

from fractions import Fraction as Q
from math import ceil, factorial

from .ast import LanguageError, export
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_support import _coordinate, budget, fields, label, need
from .studies.balance import bounded, growth_bound, logarithmic_growth_rate, taylor_step
from .types import unit_info


FORMAT = "joint_affine_taylor/1"
_LIMIT = 256


def selected(node):
    return node.kind == "record_value" and any(
        item["name"] == "kind" and item["value"].kind == "string"
        and item["value"]["value"].startswith("joint_affine_taylor/") for item in node["members"])


def _rates(model, names, dimension, site):
    derivatives = list(unit_info("s")[0])
    rate_dimension = [x - y for x, y in zip(dimension, derivatives, strict=True)]
    inverse_time = [-y for y in derivatives]
    rates = {}
    for row in model["rhs"]:
        alias = row["derivative_of"]
        need(alias in names and alias not in rates, "METHOD_AFFINE_SOURCE",
             "require exactly one source-derived differential row per inventory", site)
        offset, slopes, powers_seen = Q(0), {}, set()
        for term in row["terms"]:
            power = tuple(term["powers"])
            degree = sum(power)
            need(len(power) == len(names) and all(entry in (0, 1) for entry in power)
                 and degree <= 1 and power not in powers_seen
                 and term["unit"] == (rate_dimension if degree == 0 else inverse_time),
                 "METHOD_AFFINE_SOURCE", "require dimensioned constant or affine source terms", site)
            powers_seen.add(power)
            value = bounded(read(term["coefficient"]))
            if degree:
                slopes[names[power.index(1)]] = value
            else:
                offset = value
        rates[alias] = offset, slopes
    need(rates.keys() == set(names), "METHOD_AFFINE_SOURCE", "the coupled model is missing a differential row", site)
    return rates


def _domain_warrant(names, rates, initial, domain, duration, columns):
    directed = {}
    for key, (offset, row) in rates.items():
        lo, hi = domain[key]
        diagonal = row.get(key, Q(0))
        derivatives = [sorted(row[name] * bound for bound in domain[name]) for name in row if name != key]
        lower = offset + diagonal * lo + sum((band[0] for band in derivatives), Q(0))
        upper = offset + diagonal * hi + sum((band[1] for band in derivatives), Q(0))
        directed[key] = [bounded(lower), bounded(upper)]
    if all(a >= 0 and b <= 0 for a, b in directed.values()):
        return {"kind": "CONDITIONAL_INWARD_RECTANGLE",
                "lower_face_min_upper_face_max_si": {k: list(map(wire, v)) for k, v in directed.items()}}
    positive = all(rates[key][0] >= 0 and all(n == key or v >= 0 for n, v in rates[key][1].items())
                   for key in names)
    total_upper = bounded(sum((initial[key][1] for key in names), Q(0))
                          + duration * sum((rates[key][0] for key in names), Q(0)))
    if positive and all(v == 0 for v in columns.values()) and all(
        domain[key][0] == 0 and total_upper <= domain[key][1] for key in names
    ):
        return {"kind": "CONDITIONAL_NONNEGATIVE_COMMON_TOTAL", "maximum_total_si": wire(total_upper)}
    return {"kind": "OPEN_AFFINE_PHYSICAL_DOMAIN_COVERAGE"}


def _size(values, norm):
    return sum(map(abs, values), Q(0)) if norm == "one" else max(map(abs, values))


def _attempt(names, rates, opening, bands, knots, order, norm, external, level):
    current = opening.copy()
    inherited = bounded(_size([(b - a) / 2 for a, b in bands.values()], norm))
    discretization = Q(0)
    steps = []
    for start, stop in zip(knots, knots[1:]):
        h = bounded(stop - start)
        chosen, growth = growth_bound(names, rates, h)
        if chosen != norm:
            raise AssertionError("the same affine generator changed its error norm")
        closing, slope, acceleration, defect = taylor_step(names, current, rates, h, order)
        moment = bounded(_size(defect.values(), norm) * h ** (order + 1) / factorial(order + 1))
        start_error = bounded(inherited + discretization)
        inherited = bounded(growth * inherited)
        discretization = bounded(growth * (discretization + moment))
        error = bounded(inherited + discretization)
        inventory_defect = bounded(sum((closing[key] - current[key] for key in names), Q(0)) - h * external)
        statement = {"interval_s": [wire(start), wire(stop)], "level": level,
                     "polynomial_coefficients_si": {
                         key: [wire(current[key]), wire(slope[key])] +
                         ([wire(acceleration[key] / 2)] if order == 2 else []) for key in names
                     },
                     "closing_si": {name: wire(closing[name]) for name in names},
                     "residual_power": order,
                     "residual_coefficient_si": {key: wire(-defect[key] / factorial(order)) for key in names},
                     "residual_norm_integral_si": wire(moment), "growth_upper": wire(growth),
                     "start_error_upper_si": wire(start_error), "initial_uncertainty_upper_si": wire(inherited),
                     "numerical_defect_upper_si": wire(discretization), "same_ivp_error_upper_si": wire(error),
                     "discrete_inventory_defect_si": wire(inventory_defect)}
        steps.append({**statement, "identity": digest(statement)})
        current = closing
    return steps


def _trace(names, rates, initial, grid, order, norm, maximum, tolerance, endpoint, external, steps_allowed, halvings):
    centre = {name: bounded((band[0] + band[1]) / 2) for name, band in initial.items()}
    subdivisions = [ceil((b - a) / maximum) for a, b in zip(grid, grid[1:])]
    attempts = []
    work = 0
    for level in range(halvings + 1):
        counts = [count << level for count in subdivisions]
        cost = sum(counts)
        if work + cost > steps_allowed:
            attempts.append({"level": level, "steps_required": cost, "status": "OPEN_AFFINE_WORK_BUDGET"})
            break
        knots = [a + (b - a) * i / n for a, b, n in zip(grid[:-1], grid[1:], counts, strict=True) for i in range(n)]
        knots.append(grid[-1])
        work += cost
        try:
            steps = _attempt(names, rates, centre, initial, knots, order, norm, external, level)
        except LanguageError as error:
            attempts.append({"level": level, "steps_required": cost, "status": "OPEN_AFFINE_GAIN_OR_ARITHMETIC",
                             "diagnostic": error.message})
            continue
        path_error = max(read(item["same_ivp_error_upper_si"]) for item in steps)
        endpoint_error = read(steps[-1]["same_ivp_error_upper_si"])
        accepted = path_error <= tolerance and endpoint_error <= endpoint
        trials = {"level": level, "steps": steps, "path_error_upper_si": wire(path_error),
                  "endpoint_error_upper_si": wire(endpoint_error),
                  "status": "CONDITIONAL_IVP_TOLERANCES_MET" if accepted else "REFUSED_AFFINE_ERROR_TOLERANCE"}
        attempts.append(trials)
        if accepted:
            return {"status": "CONDITIONAL_AFFINE_IVP_ENCLOSURE", "attempts": attempts, "selected_level": level}
    return {"status": "OPEN_AFFINE_IVP_ENCLOSURE", "attempts": attempts, "selected_level": None}


def lower(node, step_node, method):
    spec = fields(node, {"kind", "order", "refinements", "path_tolerance"})
    need(label(spec["kind"]) == FORMAT, "METHOD_AFFINE_KIND", "select the supported joint affine Taylor method", node)
    coupling = method.get("coupling_admissibility", {})
    joint = coupling.get("joint_reference")
    need(joint is not None and joint["kind"] == "two_inventory_affine", "METHOD_AFFINE_SOURCE",
         "the method needs the exact coupled affine inventory IVP", node)
    native, request = joint["native_model"], joint["native_request"]
    names = [state["name"] for state in native["states"]]
    dimension = native["states"][0]["unit"]
    need(len(names) > 0 and all(state["unit"] == dimension for state in native["states"]), "METHOD_AFFINE_UNIT",
         "the unscaled error norm requires commensurate extensive inventory units", node)
    maximum = _coordinate(step_node, list(unit_info("s")[0]))
    path_tolerance = _coordinate(spec["path_tolerance"], dimension)
    need(maximum > 0 and path_tolerance >= 0, "METHOD_AFFINE_TOLERANCE",
         "use positive time steps and a nonnegative path tolerance in the inventory unit", node)
    order = budget(spec["order"], positive=True, maximum=2)
    halvings = budget(spec["refinements"], maximum=12)
    rates = _rates(native, names, dimension, node)
    lo, hi = map(read, request["horizon"])
    grid = sorted({read(k) for component in request["component_grids"] for k in component["knots"]})
    need(grid[0] == lo < hi == grid[-1], "METHOD_AFFINE_CLOCK",
         "the source-selected union grid must cover the entire IVP horizon", node)
    initial = {name: tuple(map(read, request["initial_intervals"][name])) for name in names}
    domain = {state["name"]: tuple(map(read, state["domain"])) for state in native["states"]}
    columns = {n: sum((row.get(n, Q(0)) for _, row in rates.values()), Q(0)) for n in names}
    external = read(joint["total_external_rate_si"])
    need(all(not value for value in columns.values()) and sum((offset for offset, _ in rates.values()), Q(0)) == external,
         "METHOD_AFFINE_CONSERVATION", "the shared flow must cancel and leave the authored external rate", node)
    endpoint = request["endpoint"]
    interface, = coupling["interfaces"]
    second_dimension = unit_info("s")[0]
    coefficient_units = [[d - k * t for d, t in zip(dimension, second_dimension, strict=True)]
                         for k in range(order + 2)]
    norm, growth_rate = logarithmic_growth_rate(names, rates)
    plan = _trace(names, rates, initial, grid, order, norm, maximum, path_tolerance,
                  read(endpoint["maximum_absolute_error"]), external, min(method["budget"], _LIMIT), halvings)
    result = {"format": FORMAT, "system": method["system"], "joint_source": joint["identity"],
              "equations": joint["physical_residuals"], "inventories": joint["state_ports"],
              "native_request": joint["native_request_sha256"], "operator": joint["subject"]["outward_operator"],
              "interface": joint["subject"]["interface"],
              "interface_residual": {"request": interface["identity"], "target": interface["residual"],
                                     "maximum_absolute_si": interface["maximum_absolute_residual_si"],
                                     "status": joint["independent_interface_residual"]},
              "time": coupling["clock"], "component_grids": request["component_grids"],
              "required_knots_s": list(map(wire, grid)), "time_step_limit_s": wire(maximum),
              "spatial_support": native["spatial_scope"], "state_unit": dimension,
              "order": order, "maximum_dyadic_refinements": halvings, "norm": norm,
              "path_tolerance_si": wire(path_tolerance), "endpoint_target": endpoint,
              "polynomial_coefficient_units": coefficient_units[:-1],
              "residual_coefficient_unit": coefficient_units[-1],
              "exact_rational_roundoff_si": "0/1", "stopping_rule": "full_path_and_selected_endpoint_tolerances",
              "continuum_defect": "polynomial_derivative_minus_source_rate",
              "propagation": "logarithmic_norm_with_rational_upper_for_semigroup",
              "logarithmic_rate_upper_per_s": wire(growth_rate),
              "admissible_domain": _domain_warrant(names, rates, initial, domain, hi - lo, columns),
              "physical_reduction": joint["physical_reduction"], "trajectory_replay": joint["solver_replay"],
              "plan": plan, "execution_authorized": False, "at": export(node.span)}
    return {**result, "identity": digest(result)}
