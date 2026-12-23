"""Lower an authored fixed-face exchange to a two-inventory affine joint IVP."""

from fractions import Fraction

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError
from scicert.numerics import nonlinear_coupling as ode

from . import physical_models as pm
from .ast import LanguageError, Node, export
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .physical_affine import linearize
from .physical_source import _expression
from .scientific_boundary_guard_checks import clock_datum
from .scientific_schedule import wire_bounds
from .scientific_support import _coordinate, elements, fields, label, need


_ALIASES = ("source_inventory", "receiving_inventory")


def _relabeled_rate(node, names):
    if node.kind in {"number", "quantity"}:
        return node
    if node.kind == "name":
        name = node["name"]
        need(name in names, "COUPLING_JOINT_RATE", "use only the source inventory and exact registered parameters", node)
        return Node("name", {"name": names[name]}, node.span)
    if node.kind == "unary" and node["op"] in {"+", "-"}:
        return Node("unary", {"op": node["op"], "operand": _relabeled_rate(node["operand"], names)}, node.span)
    need(node.kind == "binary" and node["op"] in {"+", "-", "*", "/"}, "COUPLING_JOINT_RATE",
         "the selected exchange must be autonomous affine arithmetic", node)
    return Node("binary", {"op": node["op"], "left": _relabeled_rate(node["left"], names),
                           "right": _relabeled_rate(node["right"], names)}, node.span)


def _storage_bounds(law, node):
    opening = tuple(map(parse_rational, law["opening"]["value_si"]))
    admissible = tuple(map(parse_rational, law["opening"]["admissible_si"]))
    need(admissible[0] < admissible[1], "COUPLING_JOINT_DOMAIN", "a native trajectory needs a nondegenerate state box", node)
    return opening, admissible


def _constant_external(law, interface_port, node):
    total = Fraction(0)
    selected = False
    for term in law["terms"]:
        if term.get("flux_kind") == "interface" and term["port"] == interface_port:
            selected = True
            continue
        calendar = term.get("rate_calendar", ())
        need(bool(calendar), "COUPLING_JOINT_EXTERNAL_RATE",
             "every nonexchange flux or source must be prescribed on the full horizon", node)
        bands = {tuple(map(parse_rational, part["value_si"])) for part in calendar}
        need(len(bands) == 1, "COUPLING_JOINT_EXTERNAL_RATE",
             "the autonomous joint IVP needs a constant external rate", node)
        (lower, upper), = bands
        need(lower == upper, "COUPLING_JOINT_EXTERNAL_RATE",
             "the autonomous joint IVP needs an exact external rate", node)
        total += term["coefficient"] * lower
    need(selected, "COUPLING_JOINT_INTERFACE", "the joint inventory must name this exact shared face", node)
    return total


def _target(node, selections, endpoint=False):
    key = "maximum_error" if endpoint else "error_scale"
    spec = fields(node, {"state", key})
    selected = _expression_path(spec["state"])
    need(selected in selections, "COUPLING_JOINT_TARGET", "select one of the two registered inventory states", spec["state"])
    alias, law = selections[selected]
    amount = _coordinate(spec[key], law["storage_unit"]["dimension"])
    need(amount >= 0 if endpoint else amount > 0, "COUPLING_JOINT_TARGET",
         "target tolerance must be nonnegative and error scales must be positive", spec[key])
    return alias, amount


def _state_grids(slabs, member_ids, node):
    knots = [[] for _ in member_ids]
    for slab in slabs:
        left, right = map(parse_rational, slab["time"]["seconds"])
        counts = {step["model"]: step["count"] for step in slab["steps"]}
        for model, grid in zip(member_ids, knots, strict=True):
            count = counts[model]
            need(len(grid) + count <= ode.MAX_MERGED_STEPS, "COUPLING_JOINT_GRID",
                 "substeps exceed the existing multirate enclosure grid budget", node)
            spacing = (right - left) / count
            grid.extend(left + index * spacing for index in range(count))
    return [{"name": alias, "knots": [*map(format_rational, grid), slabs[-1]["time"]["seconds"][1]]}
            for alias, grid in zip(_ALIASES, knots, strict=True)]


def _affine_terms(offset, slopes, amount, rate):
    terms = []
    if offset:
        terms.append({"coefficient": format_rational(offset), "unit": list(rate), "powers": [0, 0]})
    inverse_time = [derivative - inventory for derivative, inventory in zip(rate, amount, strict=True)]
    for index, alias in enumerate(_ALIASES):
        if value := slopes.get(alias):
            powers = [int(axis == index) for axis in range(len(_ALIASES))]
            terms.append({"coefficient": format_rational(value), "unit": inverse_time, "powers": powers})
    return terms


def _qualified_rate(node, declaration, model, law, flux):
    source_port = flux["port_name"]
    output = next(member for member in declaration["members"]
                  if member.kind == "model_variable" and member["name"] == source_port)
    scope = flux.get("validity", {})
    need(scope.get("time_coverage") == "DECLARED_FULL_SUPPORT" and scope.get("inventory_coverage") == "DECLARED_FULL_RANGE"
         and all(premise["coverage"] == "DECLARED_FULL_SUPPORT" for premise in scope["assumptions"]),
         "COUPLING_JOINT_VALIDITY", "the exchange closure needs a declared validity domain covering the joint IVP", node)
    exact = [parameter for parameter in model.get("parameter_contracts", ())
             if parameter["spatial_status"] == "COMMON_MODEL_SUPPORT" and parameter["value_status"] == "SOURCE_LITERAL_IN_RANGE"]
    names = {law["storage_name"]: _ALIASES[0]}
    values, fixed, source_parameters = [], {}, []
    units = {port["name"]: port["unit"]["dimension"] for port in model["ports"] if port["unit"] is not None}
    for index, parameter in enumerate(exact):
        original_name = parameter["port_name"]
        alias = f"source_parameter_{index}"
        names[original_name] = alias
        value = parse_rational(parameter["value_si"][0])
        unit = tuple(units[original_name])
        fixed[alias] = value
        values.append(pm.ParameterField(alias, unit, pm.Quantity(value, unit)))
        source_parameters.append({"name": alias, "port": parameter["port"], "value_si": parameter["value_si"][0], "unit": list(unit)})
    expression = _expression(_relabeled_rate(output["value"], names), set())
    return expression, tuple(values), fixed, source_parameters, export(output["value"].span)


def _physical_residuals(node, clock, bounds, dimension, constants, exchange, parameters, subject, rate_dimension):
    states = tuple(pm.StateField(alias, dimension) for alias in _ALIASES)
    times = tuple(map(parse_rational, clock["seconds"]))
    domain = pm.Domain("joint_clock", "t", pm.TIME, *(pm.Quantity(t, pm.TIME) for t in times))
    rhs = (pm.Subtract(pm.constant(constants[0], rate_dimension), exchange),
           pm.Add(pm.constant(constants[1], rate_dimension), exchange))
    residuals = tuple(pm.ResidualDeclaration(alias + "_balance", "ode", pm.Subtract(pm.derivative(alias), value))
                      for alias, value in zip(_ALIASES, rhs, strict=True))
    initial = tuple(pm.InitialConstraint(
        alias + "_opening", pm.Subtract(pm.ref(alias), pm.constant((start[0] + start[1]) / 2, dimension)),
        {"t": pm.Quantity(times[0], pm.TIME)}, tolerance=pm.Quantity((start[1] - start[0]) / 2, dimension))
        for alias, (start, _) in zip(_ALIASES, bounds, strict=True))
    physical = pm.PhysicalModel("joint_inventory_exchange", canonical(subject), states, parameters, (domain,), residuals,
                                constraints=initial, time_variable="t")
    try:
        pm.validate_model(physical)
    except LanguageError as error:
        raise LanguageError(error.code, error.message, node.span) from error
    return physical


def lower_joint_inventory(node, solve, rows, declarations, exchange_contract):
    """Compile a joint ODE packet and exact IVP request without evaluating either."""
    spec = fields(node, {"kind", "state_scales", "endpoint"})
    need(label(spec["kind"]) == "two_inventory_affine" and len(solve["models"]) == 2 and len(solve["interfaces"]) == 1,
         "COUPLING_JOINT_OPERATOR", "select one affine exchange between two lumped conserved inventories", spec["kind"])
    edge, = solve["interfaces"]
    face, = exchange_contract["interfaces"]
    sides = [tuple(edge[key]) for key in ("out", "into")]
    laws, ports = [], []
    for name, port in sides:
        model = rows[name]["model"]
        values = model.get("conservation", ())
        need(len(values) == 1, "COUPLING_JOINT_INVENTORY", "each participant needs one extensive balance", node)
        law, = values
        need(not model["boundary_contract"]["transitions"]["guarded_segments"]
             and all(cut["status"] == "DECLARED_CARRY" for cut in law["cuts"]),
             "COUPLING_JOINT_TRANSITION", "state guards, unknown dispositions and jumps need a different joint operator", node)
        laws.append(law)
        ports.append(next(value["contract_identity"] for value in model["ports"] if value["name"] == port))
    chosen = {(side[0], law["storage_name"]): (alias, law) for side, law, alias in zip(sides, laws, _ALIASES, strict=True)}
    scales = {}
    for term in elements(spec["state_scales"]):
        alias, value = _target(term, chosen)
        need(alias not in scales, "COUPLING_JOINT_TARGET", "give each inventory scale once", term)
        scales[alias] = value
    need(scales.keys() == set(_ALIASES), "COUPLING_JOINT_TARGET", "give both inventories their exact error scales", spec["state_scales"])
    target, tolerance = _target(spec["endpoint"], chosen, endpoint=True)
    opening_domains = [_storage_bounds(law, node) for law in laws]
    external = [_constant_external(law, port, node) for law, port in zip(laws, ports, strict=True)]
    source_name = sides[0][0]
    source_flux = next(term for term in laws[0]["terms"]
                       if term.get("port") == ports[0] and term.get("flux_kind") == "interface")
    dimension = tuple(laws[0]["storage_unit"]["dimension"])
    rate_dimension = tuple(laws[0]["rate_dimension"])
    rate, parameters, fixed, source_parameters, at = _qualified_rate(
        node, declarations[source_name], rows[source_name]["model"], laws[0], source_flux)
    subject = {"interface": edge["identity"], "outward_operator": source_flux["operator"],
               "inventories": [law["identity"] for law in laws]}
    physical = _physical_residuals(node, exchange_contract["clock"], opening_domains, dimension, external,
                                   rate, parameters, subject, rate_dimension)
    try:
        offset, slopes = linearize(rate, fixed, (_ALIASES[0],), pm.DEFAULT_LIMITS)
    except LanguageError as error:
        raise LanguageError(error.code, error.message, node.span) from error
    slope = slopes.get(_ALIASES[0], Fraction(0))
    opening_rate = sorted(offset + slope * bound for bound in opening_domains[0][0])
    mapped = tuple(map(parse_rational, face["topology"]["opening_outward_from_si"]))
    need(mapped[0] <= opening_rate[0] <= opening_rate[1] <= mapped[1], "COUPLING_JOINT_OPENING",
         "the authored exchange law must fit both mapped outward opening enclosures", node)
    derivatives = [{"derivative_of": alias, "terms": _affine_terms(value + sign * offset,
                    {key: sign * term for key, term in slopes.items()}, dimension, rate_dimension)}
                   for alias, value, sign in zip(_ALIASES, external, (-1, 1), strict=True)]
    model = {"format": ode.MODEL, "spatial_scope": "lumped-no-spatial-discretization", "time_unit": "s",
             "time_datum": clock_datum(exchange_contract["clock"]), "rhs": derivatives,
             "states": [{"name": alias, "unit": list(dimension), "domain": wire_bounds(domain),
                         "error_scale": format_rational(scales[alias])}
                        for alias, (_, domain) in zip(_ALIASES, opening_domains, strict=True)]}
    request = {"format": ode.REQUEST, "model_digest": raw_digest(canonical(model)),
               "horizon": exchange_contract["clock"]["seconds"],
               "initial_intervals": {alias: wire_bounds(opening) for alias, (opening, _) in zip(_ALIASES, opening_domains, strict=True)},
               "component_grids": _state_grids(exchange_contract["slabs"], [rows[name]["identity"] for name, _ in sides], node),
               "endpoint": {"name": target, "maximum_absolute_error": format_rational(tolerance)}}
    try:
        ode._model(model)
        ode._grids(request["component_grids"], _ALIASES, ode._bounds(request["horizon"]))
        for band in request["initial_intervals"].values():
            ode._bounds(band)
        ode._q(request["endpoint"]["maximum_absolute_error"])
    except VerificationError as error:
        raise LanguageError("SCI_RSI_COUPLING_JOINT_PACKET", error.code, node.span) from error
    value = {"kind": "two_inventory_affine", "status": "LOWERED_JOINT_IVP", "subject": subject,
             "state_ports": dict(zip(_ALIASES, (law["storage"] for law in laws), strict=True)),
             "parameter_operands": source_parameters, "outward_source_at": at,
             "physical_residuals": [{"name": row.name, "family": row.family, "expression": pm._export_expression(row.expression)}
                                   for row in physical.residuals],
             "continuity": {"source_port": ports[0], "receiving_port": ports[1], "outward_si_coefficients": [1, -1],
                            "opening_source_rate_si": wire_bounds(opening_rate),
                            "opening_receiving_rate_si": wire_bounds(tuple(-value for value in reversed(opening_rate)))},
             "total_external_rate_si": format_rational(sum(external)), "native_model": model, "native_request": request,
             "native_request_sha256": raw_digest(canonical(request)), "physical_reduction": "OPEN_LUMPED_APPLICABILITY",
             "independent_interface_residual": "OPEN_INDEPENDENT_INTERFACE_RESIDUAL",
             "solver_replay": "OPEN_JOINT_TRAJECTORY", "execution_authorized": False, "at": export(node.span)}
    return {**value, "identity": digest(value)}
