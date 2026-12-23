"""Lower scalar equations on time intervals and rectangular space/time domains."""
from fractions import Fraction

from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError
from scicert.numerics.rational import rational

from . import physical_models as pm
from .ast import LanguageError
from .runtime import Quantity
from .types import unit_info


PROFILE = "supplied-physical-equations/v1"
REQUEST_FORMAT = "scicert-physical-points-request/1"
SAMPLES_FORMAT = "scicert-physical-samples/1"
STOCHASTIC_REQUEST_FORMAT = "scicert-physical-stochastic-storage-request/1"
_STOCHASTIC_ORIGINALS = ("solver_request_sha256", "solver_packet_sha256", "solver_model_sha256")
_LIMITS = Limits(bytes=pm.DEFAULT_LIMITS.max_source_bytes, depth=12, nodes=16384, string_chars=1024)
_OPERATORS = {"+": pm.Add, "-": pm.Subtract, "*": pm.Multiply, "/": pm.Divide}


def _need(condition, code, message, node=None):
    if not condition:
        raise LanguageError(code, message, node.span) if node is not None else LanguageError(code, message)


def _record(node):
    _need(node.kind == "record_value", "PHYSICAL_SOURCE_RECORD", "Expected named fields", node)
    fields = {member["name"]: member["value"] for member in node["members"]}
    _need(len(fields) == len(node["members"]), "PHYSICAL_SOURCE_RECORD", "Duplicate field in record", node)
    return fields


def _literal(node):
    if node.kind == "unary" and node["op"] in {"+", "-"}:
        value = _literal(node["operand"])
        return Quantity(-value.value if node["op"] == "-" else value.value, value.dimension)
    _need(node.kind in {"number", "quantity"}, "PHYSICAL_SOURCE_CONSTANT", "Expected a literal quantity", node)
    dimension, scale = unit_info(node["unit"]) if node.kind == "quantity" else (pm.DIMENSIONLESS, 1)
    value = Fraction(node["text"]) * scale
    _need(max(value.numerator.bit_length(), value.denominator.bit_length()) <= pm.DEFAULT_LIMITS.max_rational_bits,
          "PHYSICAL_RESOURCE_LIMIT", "Physical constant exceeds the exact arithmetic budget", node)
    return Quantity(value, dimension)


def _text(node):
    _need(node.kind == "string", "PHYSICAL_SOURCE_LITERAL", "Expected literal text", node)
    return node["value"]


def _expression(node, derivatives):
    if node.kind in {"number", "quantity"}:
        return pm.Constant(_literal(node))
    if node.kind == "name":
        return pm.ref(node["name"])
    if node.kind == "unary" and node["op"] in {"+", "-"}:
        inner = _expression(node["operand"], derivatives)
        return pm.Negate(inner) if node["op"] == "-" else inner
    if node.kind == "binary" and node["op"] in _OPERATORS:
        return _OPERATORS[node["op"]](_expression(node["left"], derivatives), _expression(node["right"], derivatives))
    if node.kind == "binary" and node["op"] == "^":
        exponent = _literal(node["right"])
        _need(exponent.dimension == pm.DIMENSIONLESS and exponent.value.denominator == 1,
              "PHYSICAL_UNSUPPORTED_EQUATION", "Powers require a literal integer exponent", node)
        return pm.Power(_expression(node["left"], derivatives), int(exponent.value))
    if node.kind == "call" and node["callee"].kind == "name" and node["callee"]["name"] == "dt":
        args = node["arguments"]
        _need(len(args) == 1 and args[0]["name"] is None and args[0]["value"].kind == "name",
              "PHYSICAL_UNSUPPORTED_DERIVATIVE", "dt requires one named state", node)
        name = args[0]["value"]["name"]
        derivatives.add("t")
        return pm.derivative(name)
    if node.kind == "call" and node["callee"].kind == "name" and node["callee"]["name"] == "partial":
        args = node["arguments"]
        _need(len(args) in (2, 3) and all(a["name"] is None for a in args)
              and all(a["value"].kind == "name" for a in args[:2]), "PHYSICAL_UNSUPPORTED_DERIVATIVE",
              "Use partial(state, spatial_axis) or partial(state, spatial_axis, 2)", node)
        state, axis = (a["value"]["name"] for a in args[:2])
        _need(axis in ("x", "y", "z"), "PHYSICAL_UNSUPPORTED_DERIVATIVE", "Use a Cartesian spatial axis", node)
        order = _literal(args[2]["value"]) if len(args) == 3 else pm.scalar(1)
        _need(order.dimension == pm.DIMENSIONLESS and order.value in (1, 2),
              "PHYSICAL_UNSUPPORTED_DERIVATIVE", "Spatial derivative order must be 1 or 2", node)
        derivatives.add(axis)
        return pm.derivative(state, axis, int(order.value))
    raise LanguageError("PHYSICAL_UNSUPPORTED_EXPRESSION", "Unsupported physical equation expression", node.span)


def lower_model(source, declaration):
    """Consume every model member and return a validated PhysicalModel."""
    properties, fields = {}, {}
    equations = []
    predicates = []
    for member in declaration["members"]:
        name = member["name"]
        if member.kind == "property":
            _need(name in {"domain", "initial", "boundaries", "events", "couplings", "constitutive_laws",
                           "stochastic_rate", "upwind", "shallow_water"}
                  and name not in properties,
                  "PHYSICAL_SOURCE_PROPERTY", "Expected a domain or a supported physical declaration", member)
            properties[name] = _record(member["value"])
        elif member.kind == "model_variable":
            _need(member["role"] in {"state", "parameter", "input"}, "PHYSICAL_SOURCE_ROLE",
                  "Use scalar states, initialized parameters, or the selected stochastic input", member)
            _need(name not in fields and name not in {"dt", "partial"}, "PHYSICAL_DUPLICATE_FIELD", "Duplicate or reserved field", member)
            fields[name] = member
        elif member.kind == "equation":
            derivatives = set()
            residual = pm.Subtract(_expression(member["left"], derivatives), _expression(member["right"], derivatives))
            family = "pde" if derivatives - {"t"} else "ode" if derivatives else "algebraic"
            equations.append(pm.ResidualDeclaration(name, family, residual))
        elif member.kind == "constraint":
            condition = member["value"]
            _need(condition.kind == "binary" and condition["op"] in pm.PREDICATE_RELATIONS,
                  "SCIENTIFIC_UNSUPPORTED_MEMBER", "Use an explicit scalar affine comparison", member)
            derivatives = set()
            difference = pm.Subtract(_expression(condition["left"], derivatives),
                                     _expression(condition["right"], derivatives))
            predicates.append(pm.DomainPredicate(name, condition["op"], difference))
        else:
            raise LanguageError("SCIENTIFIC_UNSUPPORTED_MEMBER", "Unsupported member of the physical equation profile",
                                member.span)
    domain = properties.get("domain")
    _need(domain is not None, "SCIENTIFIC_UNSUPPORTED_MEMBER",
          "Declare a time interval, a space/time box, or an explicit empty domain for a clockless model", declaration)
    if not domain:
        domains = []
    elif set(domain) == {"start", "end"}:
        domains = [pm.Domain("time", "t", pm.TIME, _literal(domain["start"]), _literal(domain["end"]))]
    else:
        _need(set(domain) <= {"x","y","z","t"} and bool(set(domain) - {"t"}), "PHYSICAL_SOURCE_DOMAIN",
              "A box requires one to three Cartesian spatial axes and optional time", declaration)
        domains = []
        for axis in ("x","y","z","t"):
            if axis in domain:
                ends = _record(domain[axis])
                _need(set(ends) == {"start","end"}, "PHYSICAL_SOURCE_DOMAIN", "Each axis requires both endpoints", domain[axis])
                domains.append(pm.Domain("time" if axis == "t" else axis, axis, pm.TIME if axis == "t" else pm.LENGTH,
                                         _literal(ends["start"]), _literal(ends["end"])))
    by_axis = {d.variable: d for d in domains}
    upwind = properties.get("upwind")
    mesh = None
    if upwind is not None:
        _need(upwind.keys() == {"mesh_sha256"}, "PHYSICAL_FINITE_VOLUME_MESH",
              "Declare an upwind mesh by its exact original digest", declaration)
        mesh = _text(upwind["mesh_sha256"])
    shallow_water = properties.get("shallow_water")
    shallow_grid = None
    if shallow_water is not None:
        _need(shallow_water.keys() == {"mesh_sha256", "signal_speed"}, "PHYSICAL_SHALLOW_WATER_GRID",
              "Pin the flat-bed grid and declare its fixed signal-speed upper bound", declaration)
        shallow_grid = pm.ShallowWaterGrid(_text(shallow_water["mesh_sha256"]), _literal(shallow_water["signal_speed"]))
    stochastic = properties.get("stochastic_rate")
    rate_name = stochastic_rate = None
    if stochastic is not None:
        _need(stochastic.keys() == {"field", "law_sha256"}, "PHYSICAL_STOCHASTIC_RATE",
              "Name one uninitialized volume-rate input and the exact finite-law digest", declaration)
        rate_name = _text(stochastic["field"])
        _need(rate_name in fields and fields[rate_name]["role"] == "input",
              "PHYSICAL_STOCHASTIC_RATE", "The selected rate must be declared as an input", stochastic["field"])
    states, parameters = [], []
    for name, member in fields.items():
        t = member["type"]
        _need(t.kind == "type" and t["name"] == "Quantity" and len(t["args"]) == 1 and type(t["args"][0]) is str,
              "PHYSICAL_SOURCE_TYPE", "Use Quantity with an explicit unit, including 1 for dimensionless values", member)
        dim = unit_info(t["args"][0])[0]
        if member["role"] == "state":
            states.append(pm.StateField(name, dim))
        elif member["role"] == "input":
            _need(name == rate_name and member["value"] is None, "PHYSICAL_SOURCE_ROLE",
                  "An input must be the selected uninitialized stochastic rate", member)
            stochastic_rate = pm.StochasticRate(name, dim, _text(stochastic["law_sha256"]))
        else:
            _need(member["value"] is not None, "PHYSICAL_SOURCE_CONSTANT", "Parameters require a fixed value", member)
            parameters.append(pm.ParameterField(name, dim, _literal(member["value"])))
    state_names = {s.name for s in states}
    for name, entry in properties.get("constitutive_laws", {}).items():
        law = _record(entry)
        _need(law.keys() == {"field", "value"}, "PHYSICAL_SOURCE_CONSTITUTIVE",
              "Declare a constitutive law with a produced field and a value expression", entry)
        field = _text(law["field"])
        _need(field in state_names, "PHYSICAL_SOURCE_CONSTITUTIVE",
              "A constitutive law must name a declared state field", law["field"])
        equations.append(pm.ResidualDeclaration(
            name, "constitutive", pm.Subtract(pm.ref(field), _expression(law["value"], set())),
        ))
    constraints = []
    for name, expression in properties.get("initial", {}).items():
        _need(name in state_names, "PHYSICAL_UNKNOWN_REFERENCE", "Initial values must name a declared state", expression)
        _need("t" in by_axis, "PHYSICAL_INITIAL_CONSTRAINT", "An initial condition needs a time axis", expression)
        constraints.append(pm.InitialConstraint("initial_" + name, pm.Subtract(pm.ref(name), _expression(expression, set())),
                                                {"t": by_axis["t"].lower}))
    for name, entry in properties.get("boundaries", {}).items():
        boundary = _record(entry)
        _need(set(boundary) == {"at", "residual"}, "PHYSICAL_SOURCE_BOUNDARY",
              "Declare a boundary as {at: {axis: endpoint}, residual: expression}", entry)
        coordinates = {k: _literal(v) for k, v in _record(boundary["at"]).items()}
        _need(len(coordinates) == 1 and all(k != "t" and k in by_axis for k in coordinates),
              "PHYSICAL_SOURCE_BOUNDARY", "Select exactly one declared spatial face", entry)
        constraints.append(pm.BoundaryConstraint(name, _expression(boundary["residual"], set()), coordinates))
    for name, entry in properties.get("events", {}).items():
        event = _record(entry)
        required = {"time", "residual"}
        _need("t" in by_axis and required <= event.keys() <= required | {"tolerance"},
              "PHYSICAL_SOURCE_EVENT", "Declare a timed event with a residual and optional tolerance", entry)
        constraints.append(pm.EventConstraint(name, _expression(event["residual"], set()),
                                              {"t": _literal(event["time"])},
                                              _literal(event["tolerance"]) if "tolerance" in event else None))
    couplings = []
    for name, entry in properties.get("couplings", {}).items():
        port = _record(entry)
        required = {"source_model", "target_model", "unit", "source_flux", "target_flux"}
        clocks = {"exchange_time", "exchange_schedule"}
        _need(required <= port.keys() <= required | clocks | {"tolerance"} and len(port.keys() & clocks) == 1,
              "PHYSICAL_SOURCE_COUPLING",
              "A directed exchange requires both model and flux field names, a flux unit and one time or schedule", entry)
        schedule = port.get("exchange_schedule")
        if schedule is not None:
            _need(schedule.kind == "array" and 0 < len(schedule["items"]) <= pm.DEFAULT_LIMITS.max_samples,
                  "PHYSICAL_COUPLING_TIME", "Declare a bounded nonempty sequence of exchange times", schedule)
        dimension, _ = unit_info(_text(port["unit"]))
        couplings.append(pm.CouplingInterface(name, _text(port["source_model"]), _text(port["target_model"]),
                                              dimension, _literal(port["tolerance"]) if "tolerance" in port else None,
                                              exchange_time=_literal(port["exchange_time"]) if schedule is None else None,
                                              source_flux=_text(port["source_flux"]), target_flux=_text(port["target_flux"]),
                                              exchange_schedule=tuple(map(_literal, schedule["items"]))
                                              if schedule is not None else ()))
    model = pm.PhysicalModel(declaration["name"], source, tuple(states), tuple(parameters), tuple(domains),
                             tuple(equations), constraints=tuple(constraints), couplings=tuple(couplings),
                             time_variable="t" if "t" in by_axis else None, predicates=tuple(predicates),
                             stochastic_rate=stochastic_rate, upwind_mesh_sha256=mesh, shallow_water_grid=shallow_grid)
    pm.validate_model(model)
    return model


def validate_coupled_interfaces(models):
    """Require both endpoint models to declare the same directed interface."""
    ports = {name: {port.name: port for port in model.couplings} for name, model in models.items()}
    for name, declarations in ports.items():
        for port in declarations.values():
            peer = port.target_model if name == port.source_model else port.source_model
            _need(ports.get(peer, {}).get(port.name) == port, "PHYSICAL_SOURCE_COUPLING_PEER",
                  f"Both endpoint models must declare the same coupling {port.name}")


def _quantity(entry):
    _need(type(entry) is dict and set(entry) == {"value", "unit"} and type(entry["unit"]) is str,
          "PHYSICAL_SAMPLE_QUANTITY", "Each candidate value requires a canonical rational and unit")
    dimension, scale = unit_info(entry["unit"])
    return Quantity(rational(entry["value"], max_bits=pm.DEFAULT_LIMITS.max_rational_bits) * scale, dimension)


def _candidate_attachment(attachments, model_id, packet_format):
    # Other scientific blocks can use unrelated evidence. A second candidate
    # envelope for this model and verification profile is ambiguous.
    candidates = []
    for raw in (attachments or {}).values():
        if len(raw) > _LIMITS.bytes:
            continue
        try:
            document = decode(raw, _LIMITS)
        except VerificationError:
            continue
        if type(document) is dict and document.get("format") == packet_format and document.get("model") == model_id:
            candidates.append((raw, document))
    _need(len(candidates) == 1, "PHYSICAL_SOURCE_CANDIDATE", "Supply exactly one candidate for this model and profile")
    return candidates[0]


def _verify_stochastic_storage(model, attachments, request, target):
    from scicert.numerics.stochastic_storage import verify_stochastic_storage

    _need(model.stochastic_rate is not None and type(target) is dict
          and target.keys() == {"format", "model", "model_source_sha256", *_STOCHASTIC_ORIGINALS}
          and target["format"] == STOCHASTIC_REQUEST_FORMAT and target["model"] == model.model_id
          and target["model_source_sha256"] == model.source_sha256,
          "PHYSICAL_STOCHASTIC_REQUEST", "Select the exact stochastic model, source and solver originals")
    pins = [target[role] for role in _STOCHASTIC_ORIGINALS]
    _need(all(type(pin) is str for pin in pins) and len(set(pins)) == len(pins),
          "PHYSICAL_STOCHASTIC_ORIGINALS", "The request must pin three distinct originals")
    originals = []
    for pin in pins:
        raw = (attachments or {}).get(pin)
        _need(type(raw) is bytes and raw_digest(raw) == pin and len(raw) <= _LIMITS.bytes,
              "PHYSICAL_STOCHASTIC_ORIGINALS", "The selected stochastic original is missing or mismatched")
        originals.append(raw)
    solver_request, solver_packet, solver_model = originals
    admitted = pm._stochastic_storage_inputs(model)
    supplied = decode(solver_model, _LIMITS)
    _need(type(supplied) is dict and all(supplied.get(role) == value for role, value in admitted.items())
          and raw_digest(canonical(supplied.get("rate_law"), _LIMITS)) == model.stochastic_rate.law_sha256,
          "PHYSICAL_STOCHASTIC_SOURCE_BINDING", "The solver model must use the original source's clock, opening volumes and finite law")
    result = verify_stochastic_storage(solver_request, solver_packet, solver_model, adopted_digest=pins[0])
    return {"status": "OPEN", "verification_scope": "declared-finite-rate-law-on-one-closed-interval",
            "request_sha256": raw_digest(request), "physical_model_digest": model.digest,
            "rate_law_sha256": model.stochastic_rate.law_sha256, "stochastic_storage": result}


def _decode_coupling_samples(ports, exchanges):
    _need(type(exchanges) is dict and exchanges.keys() == ports.keys(), "PHYSICAL_SOURCE_COUPLING_VALUES",
          "Supply the original signed-flux pairs for every declared interface")
    couplings = []
    supplied_couplings = {}
    for name, row in exchanges.items():
        schedule = ports[name].exchange_schedule
        if schedule:
            _need(type(row) is dict and row.keys() == {"samples"} and type(row["samples"]) is list
                  and len(row["samples"]) == len(schedule), "PHYSICAL_SOURCE_COUPLING_VALUES",
                  "Supply one signed pair at every scheduled exchange time")
            rows, expected_times = row["samples"], schedule
        else:
            rows, expected_times = (row,), (None,)
        samples = []
        for sample, expected in zip(rows, expected_times, strict=True):
            fields = {"forward", "reverse"} if expected is None else {"forward", "reverse", "time"}
            _need(type(sample) is dict and sample.keys() == fields, "PHYSICAL_SOURCE_COUPLING_VALUES",
                  "Expected forward and reverse values and the scheduled time when declared")
            time = _quantity(sample["time"]) if expected is not None else None
            _need(time == expected, "PHYSICAL_COUPLING_TIME", "Candidate exchange time differs from the source schedule")
            forward, reverse = _quantity(sample["forward"]), _quantity(sample["reverse"])
            couplings.append(pm.CouplingValue(name, forward, reverse, time))
            samples.append({"forward": pm._q(forward), "reverse": pm._q(reverse),
                            **({"time": pm._q(time)} if time is not None else {})})
        supplied_couplings[name] = {"samples": samples} if schedule else samples[0]
    return tuple(couplings), supplied_couplings


def verify_source_points(model, attachments, request):
    """Dispatch an original request against the admitted model."""
    from . import physical_affine, physical_finite_volume, physical_polynomial, physical_shallow_water
    _need(type(request) is bytes, "SCIENTIFIC_VERIFICATION_REQUEST", "Physical equations require a separate request")
    target = decode(request, _LIMITS)
    if (model.shallow_water_grid is not None
            or (type(target) is dict and target.get("format") == physical_shallow_water.REQUEST_FORMAT)):
        return physical_shallow_water.verify(model, attachments, request, target)
    if model.upwind_mesh_sha256 is not None or (type(target) is dict and target.get("format") == physical_finite_volume.REQUEST_FORMAT):
        return physical_finite_volume.verify(model, attachments, request, target)
    if model.stochastic_rate is not None or (type(target) is dict and target.get("format") == STOCHASTIC_REQUEST_FORMAT):
        return _verify_stochastic_storage(model, attachments, request, target)
    if type(target) is dict and target.get("format") == physical_affine.REQUEST_FORMAT:
        return physical_affine.verify_slice(model, request, target)
    if type(target) is dict and target.get("format") == physical_affine.STATIC_REQUEST_FORMAT:
        return physical_affine.verify_static(model, request, target)
    if type(target) is dict and target.get("format") == physical_polynomial.REQUEST_FORMAT:
        return physical_polynomial.verify(model, attachments, request, target)
    if type(target) is dict and target.get("format") == physical_polynomial.FIELD_REQUEST_FORMAT:
        return physical_polynomial.verify_field(model, attachments, request, target)
    _need(len(model.domains) == 1 and model.time_variable == "t", "PHYSICAL_UNSUPPORTED_POINT_MODEL",
          "Spatial domains require a full polynomial field request")
    _need(type(target) is dict and set(target) == {"format", "model", "model_source_sha256", "target_times_s"}
          and target["format"] == REQUEST_FORMAT and target["model"] == model.model_id
          and target["model_source_sha256"] == model.source_sha256,
          "PHYSICAL_SOURCE_REQUEST", "Request must identify the exact model declaration and source")
    times = target["target_times_s"]
    _need(type(times) is list and 0 < len(times) <= pm.DEFAULT_LIMITS.max_samples,
          "PHYSICAL_SOURCE_TIMES", "Expected a bounded set of target times in seconds")
    times = tuple(rational(t, max_bits=pm.DEFAULT_LIMITS.max_rational_bits) for t in times)
    _need(times == tuple(sorted(set(times))), "PHYSICAL_SOURCE_TIMES", "Use unique increasing target times")
    if any(type(constraint) is pm.InitialConstraint for constraint in model.constraints):
        _need(model.domains[0].lower.value in times, "PHYSICAL_SOURCE_TIMES",
              "Target times must include the initial conditions' time")
    ports = {item.name: item for item in model.couplings}
    scheduled_times = {time.reference_value for port in ports.values() for time in port.exchange_schedule}
    _need(scheduled_times <= set(times), "PHYSICAL_SOURCE_TIMES",
          "The independent point request must include every scheduled exchange time")
    raw, packet = _candidate_attachment(attachments, model.model_id, SAMPLES_FORMAT)
    fields = {"format", "model", "model_source_sha256", "candidate_id", "points"}
    if model.couplings:
        fields.add("couplings")
    _need(set(packet) == fields
          and packet["model_source_sha256"] == model.source_sha256,
          "PHYSICAL_MODEL_BINDING", "Candidate must refer to the exact model source")
    rows = packet["points"]
    _need(type(rows) is list and len(rows) == len(times), "PHYSICAL_SOURCE_TIMES", "Check every requested time")
    points = []
    for time, row in zip(times, rows, strict=True):
        _need(type(row) is dict and set(row) == {"time", "states", "derivatives"}
              and type(row["states"]) is dict and type(row["derivatives"]) is dict,
              "PHYSICAL_CANDIDATE_FIELDS", "Expected time, states and derivatives at each point")
        t = _quantity(row["time"])
        _need(t.dimension == pm.TIME and t.value == time, "PHYSICAL_SOURCE_TIMES",
              "Candidate time differs from the independently requested time")
        points.append(pm.CandidatePoint({"t": t}, {k: _quantity(v) for k, v in row["states"].items()},
                                        {k: _quantity(v) for k, v in row["derivatives"].items()}))
    couplings, supplied_couplings = _decode_coupling_samples(ports, packet.get("couplings", {}))
    candidate = pm.bind_candidate(model, candidate_id=packet["candidate_id"], source=raw,
                                  points=tuple(points), couplings=couplings)
    evidence = pm.verify_candidate(model, candidate)
    return {"status": "LOCAL_DECISION_VERIFIED" if evidence["candidate_verified"] else "REJECTED",
            "verification_scope": pm.AUTHORITY["scope"], "request_sha256": raw_digest(request),
            **({"supplied_couplings": supplied_couplings} if supplied_couplings else {}),
            "physical_verification": evidence}
