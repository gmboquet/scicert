"""Source-bound exchange groups with explicit scheduling and stopping contracts."""

from graphlib import CycleError

from .ast import export
from .compiler import _typed_tree, digest
from .dependency_order import dependency_waves
from .modules import _expression_path
from .scientific_boundary_interface import boundary_interface_map
from .scientific_support import budget, elements, fields, label, need, transform, uncertainty
from .types import NUMERIC, compatible


def _port(node, models, ports, role):
    path = _expression_path(node)
    need(path and len(path) == 2 and path[0] in models, "REFERENCE",
         "select a port on a model in this solve group", node)
    port = ports[path[0]].get(path[1])
    need(port is not None and port["role"] == role, "REFERENCE", f"select a model {role} port", node)
    return path, port


def _iteration(node, checker):
    spec = fields(node, {"method", "limit", "residual", "tolerance", "error"})
    residual = checker.expr(spec["residual"], {})
    need(residual.name == "Function", "TYPE", "a residual must be a typed two-iterate function", spec["residual"])
    parameters, result, effects, _ = residual.args
    need(len(parameters) == 2 and parameters[0] == parameters[1]
         and result.name in NUMERIC | {"Quantity"} and effects == ("pure",), "TYPE",
         "a residual needs equal iterate types, a scalar result, and a pure effect", spec["residual"])
    tolerance = checker.expr(spec["tolerance"], {}, expected=result)
    need(compatible(tolerance, result), "UNIT" if result.name == "Quantity" else "TYPE",
         "the residual tolerance has incompatible dimensions", spec["tolerance"])
    return {"method": label(spec["method"]), "limit": budget(spec["limit"], positive=True),
            "residual": _typed_tree(spec["residual"], checker.expression_types),
            "tolerance": _typed_tree(spec["tolerance"], checker.expression_types),
            "error": uncertainty(spec["error"]),
            "convergence_gate": "nonnegative_residual_at_or_below_nonnegative_tolerance",
            "limit_disposition": "OPEN", "applicability": "OPEN_ADOPTION"}


def lower_group(block_fields, ports, checker):
    members = [_expression_path(part)[0] for part in elements(block_fields["models"])]
    models = frozenset(members)
    selections = elements(block_fields["interfaces"])
    need(len(models) >= 2 and bool(selections), "REFERENCE",
         "a solve group needs distinct connected models and at least one interface", block_fields["models"])
    dependencies = {model: set() for model in members}
    driven_inputs, used_names, exports = set(), set(), []
    bound_boundary_ports, open_boundary_interfaces = set(), []
    for selection in selections:
        channel = fields(selection, {"id", "from", "to", "orientation"}, {"transform"})
        name = label(channel["id"])
        producer, left = _port(channel["from"], models, ports, "output")
        consumer, right = _port(channel["to"], models, ports, "input")
        need(right.get("producer") != "boundary_schedule", "BOUNDARY_PORT",
             "a source-declared boundary schedule already supplies this input", channel["to"])
        need(name not in used_names and consumer not in driven_inputs and producer[0] != consumer[0], "FLUX",
             "an exchange needs a distinct name, distinct models and a single producer per input", selection)
        need(label(channel["orientation"]) == "opposed", "FLUX",
             "a conservative exchange uses opposite signs across the interface", channel["orientation"])
        need(left["type"] == right["type"] and left["unit"] is not None and right["unit"] is not None, "UNIT",
             "an exchanged flux needs the same explicit quantity type at both ports", channel["to"])
        mapping = channel.get("transform")
        typed_interface = "boundary_interface" in left or "boundary_interface" in right
        if typed_interface:
            need("boundary_interface" in left and "boundary_interface" in right and mapping is None,
                 "BOUNDARY_INTERFACE_PORT", "route two declared faces using the exact Cartesian interface map", channel["to"])
            need(producer not in bound_boundary_ports and consumer not in bound_boundary_ports, "BOUNDARY_INTERFACE_PORT",
                 "an interface face port belongs to one coupling edge", selection)
            mapping = boundary_interface_map(left, right, channel["to"])
            bound_boundary_ports.update((producer, consumer))
        elif mapping is None:
            need(right["unit"]["scale"] == left["unit"]["scale"], "UNIT",
                 "exchange unit conversions must be explicit", channel["to"])
            need(left["support"] == right["support"], "SUPPORT",
                 "exchange support changes must be explicit", channel["to"])
        else:
            mapping = transform(mapping, ".".join(producer), ".".join(consumer), left["support"], right["support"],
                                left["unit"], right["unit"])
        dependencies[consumer[0]].add(producer[0])
        used_names.add(name)
        driven_inputs.add(consumer)
        ledger = {"name": name, "out": list(producer), "into": list(consumer),
                  "orientation": [-1, 1], "source_contract": left["contract_identity"],
                  "target_contract": right["contract_identity"], "map": mapping}
        entry = {**ledger, "identity": digest(ledger), "at": export(selection.span)}
        if typed_interface and (mapping["geometry"] != "EXACT" or mapping["opening_status"] != "MATCHED_EXACT"):
            open_boundary_interfaces.append({"edge": entry["identity"], "status": "OPEN_INTERFACE_APPLICABILITY",
                                             "geometry": mapping["geometry"], "opening": mapping["opening_status"]})
        exports.append(entry)

    connected = {port[0] for edge in exports for port in (edge["out"], edge["into"])}
    need(connected == models, "REFERENCE", "every group member must meet an interface", block_fields["interfaces"])
    ordering = block_fields["order"]
    iteration_term = block_fields.get("iteration")
    iteration = None if iteration_term is None else _iteration(iteration_term, checker)
    if ordering.kind == "string":
        need(label(ordering) == "simultaneous", "FIELD", "use simultaneous or list the model order", ordering)
        try:
            dependency_waves(dependencies)
        except CycleError:
            need(iteration is not None, "CYCLE", "simultaneous feedback needs a bounded iteration", ordering)
        output_order, feedback = "simultaneous", None
    else:
        declared = [_expression_path(entry) for entry in elements(ordering)]
        need(all(path is not None and len(path) == 1 and path[0] in models for path in declared),
             "REFERENCE", "the order must list group models", ordering)
        output_order = [path[0] for path in declared]
        need(len(output_order) == len(models) and set(output_order) == models, "REFERENCE",
             "the order must list each group model once", ordering)
        positions = {name: index for index, name in enumerate(output_order)}
        feedback = [edge["identity"] for edge in exports if positions[edge["out"][0]] >= positions[edge["into"][0]]]
        need(not feedback or iteration is not None, "CYCLE",
             "a backward exchange needs an explicit bounded iteration", ordering)
    result = {"kind": "coupled_solve", "order": output_order, "models": members, "interfaces": exports,
              "feedback": feedback, "iteration": iteration, "execution": "OPEN_METHOD"}
    open_boundary_interfaces.extend(
        {"model": model, "port": name, "contract": port["contract_identity"], "status": "OPEN_INTERFACE_BINDING"}
        for model in members for name, port in ports[model].items()
        if "boundary_interface" in port and (model, name) not in bound_boundary_ports
    )
    if open_boundary_interfaces:
        result["open_boundary_interfaces"] = open_boundary_interfaces
    return result
