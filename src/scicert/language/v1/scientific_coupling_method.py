"""Source-bound common slabs and independent residuals for conserved exchange."""

from dataclasses import dataclass

from .ast import Node, export
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_schedule import ExactInterval, require_partition, segment_interval
from .scientific_support import _coordinate, budget, elements, fields, label, need


@dataclass(frozen=True)
class _Slab:
    span: ExactInterval
    source: Node
    clock: dict
    steps: tuple[dict, ...]


def _slabs(node, members, rows, clock):
    span = ExactInterval.read(clock)
    result = []
    covered_models = set(members)
    for term in elements(node):
        spec = fields(term, {"interval", "steps"})
        timing, support = segment_interval(spec["interval"], clock, span, "COUPLING_METHOD_TIME")
        steps = {}
        for item in elements(spec["steps"]):
            count = fields(item, {"model", "count"})
            selected = _expression_path(count["model"])
            need(selected and len(selected) == 1 and selected[0] in members and selected[0] not in steps,
                 "COUPLING_METHOD_SUBCYCLE", "give each participant one substep count per slab", count["model"])
            member = selected[0]
            size = budget(count["count"], positive=True, maximum=100000)
            steps[member] = {"model": rows[member]["identity"], "count": size,
                             "duration_s": format_rational((timing.end - timing.start) / size), "at": export(item.span)}
        need(steps.keys() == covered_models, "COUPLING_METHOD_SUBCYCLE", "substep counts must cover every participant", spec["steps"])
        result.append(_Slab(timing, spec["interval"], support, tuple(steps[name] for name in members)))
    require_partition(result, span, "coupled exchange", node, "COUPLING_METHOD")
    return result


def _topology(rows, members, slabs):
    boundaries = {slab.span.end for slab in slabs[:-1]}
    topology = []
    for name in members:
        row = rows[name]
        boundary = row["model"]["boundary_contract"]
        transitions = boundary["transitions"]
        for cut in transitions["calendar"]:
            need(parse_rational(cut["instant_s"]) in boundaries, "COUPLING_METHOD_CUT",
                 f"the shared calendar must cut at {name}'s scheduled transition at {cut['instant_s']} seconds",
                 slabs[0].source)
        topology.append({"model": row["identity"], "coverage": boundary["coverage"], "corners": boundary["corners"],
                         "faces": [{"face": face["face"], "outward_axis": face["outward_cartesian_axis"],
                                    "outward_sign": face["outward_cartesian_sign"], "at": face["at"],
                                    "treatment": face.get("treatment"),
                                    "conditions": [{"port": condition["port"], "kind": condition["kind"],
                                                    "calendar": [{"time": segment["time"], "at": segment["at"],
                                                                  "activation": segment.get("activation", "active"),
                                                                  "guarded": "event" in segment}
                                                                 for segment in condition["segments"]]}
                                                   for condition in face["conditions"]]}
                                   for face in boundary["faces"]],
                         "scheduled_cuts": transitions["calendar"], "guarded_segments": transitions["guarded_segments"],
                         "trace_applicability": "OPEN_PARTICIPANT_TRACE_APPLICABILITY"})
    return topology


def _port(ports, path):
    return ports[path[0]][path[1]]


def _interfaces(node, solve, ports, laws, slabs):
    edges = {edge["name"]: edge for edge in solve["interfaces"]}
    ledger = {row.get("edge"): row for row in solve.get("conservation", {}).get("interfaces", ())}
    selected = set()
    result = []
    for term in elements(node):
        spec = fields(term, {"interface", "maximum_residual"})
        name = label(spec["interface"])
        need(name in edges and name not in selected, "COUPLING_METHOD_INTERFACE",
             "select each registered interface exactly once", spec["interface"])
        selected.add(name)
        edge = edges[name]
        shared = ledger.get(edge["identity"], {})
        mapping = edge.get("map") or {}
        need(shared.get("status") == "CANCELS_GIVEN_ONE_SHARED_FLUX"
             and mapping.get("method") == "opposed_cartesian_face" and mapping.get("geometry") == "EXACT",
             "COUPLING_METHOD_SHARED_FLUX", "this method needs an exact opposed face and two matching conserved inventories",
             spec["interface"])
        first_law, second_law = (laws[key] for key in shared["laws"])
        amount_unit = first_law["storage_unit"]
        dimension = amount_unit["dimension"]
        need(dimension == second_law["storage_unit"]["dimension"], "COUPLING_METHOD_UNIT",
             "exchange accumulation needs the same extensive dimension on both sides", spec["interface"])
        tolerance = _coordinate(spec["maximum_residual"], dimension)
        need(tolerance >= 0, "COUPLING_METHOD_RESIDUAL", "set a nonnegative integrated interface tolerance", spec["maximum_residual"])
        operands = []
        for endpoint, field in (("source_face", edge["out"]), ("target_face", edge["into"])):
            port = _port(ports, field)
            physical_face = mapping[endpoint]
            operands.append({"port": port["contract_identity"], "endpoint": field, "coefficient": 1,
                             "native_rate_scale": port["unit"]["scale"], "support": port["support"],
                             "outward_sign": physical_face["outward_sign"], "outward_axis": physical_face["axis"]})
        body = {"name": name, "edge": edge["identity"], "topology": mapping, "conserved_laws": shared["laws"],
                "symbolic_cancellation": shared, "maximum_absolute_residual_si": format_rational(tolerance),
                "residual": {"kind": "sum_of_independently_realized_outward_integrals", "amount_dimension": dimension,
                             "terms": operands, "supports": [slab.clock for slab in slabs]},
                "residual_status": "OPEN_INDEPENDENT_INTERFACE_RESIDUAL", "trace_status": "OPEN_PAIRED_TRACE_REALIZATION",
                "at": export(term.span)}
        result.append({**body, "identity": digest(body)})
    need(selected == edges.keys(), "COUPLING_METHOD_INTERFACE", "the residual roster must cover every interface", node)
    return result


def _splitting(node, members, rows, slabs):
    required = {(member, law["storage_name"]): law
                for member in members for law in rows[member]["model"].get("conservation", ())}
    seen = set()
    result = []
    for term in elements(node):
        spec = fields(term, {"state", "maximum_error"})
        selected = _expression_path(spec["state"])
        need(selected in required and selected not in seen, "COUPLING_METHOD_SPLITTING",
             "select each coupled conserved storage state exactly once", spec["state"])
        seen.add(selected)
        law = required[selected]
        unit = law["storage_unit"]
        tolerance = _coordinate(spec["maximum_error"], unit["dimension"])
        need(tolerance >= 0, "COUPLING_METHOD_SPLITTING", "set a nonnegative storage error allowance", spec["maximum_error"])
        result.append({"state": law["storage"], "law": law["identity"], "support": law["support"], "unit": unit,
                       "supports": [slab.clock for slab in slabs], "maximum_absolute_error_si": format_rational(tolerance),
                       "comparison": "same_support_joint_solution", "status": "OPEN_SPLITTING_AND_SUBCYCLING_ERROR",
                       "at": export(term.span)})
    need(seen == required.keys(), "COUPLING_METHOD_SPLITTING", "record splitting allowances for all coupled inventories", node)
    return result


def coupling_method_contract(node, system, rows, declarations):
    """Bind a conservative transfer method without approving its applicability."""
    spec = fields(node, {"kind", "slabs", "interfaces", "splitting"}, {"continuum", "joint_operator", "spatial_fluxes"})
    solve = system.get("solve")
    kind = label(spec["kind"])
    need(solve is not None and (kind == "fixed_shared_integral" or
         (kind == "translating_shared_integral" and "continuum" in spec)), "COUPLING_METHOD_OPERATOR",
         "select fixed shared integrals or supply a translating two-region continuum law", spec["kind"])
    participants = solve["models"]
    models = [rows[name]["model"] for name in participants]
    clock = models[0]["space_time"]["time"]
    need(clock["kind"] == "interval" and all("boundary_contract" in model and model["space_time"]["time"] == clock
                                           for model in models), "COUPLING_METHOD_SUPPORT",
         "the exchange method needs identical exact clocks and rectangular boundary contracts", node)
    slabs = _slabs(spec["slabs"], participants, rows, clock)
    topology = _topology(rows, participants, slabs)
    ports = {name: {port["name"]: port for port in rows[name]["model"]["ports"]} for name in participants}
    laws = {law["identity"]: law for model in models for law in model.get("conservation", ())}
    interfaces = _interfaces(spec["interfaces"], solve, ports, laws, slabs)
    splitting = _splitting(spec["splitting"], participants, rows, slabs)
    guarded = any(participant["guarded_segments"] for participant in topology)
    result = {"kind": kind, "system": system["identity"], "clock": clock, "topology": topology,
              "order": solve["order"], "iteration": solve["iteration"],
              "slabs": [{"time": slab.clock, "steps": list(slab.steps), "at": export(slab.source.span)} for slab in slabs],
              "interfaces": interfaces, "splitting": splitting, "status": "OPEN_COUPLING_METHOD",
              "operator_applicability": "OPEN_PHYSICAL_OPERATOR_REALIZATION",
              "state_controlled_synchronization": ("OPEN_STATE_CONTROLLED_CUTS" if guarded
                                                   else "NO_STATE_CONTROLLED_CUT_DECLARED"),
              "execution_authorized": False, "at": export(node.span)}
    if "continuum" in spec:
        from .scientific_continuum_system import lower

        result["continuum"] = lower(spec["continuum"], result, participants, rows)
        result["operator_applicability"] = result["continuum"]["status"]
    if "joint_operator" in spec:
        from .scientific_joint_inventory import lower_joint_inventory

        need(kind == "fixed_shared_integral", "COUPLING_JOINT_OPERATOR",
             "select a fixed face for the joint inventory reference", spec["joint_operator"])
        result["joint_reference"] = lower_joint_inventory(spec["joint_operator"], solve, rows, declarations, result)
    if "spatial_fluxes" in spec:
        from .scientific_interface_diffusion import lower_spatial_fluxes

        need(kind == "fixed_shared_integral", "COUPLING_DIFFUSION_GEOMETRY",
             "two-point diffusion requires a fixed mapped face", spec["spatial_fluxes"])
        result["spatial_fluxes"] = lower_spatial_fluxes(spec["spatial_fluxes"], solve, interfaces, rows)
    return {**result, "identity": digest(result)}
