"""Lower conserved amounts and local algebraic constraints to one residual system."""

from .ast import export
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_control_face import transport
from .scientific_support import elements, fields, label, need


def _interface_unknown(site, selector, member, port, method, spatial):
    # One algebraic unknown for the source's total outward rate. The other
    # side gets the opposite signed flux from the existing interface map.
    name = label(selector)
    link = next((e for e in method["interfaces"] if e["name"] == name), None)
    op = next((e for e in spatial if link and e["interface"] == link["edge"]), None)
    need(op is not None and op["normal_from"][0] == member["name"],
         "CONTINUUM_TRACE", "a trace unknown belongs to the sending model of a spatial operator", selector)
    outlet = next(p for p in member["model"]["ports"] if p["name"] == op["normal_from"][1])
    value = outlet["term"]["fields"]["value"]
    need(value and value["kind"] == "name" and value["fields"]["name"] == port["name"]
         and port["unit"] == outlet["unit"], "CONTINUUM_TRACE",
         "export the selected scalar rate directly at its original unit", site)
    opening = member["model"]["boundary_contract"]["opening"][port["name"]]
    bands = [opening["value_si"], op["opening"]["declared_outward_si"], op["opening"]["predicted_outward_si"]]
    need(max(parse_rational(x[0]) for x in bands) <= min(parse_rational(x[1]) for x in bands),
         "CONTINUUM_TRACE", "inconsistent opening values for the algebraic outward rate", site)
    body = {"model": member["identity"], "unknown": port["contract_identity"], "mass_diagonal": 0,
            "support": outlet["support"], "opening": opening, "equation": name,
            "residual": {"op": "outward_rate_minus_transport_si", "outlet": outlet["contract_identity"],
                         "transport": op["identity"]},
            "consistency": "OPEN_INITIAL_ALGEBRAIC_CONSISTENCY",
            "regularity": "OPEN_ALGEBRAIC_RANK_AND_INDEX", "at": export(site.span)}
    return {**body, "identity": digest(body)}


def _residuals(node, members, rows, differential, method, spatial):
    remaining = {(model, p["name"]): p for model in members for p in rows[model]["model"]["ports"]
                 if p["role"] == "state" and (model, p["name"]) not in differential}
    seen, result = set(), []
    for item in elements(node):
        spec = fields(item, {"unknown"}, {"residual", "interface"})
        need(len(spec) == 2, "CONTINUUM_ALGEBRAIC", "select one equation or one transport trace", item)
        path = _expression_path(spec["unknown"])
        need(path in remaining, "CONTINUUM_ALGEBRAIC",
             "bind one remaining state of this system to each algebraic residual", spec["unknown"])
        model, state = path
        port = remaining.pop(path)
        if "interface" in spec:
            result.append(_interface_unknown(item, spec["interface"], rows[model], port, method, spatial))
            continue
        name = label(spec["residual"])
        equation = next((e for e in rows[model]["model_members"]
                         if e["kind"] == "equation" and e["name"] == name), None)
        need(equation is not None and (model, name) not in seen and state in {
            p["name"] for p in equation.get("component_use", {}).get("ports", ())},
            "CONTINUUM_RESIDUAL", "select a distinct typed equation involving the algebraic unknown", item)
        seen.add((model, name))
        term = equation["term"]["fields"]
        need(equation["left_type"]["name"] == equation["right_type"]["name"] == "Quantity",
             "CONTINUUM_RESIDUAL", "use a dimensioned equality for the algebraic condition", item)
        body = {"model": rows[model]["identity"], "unknown": port["contract_identity"],
                "support": port["support"], "equation": name, "mass_diagonal": 0,
                "residual": {"op": "subtract", "left": term["left"], "right": term["right"],
                             "bindings": equation["component_use"]["identity"]},
                "opening": rows[model]["model"]["boundary_contract"]["opening"][state],
                "consistency": "OPEN_INITIAL_ALGEBRAIC_CONSISTENCY",
                "regularity": "OPEN_ALGEBRAIC_RANK_AND_INDEX", "at": export(item.span)}
        result.append({**body, "identity": digest(body)})
    need(not remaining, "CONTINUUM_ALGEBRAIC", "each state needs a balance or a local algebraic residual", node)
    return result


def _regime(spec, law):
    regime = label(spec)
    volume = law["quantity"]["kind"] == "volume"
    low = parse_rational(law["opening"]["value_si"][0])
    allowed = {"wet", "wet_dry"} if volume else {"nonnegative", "signed"}
    if law["quantity"]["kind"] in {"mass", "species"}:
        allowed = {"nonnegative"}
    need(regime in allowed and (regime == "signed" or low >= 0) and (regime != "wet" or low > 0),
         "CONTINUUM_REGIME", "select a regime compatible with the conserved quantity and opening", spec)
    if regime == "wet_dry":
        gates = ["nonnegative_inventory", "zero_export_from_empty_donor", "no_division_by_water_depth",
                 "inward_or_zero_rhs_at_dry_state", "locate_wetting_and_drying_cuts"]
    elif regime == "wet":
        gates = ["positive_lower_bound_over_full_trajectory"]
    elif regime == "nonnegative":
        gates = ["nonnegative_invariant_region", "inward_or_zero_rhs_at_zero"]
    else:
        gates = ["signed_admissible_range_over_full_trajectory"]
    return {"kind": regime, "required": gates, "status": "OPEN_TRAJECTORY_REGIME"}


def _balances(node, required, rows, interfaces):
    seen, result = set(), []
    for site in elements(node):
        item = fields(site, {"state", "regime"})
        path = _expression_path(item["state"])
        need(path in required and path not in seen, "CONTINUUM_ROSTER",
             "declare exactly one regime for each conserved state", site)
        seen.add(path)
        model, name = path
        law = required[path]
        inputs = []
        for term in law["terms"]:
            part = {"kind": term["kind"], "coefficient": term["coefficient"],
                    "port": term.get("port"), "status": term["status"], "at": term["at"]}
            if term["kind"] == "outward_face":
                part["face"] = term["face"]
            if term.get("flux_kind") == "interface":
                key = (model, term["port_name"])
                need(key in interfaces, "CONTINUUM_INTERFACE", "a balance has an unpaired interface trace", site)
                edge, sign = interfaces[key]
                part.update(shared_interface=edge, coefficient=sign, outward_to_shared=-sign)
            if "rate_calendar" in term:
                part["calendar"] = term["rate_calendar"]
            if "operator" in term:
                port = next(p for p in rows[model]["model"]["ports"] if p["contract_identity"] == term["port"])
                part["operator"] = {"identity": term["operator"], "term": port["term"]["fields"]["value"],
                                    "validity": term["validity"]["identity"],
                                    "role": "trace_constraint" if "face" in term else "local_kinetics"}
            inputs.append(part)
        body = {"model": rows[model]["identity"], "state": name, "unknown": law["storage"],
                "law": law["identity"], "mass_diagonal": 1, "rate_dimension": law["rate_dimension"],
                "support": law["support"], "opening": law["opening"], "regime": _regime(item["regime"], law),
                "rhs": {"op": "signed_sum_si", "terms": inputs}, "jumps": law["cuts"],
                "assumptions": law["assumptions"], "at": export(site.span)}
        result.append({**body, "identity": digest(body)})
    need(seen == required.keys(), "CONTINUUM_ROSTER", "each balance needs its own applicability regime", node)
    return result


def _forward_transport(method, balances, spatial):
    """Bound the sum of outward diagonal rates across all faces of each box."""
    result = []
    for balance in balances:
        law = balance["law"]
        attached = [(op, op["law_order"].index(law)) for op in spatial if law in op["law_order"]]
        if not attached:
            continue
        for index, slab in enumerate(method["slabs"]):
            dt = parse_rational(next(s["duration_s"] for s in slab["steps"] if s["model"] == balance["model"]))
            contributions = []
            for op, side in attached:
                trace = op["trace"]["outward_coefficients_si"]
                support = op["trajectory"][index]
                smallest = min(parse_rational(support[k]["region_measure_si"][side]) for k in ("start", "end"))
                loss = abs(parse_rational(trace[side])) / smallest
                contributions.append((op["identity"], dt * loss))
            fraction = sum(c[1] for c in contributions)
            strict = balance["regime"]["kind"] == "wet"
            available = fraction < 1 if strict else fraction <= 1
            result.append({"law": law, "slab": index, "substep_s": format_rational(dt),
                           "outward": [{"operator": e, "fraction": format_rational(f)} for e, f in contributions],
                           "reserved_diagonal": format_rational(1 - fraction),
                           "criterion": "strictly_positive" if strict else "nonnegative",
                           "transport_only": "SUFFICIENT_DIAGONAL" if available else "OPEN_REDUCE_STEP_OR_CHANGE_METHOD",
                           "other_sources_and_boundary": "OPEN_REMAINING_DEPLETION_AND_DRIFT",
                           "synchronization": "OPEN_NEIGHBOR_STATE_AND_SUBCYCLE_CONSISTENCY"})
    return result


def lower(node, method, participants, rows):
    spec = fields(node, {"basis", "balances", "algebraic"}, {"transport"})
    basis = label(spec["basis"])
    moving = method["kind"] == "translating_shared_integral"
    need((basis == "box_average" and "transport" in spec) or
         (basis == "lumped" and "transport" not in spec and not moving),
         "CONTINUUM_BASIS", "use lumped fixed balances or specify scalar box-average transport", node)
    required = {(m, law["storage_name"]): law for m in participants
                for law in rows[m]["model"].get("conservation", ())}
    need(required and (not moving or len(required) == len(participants) == 2),
         "CONTINUUM_ROSTER", "translation supports one conserved amount in each of two regions", node)
    ledger = {law["identity"]: law for law in required.values()}
    interfaces = {}
    for edge in method["interfaces"]:
        for side, term in enumerate(edge["residual"]["terms"]):
            interfaces[tuple(term["endpoint"])] = edge["edge"], (-1 if side == 0 else 1)
    balances = _balances(spec["balances"], required, rows, interfaces)
    spatial = transport(spec["transport"], method, ledger) if basis == "box_average" else []
    reverse = [e["interface"] for e in spatial if parse_rational(e["trace"]["outward_coefficients_si"][1]) != 0]
    need(not reverse or method["order"] == "simultaneous" or method["iteration"] is not None,
         "CONTINUUM_FEEDBACK", "diffusive or reverse transfer needs a joint solve or bounded iteration", node)
    algebraic = _residuals(spec["algebraic"], participants, rows, required, method, spatial)
    result = {"basis": basis, "form": "mass_matrix_dae" if algebraic else "conservative_ode",
              "clock": method["clock"], "differential": balances, "algebraic": algebraic,
              "transport": spatial, "receiver_to_producer": reverse,
              "scheduling": {"order": method["order"], "iteration": method["iteration"]},
              "geometry": ("opening_boxes_with_affine_shared_face" if moving else "fixed_boxes"),
              "forward_euler_transport": _forward_transport(method, balances, spatial),
              "obligations": ["independent_trace_and_interface_residual", "same_support_splitting_error",
                              "source_kinetics_validity", "boundary_coverage_and_activation", "jump_consistency",
                              "regime_invariance", "method_stability_and_error"] +
                             (["moving_support_adoption", "swept_transfer_consistency"] if moving else []),
              "unsupported": ["unstructured_or_deforming_mesh", "general_tensor_transport",
                              "nonlocal_algebraic_constraints", "shock_and_entropy_certification"],
              "status": "OPEN_OPERATOR_ADMISSIBILITY", "execution_authorized": False, "at": export(node.span)}
    return {**result, "identity": digest(result)}
