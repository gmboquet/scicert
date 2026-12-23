"""Issue value and tangent requests from the same model expressions."""

from .compiler import digest
from .scientific_tangent_source import Expressions
from .scientific_tangent_terms import OpenRule, dimension
from .scientific_variation_boxes import boxes, enclose


def _signed_balance(expr, law, at):
    graph = expr.graph
    dim = tuple(law["rate_dimension"])
    rhs = graph.literal(0, dim, at)
    for term in law["terms"]:
        location = {**at, "span": term["at"]}
        if "port_name" not in term:
            raise OpenRule("UNBOUND_EXTERIOR_TRACE", location)
        if term["status"] == "OPEN_CONSERVATION_FACE_ACTIVATION":
            raise OpenRule("ACTIVATION_NEEDS_SIDE_OR_ENCLOSURE", location)
        value = expr.port(term["port_name"])
        rhs = graph.combine("+" if term["coefficient"] == 1 else "-", rhs, value, location)
    rate = graph.variable("state_rate", law["storage_name"], law["storage"], dim, at)
    return [rhs, graph.combine("-", rate, rhs, at)]


def _bind(body):
    return {**body, "identity": digest(body)}


def _sensitivities(graph, columns, roots, record):
    """Formal residual differentiation. Input trajectories are fixed in this partial."""
    selected = len(roots) - 1
    coupled = [item for item in columns if item["role"] in {"state", "state_rate"}]
    rows = []
    for column in columns:
        if column["role"] != "parameter":
            continue
        parameter = column["variable"]
        # dR/dp + Σ R_x S + Σ R_xdot Sdot = 0. For a reported output
        # the same expression is its first variation, not a constraint.
        terms = []
        for item in coupled:
            variable = item["variable"]
            units = dimension(graph.dim(variable), graph.dim(parameter), -1)
            terms.append({"coefficient": item["partials"][selected], "variable": variable,
                          "factor": "sensitivity_rate" if item["role"] == "state_rate" else "sensitivity",
                          "factor_dimension": list(units)})
        rows.append({"parameter": parameter, "fixed_input_partial": column["partials"][selected],
                     "chain_terms": terms, "dimension": list(graph.dim(column["partials"][selected])),
                     "target": "output_variation" if record["kind"] == "output" else "zero",
                     "status": "OPEN_TRAJECTORY_INITIAL_AND_BOUNDARY_SENSITIVITY"})
    return rows


def _request(expr, record, domain, lower):
    graph = expr.graph
    try:
        roots = lower()
        columns = graph.jacobian(roots)
    except (OpenRule, RecursionError) as problem:
        return _bind({**record, "status": "OPEN_SYMBOLIC_RULE",
                      "reason": getattr(problem, "reason", "SYMBOLIC_DEPTH_LIMIT"),
                      "failure_at": getattr(problem, "at", record["at"]), "numerical_request": None, "proof_request": None,
                      "jacobian": None, "execution_authorized": False})
    expression = _bind({"format": "scicert-typed-law-terms/1", "source": record,
                        "terms": graph.nodes, "roots": roots, "columns": columns,
                        "sensitivity_equations": _sensitivities(graph, columns, roots, record),
                        "bindings": expr.inlined, "rewrites": graph.rewrites})
    conditions = [*expr.assumptions, *graph.guards.values()]
    conditions.append({"predicate": "smooth_interior_fixed_active_set", "at": record["at"]})
    for cut in record.get("cuts", ()):
        conditions.append({"predicate": "one_sided_traces_and_jump_map", "at": cut["at"],
                           "instant_s": cut["instant_s"], "status": "OPEN_JUMP_SENSITIVITY"})
    enclosure = _bind(enclose(expression, graph.guards, domain))
    common = {"expression": expression["identity"], "roots": roots, "domain": conditions,
              "conditional_enclosure": enclosure["identity"],
              "source": record["source_identity"], "scope": "smooth_interval_interior"}
    value = _bind({**common, "kind": "evaluate_si_terms", "status": "OPEN_VALUES_AND_ROUNDOFF"})
    proof = _bind({**common, "kind": "bound_residual_and_first_variation",
                   "numerical_request": value["identity"], "status": "OPEN_ENCLOSURE_AND_DERIVATION",
                   "requirements": ["premises_and_divisor_separation", "typed_rewrites_and_chain_rule",
                                    "initial_and_external_input_sensitivity", "parameter_independence",
                                    "domain_and_trace_coverage", "residual_enclosure", "initial_and_roundoff_error",
                                    "stability_and_accumulated_error", "event_and_threshold_sides"]})
    return _bind({**record, "expression": expression, "jacobian": columns, "enclosure": enclosure,
                  "numerical_request": value, "proof_request": proof,
                  "status": "CONDITIONAL_INTERIOR_EXPRESSION", "execution_authorized": False})


def lower(block, model, ordinary, origins):
    """Derive local balance, algebraic and output roots before selecting a method."""
    requests = []
    domain = boxes(model)
    ports = {p["name"]: p for p in model["ports"]}
    for law in model["conservation"]:
        expr = Expressions(block, model, ordinary, origins)
        at = {**expr.at(block, expr.root), "span": law["at"]}
        record = {"subject": law["id"], "kind": "balance", "source_identity": law["identity"],
                  "at": at, "root_names": ["rate_si", "rate_residual_si"], "support": law["support"],
                  "cuts": [{"instant_s": cut["instant_s"], "at": cut.get("at", at)} for cut in law["cuts"]],
                  "closure_validity": [term["validity"]["identity"] for term in law["terms"] if "validity" in term],
                  "assumptions": [item["identity"] for item in law["assumptions"]]}
        requests.append(_request(expr, record, domain, lambda: _signed_balance(expr, law, at)))
    for member in block["members"]:
        is_output = member.kind == "model_variable" and member["role"] == "output"
        if not is_output and member.kind != "equation":
            continue
        name = member["name"]
        expr = Expressions(block, model, ordinary, origins)
        at = expr.at(member, expr.root)
        if is_output:
            port = ports[name]
            source = {"contract": port["contract_identity"], "term": port["term"],
                      "binding": port.get("component_use", {}).get("identity")}
            record = {"subject": name, "kind": "output", "source_identity": digest(source),
                      "at": at, "root_names": ["value_si"], "support": port["support"]}
            requests.append(_request(expr, record, domain, lambda: [expr.port(name)]))
        else:
            from .questions import semantic_tree

            record = {"subject": name, "kind": "equation", "source_identity": digest(semantic_tree(member)),
                      "at": at, "root_names": ["equation_residual_si"], "support": model["space_time"]}

            def equation():
                left = expr.expr(member["left"], expr.root, {})
                right = expr.expr(member["right"], expr.root, {})
                return [expr.graph.combine("-", left, right, at)]

            requests.append(_request(expr, record, domain, equation))
    return {"format": "scicert-law-variations/1", "requests": requests,
            "identity": digest([request["identity"] for request in requests]),
            "scope": "local_partials_at_independent_ports",
            "global_sensitivity": "OPEN_COUPLED_VARIATIONAL_SOLUTION", "execution_authorized": False}
