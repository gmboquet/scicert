"""Bind each physical quantity to a residual and an independent error request."""
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .questions import semantic_tree


def _bind(record):
    return {**record, "identity": digest(record)}


def _projection(request):
    """A mean-value enclosure needs a bound for every dependent coordinate."""
    enclosure = request.get("enclosure", {})
    if not enclosure.get("roots_si") or not enclosure["roots_si"][0]:
        return {"status": "OPEN_OBSERVABLE_RANGE"}
    expr = request["expression"]
    coefficients = []
    for item in enclosure["partials_si"]:
        interval = item["partials"][0]
        if not interval:
            return {"status": "OPEN_OBSERVABLE_PARTIAL", "variable": item["variable"]}
        variable = expr["terms"][item["variable"]]
        coefficients.append({"port": variable["contract"], "role": variable["role"],
                             "absolute_factor_si": wire(max(abs(read(q)) for q in interval))})
    return {"status": "OPEN_ARGUMENT_RADII_AND_SEGMENT_COVERAGE", "coefficients": coefficients,
            "rule": "sum_absolute_factor_times_argument_radius_plus_evaluation_error",
            "premises": ["common_clock", "convex_box_between_states", "guards_on_entire_segment"]}


def _temporal(time):
    plan = time["plan"]
    implicit = time["scheme"] == "backward_euler"
    return {"route": time["scheme"], "operator": time["identity"], "grid_status": plan["status"],
            "evaluation": "closing" if implicit else "opening",
            "nonlinear": time.get("nonlinear"), "state_tolerance_si": time["state_error_si"],
            "stability": ("positive_lower_bound_on_one_minus_h_times_slope" if implicit
                          else "max_abs_one_plus_h_times_slope_and_dissipative_nonexpansion"),
            "refinement": {"retry": "halve_from_last_accepted", "limit": time["halvings"]},
            "convergence": "residual_and_inverse_scaled_error" if implicit else "direct_evaluation",
            "curvature_si": plan.get("curvature_bound_si"), "slopes_per_s": plan.get("slope_s_inverse"),
            "defect": "half_step_squared_times_sup_abs_rate_derivative",
            "propagate": ("inverse_times_old_plus_defect_plus_algebraic_residual" if implicit
                          else "amplification_times_old_plus_defect_plus_evaluation_error"),
            "trials": [s["identity"] for s in plan["attempts"]],
            "accepted": [plan["attempts"][i]["identity"] for i in plan["accepted"]],
            "status": ("CONDITIONAL_DISCRETE_TRAJECTORY" if plan["status"] == "CONDITIONAL_COMPLETE_GRID"
                       else "OPEN_TIME_PROPAGATION")}


def _spatial(grid, match):
    if grid.get("law") == match:
        levels = [{"operator": level["identity"], "parent": level["parent"],
                   "explicit_cap_s": level["transport_only_step_s"],
                   "unstable_cells": level["excessive_explicit_step_cells"],
                   "rate_error_l1_si": level["spatial_rate_l1_si"],
                   "integrated_space_term_si": (None if level["spatial_rate_l1_si"] is None
                       else wire(read(grid["trial_step_s"]) * read(level["spatial_rate_l1_si"])))}
                  for level in grid["levels"]]
        return {"route": "upwind_diffusive_finite_volume", "operator": grid["identity"], "levels": levels,
                "refinement": "listed_nested_levels_with_conservative_transfer",
                "stability": "trial_within_every_cell_cap_plus_source_and_clock_limits",
                "defect": "sum_shared_face_consistency_and_external_enclosures",
                "evaluation": "one_oppositely_signed_flux_per_internal_face",
                "status": "OPEN_BOUNDARY_SOURCE_AND_TIME_ERROR"}
    cell = next((c for c in grid.get("cells", ()) if c["law"] == match), None)
    if cell:
        return {"route": "joined_slabs", "operator": grid["identity"], "state": cell["state"],
                "refinement": "declared_restriction_only", "evaluation": "single_integral_per_face",
                "stability": "signed_outflow_and_joint_clock_bound",
                "defect": "trace_quadrature_geometry_and_reconstruction",
                "status": "OPEN_SPATIAL_AND_TIME_ERROR"}


def _route(method, source, storage):
    time = method.get("temporal", {})
    parts = []
    if time.get("law") == source and time["scheme"] != "ordered_split":
        parts.append(_temporal(time))
    space = _spatial(method.get("spatial", {}), source)
    if space:
        parts.append(space)
    group = method.get("coupling_admissibility", {})
    joint = method.get("numerical_work", {})
    if joint.get("format") == "joint_affine_taylor/1" and storage in group["joint_reference"]["state_ports"].values():
        parts.append({"route": "joint_affine_taylor", "operator": joint["identity"], "order": joint["order"],
                      "refinement": joint["maximum_dyadic_refinements"], "stability": joint["propagation"],
                      "defect": joint["continuum_defect"], "convergence": joint["stopping_rule"],
                      "path_tolerance_si": joint["path_tolerance_si"], "status": joint["plan"]["status"]})
    continuum = group.get("continuum", {})
    for item in continuum.get("differential", ()):
        if item["law"] != source:
            continue
        split = time.get("scheme") == "ordered_split"
        parts.append({"route": "ordered_split" if split else "coupled_inventory",
                      "operator": item["identity"], "clock": time["identity"] if split else digest(group["slabs"]),
                      "evaluation": "shared_interface_integrals_on_common_slabs",
                      "nonlinear": group["iteration"], "refinement": "declared_participant_substeps",
                      "stability": "outflow_cap_and_joint_amplification",
                      "convergence": "interface_defect_and_constraint_inverse",
                      "defect": "participant_time_plus_exchange_quadrature_plus_split_commutator",
                      "status": "OPEN_COUPLED_PROPAGATION"})
    return parts


def _balance(law, request, method):
    operators = _route(method, law["identity"], law["storage"])
    target = {"form": "end_minus_start_minus_signed_integrals_minus_signed_jumps",
              "storage": law["storage"], "unit": law["storage_unit"], "target_si": "0/1",
              "integrals": [{"source": term.get("port"), "coefficient": term["coefficient"],
                             "at": term["at"], "support": term.get("support", law["support"])}
                            for term in law["terms"]],
              "cuts": law["cuts"], "finite": digest(law["finite"])}
    return {"residual": target, "operators": operators,
            "estimate": {"status": "OPEN_ACCUMULATED_BOUND" if operators else "OPEN_UNSUPPORTED_METHOD",
                         "require": ["initial_projection", "side_limits_and_invariant_domain",
                                     "local_defect_or_enclosure", "algebraic_error", "rounding",
                                     "stability_transport", "physical_tolerance_and_margin"],
                         "symbolic_status": request["status"]}}


def _subject(request, member, method, laws):
    kind, source = request["kind"], request["source_identity"]
    body = {"subject": request["subject"], "kind": kind, "source": source, "model": member["identity"],
            "support": request["support"], "at": request["at"], "variation": request["identity"],
            "numerics": (request["numerical_request"] or {}).get("identity"),
            "proof": (request["proof_request"] or {}).get("identity")}
    if kind == "balance":
        body.update(_balance(laws[source], request, method))
    else:
        output = kind == "output"
        body.update(residual={"form": "reported_minus_expression" if output else "left_minus_right",
                              "target_si": "0/1", "roots": request.get("expression", {}).get("roots")},
                    operators=[{"route": "evaluate_typed_expression" if output else "algebraic_constraint",
                                "status": request["status"]}],
                    estimate=_projection(request) if output else
                    {"status": "OPEN_ALGEBRAIC_INVERSE", "require": [
                        "consistent_initial_data", "nonsingular_branch", "residual_enclosure",
                        "inverse_norm_and_solve_tolerance", "coupled_perturbation"]})
    return body


def work(props, system, rows, method):
    members = [rows[name] for name in system["solve"]["models"]] if "solve" in system else [system]
    plan = {key: semantic_tree(props[key]) for key in ("method", "mesh", "step", "bounds", "refinement")
            if key in props}
    plan.update(system=system["identity"], budget=method["budget"],
                bindings={k: digest(obj) for k, obj in method.items() if k not in {"system", "budget"}})
    contract = _bind(plan)
    work_items = []
    for member in members:
        model = member["model"]
        laws = {law["identity"]: law for law in model.get("conservation", ())}
        covered = set()
        for req in model.get("variations", {}).get("requests", ()):
            body = _subject(req, member, method, laws)
            if req["kind"] == "balance":
                covered.add(laws[req["source_identity"]]["storage_name"])
            else:
                covered.add(req["subject"])
            work_items.append(_bind({**body, "method": contract["identity"]}))
        for item in member["model_members"]:
            if item["name"] in covered or item.get("role") in {"input", "parameter"}:
                continue
            work_items.append(_bind({"method": contract["identity"], "model": member["identity"],
                                     "kind": item.get("role", item["kind"]), "subject": item["name"],
                                     "at": item["span"], "source": digest(item["term"]),
                                     "support": model["space_time"], "operators": [],
                                     "residual": {"form": "OPEN_GOVERNING_RELATION"},
                                     "estimate": {"status": "OPEN_UNSUPPORTED_METHOD"}}))
    return _bind({"format": "scicert-method-work/1", "contract": contract, "requests": work_items,
                  "execution_authorized": False, "continuous_error": "OPEN",
                  "zero_residual_establishes_continuous_accuracy": False})
