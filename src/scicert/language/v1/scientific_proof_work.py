"""Request formal work from the typed method and quantities of interest."""

from scicert.core.codec import raw_digest
from scicert.core.lean_audit import ALLOWED

from . import scientific_step_obligations as scalar
from .ast import LanguageError, Span
from .compiler import digest, validate_compilation
from .exact_wire import format_rational as wire, parse_rational as read

FORMAT = "scicert-scientific-method-proof-work/1"
CHOICE = "method_obligations/1"
_AFFINE = "joint_affine_taylor/1"
_GROWTH = "GeoLean.Numerics.RationalDefectGrowth"
_SOURCE = {"path": "lean/GeoLean/Numerics/RationalDefectGrowth.lean",
           "revision": "15fccbeb1ee90fbd2de3bd7e05ff479d91cf67ae",
           "sha256": "sha256:c91535b9ece0ecfa589bf0a493a68ae2904d929c8232c210757085ce51fed528"}
_RESERVOIR = "GeoLean.Numerics.SampleHeldInventory"
_RESERVOIR_SOURCE = {"path": "lean/GeoLean/Numerics/SampleHeldInventory.lean",
                     "revision": "4266ced7ba69e7174ccd92dc8890be90d0133521",
                     "sha256": "sha256:1a2c9dff75adccfefbf1149ffa8ee31b147cd20685b2f6df45803a35e7caf7a5"}
_SAMPLED = "GeoLean.Validation.SampledForecastCrossing"
_SAMPLED_SOURCE = {"path": "lean/GeoLean/Validation/SampledForecastCrossing.lean",
                   "revision": "4d6a3f73ae60ca2835ee17489941bbbd01d2f2c4",
                   "sha256": "sha256:a2401b60a56e15e463987db66210ff124dda6a50e78f8714ef9037b0f30844f2"}


def _bound(record):
    return {**record, "identity": digest(record)}


def _open(subject, goal, premises, statement, *, empirical=()):
    return _bound({"subject": subject, "goal": goal, "statement": statement, "formal_premises": list(premises),
                   "empirical_assumptions": list(empirical), "declarations": [], "status": "OPEN_PROOF_BRIDGE"})


def _operators(item):
    request = {key: item[key] for key in ("identity", "kind", "source", "model", "subject", "support", "at")}
    estimate = item["estimate"]
    return [
        _open(request, "typed_source_relation", ("source_denotation", "dimensions", "declared_regime"),
              item["residual"]),
        _open(request, "source_to_execution", ("checked_lowering", "original_operands", "exact_trace_on_support"),
              {"relation": "native_trace_evaluates_authored_operator", "selected_operators": item["operators"]}),
        _open(request, "stability_and_error_transport",
              tuple(estimate.get("require", estimate.get("premises", ("applicable_estimator",)))),
              {"relation": "enclose_error_in_quantity_of_interest", "method_request": estimate},
              empirical=("reviewed_state_and_operator_applicability",)),
    ]


def _affine_steps(work):
    trials = work["plan"]["attempts"]
    return [{"level": trial["level"], "requested_status": trial["status"],
             "rows": [{"step": part["identity"],
                       "elapsed_s": wire(read(part["interval_s"][1]) - read(part["interval_s"][0])),
                       "gain": part["growth_upper"],
                       "previous_error_si": part["start_error_upper_si"],
                       "local_defect_si": part["residual_norm_integral_si"],
                       "error_upper_si": part["same_ivp_error_upper_si"],
                       "discrete_residual_si": part["discrete_inventory_defect_si"]}
                      for part in trial["steps"]]}
            for trial in trials if "steps" in trial]


def _affine_obligations(work):
    subject = {"work": work["identity"], "joint_source": work["joint_source"], "equations": work["equations"],
               "native_request": work["native_request"], "method": work["format"], "operator": work["operator"],
               "time": work["time"], "spatial_support": work["spatial_support"],
               "quantity": work["endpoint_target"], "path_tolerance_si": work["path_tolerance_si"]}
    steps = _affine_steps(work)
    obligations = [
        _open(subject, "domain_admissibility", ("existence", "source_domain_invariance"),
              work["admissible_domain"], empirical=("adopted_lumped_inventory_regime",)),
        _open(subject, "interface_exchange", ("opposed_faces", "independently_realized_outward_traces"),
              work["interface_residual"]),
        _open(subject, "continuous_residual_to_solution",
              ("affine_flow_correspondence", "matrix_norm_growth_bound", "exact_local_defect", "initial_error_bound"),
              {"relation": "valid_path_radius_encloses_every_admitted_solution", "known_scalar_lemma": {
                  **_SOURCE, "declaration": _GROWTH + ".defectRadius_bounds"}},
              empirical=("reviewed_physical_reduction_and_input_enclosure",)),
    ]
    if steps:
        declarations = [_GROWTH + ".exp_rate_bound_on_slab"]
        statement = {"rate_upper_per_s": work["logarithmic_rate_upper_per_s"], "trials": steps,
                     "comparison": "exp(rate times elapsed) is bounded on each slab",
                     "recurrence": "error_upper = gain times (previous_error + local_defect)",
                     "discrete_balance": "recorded_inventory_residual = 0"}
        obligations.append(_bound({"subject": subject, "goal": "affine_step_arithmetic_and_scalar_gain",
                                   "statement": statement, "formal_premises": ["rational_operands_as_bound"],
                                   "empirical_assumptions": [], "declarations": declarations,
                                   "proof_source": _SOURCE, "status": "PENDING_NAMED_KERNEL_REPLAY"}))
    return obligations


def _reservoir_obligations(run):
    method = run["method_contract"]
    subject = {"method": run["method_sha256"], "operator": method["operator"], "law": method["balance"],
               "regime": run["regime_sha256"], "model": method["model"], "target": run["target_utc_s"],
               "geometry": method["geometry_sha256"], "opening_contract": method["opening_contract_sha256"],
               "area_original_node": method["map_dataset"], "quantity_unit": method["unit"]}
    capacity = {"relation": "inventory_stays_in_admissible_band_on_every_slab",
                "admissible_si": method["admissible_si"]}
    projection = {"relation": "dated_flow_is_held_opening_rate_or_its_overlap_mean",
                  "sampling": method["sampling"], "support": run["target_utc_s"]}
    inputs = {"gain_per_s": method["gain_per_s"], "step_s": str(method["step_s"]),
              "area_m2": method["area_m2"], "density_kg_m3": method["density_kg_m3"]}
    return [
        _bound({"subject": subject, "goal": "sample_held_retention_and_conversion_signs", "statement": inputs,
                "formal_premises": ["rational_operands_as_bound"], "empirical_assumptions": [],
                "declarations": [_RESERVOIR + ".retention_nonnegative"], "proof_source": _RESERVOIR_SOURCE,
                "status": "PENDING_NAMED_KERNEL_REPLAY"}),
        _open(subject, "sample_held_domain_and_conservation",
              ("exact_slab_opening", "nonnegative_cumulative_forcing", "same_support_capacity"),
              {**capacity, "proof_source": _RESERVOIR_SOURCE, "declarations": [
                  _RESERVOIR + ".interior_in_capacity", _RESERVOIR + ".slab_conservation",
                  _RESERVOIR + ".forecast_inventory_interval"]},
              empirical=("applies_to_actual_storage", "authenticated_area_and_density", "actual_inputs_inside_admitted_bands")),
        _open(subject, "dated_discharge_projection",
              ("same_gauge_operator", "complete_nonoverlapping_target_partition", "forecast_time_lineage"),
              {**projection, "proof_source": _RESERVOIR_SOURCE,
               "declarations": [_RESERVOIR + ".overlap_weighted_outflow_interval"]},
              empirical=("reviewed_source_observable_interpretation",)),
    ]


def _sampled_comparisons(samples, event):
    direction = 1 if event["direction"] == "at_or_above" else -1
    threshold = read(event["threshold_si"])
    rows = []
    for label in event["samples_s"]:
        sample = samples[label]
        margin = direction * (read(sample["value_si"]) - threshold)
        radius = read(sample["radius_si"])
        low, high = margin - radius, margin + radius
        judgment = "at_or_past" if low >= 0 else "strictly_before" if high < 0 else "open"
        rows.append({"time_s": label, "step": sample["step"], "signed_margin_si": [wire(low), wire(high)],
                     "judgment": judgment})
    return rows


def _decision_obligations(temporal):
    projection = temporal["projection"]
    results = {row["id"]: row for row in projection["events"]}
    samples = {row["time_s"]: row for row in projection["samples"]}
    obligations, supported = [], []
    for event in temporal["events"]:
        subject = {"method": temporal["identity"], "law": temporal["law"], "state": temporal["state"],
                   "clock": temporal["clock"], "event": event}
        checked = results[event["id"]]
        obligations.append(_open(subject, "first_attainment",
                                 ("nonempty_admissible_trajectory", "complete_ordered_support",
                                  "verified_margins_and_state_errors", "first_attainment_exclusion_before_bracket"),
                                 checked, empirical=("applicable_physical_threshold_and_clock",)))
        if event["kind"] == "sampled" and projection["status"] == "CONDITIONAL_PROJECTION":
            signed = _sampled_comparisons(samples, event)
            if any(row["judgment"] != "open" for row in signed):
                supported.append({"subject": subject, "samples": signed})
    if supported:
        obligations.append(_bound({"subject": {"method": temporal["identity"], "state": temporal["state"]},
                                   "goal": "sampled_inclusive_threshold_signs", "statement": supported,
                                   "formal_premises": ["each signed actual margin lies in its declared interval"],
                                   "empirical_assumptions": [], "proof_source": _SAMPLED_SOURCE,
                                   "declarations": [_SAMPLED + ".definitely_low", _SAMPLED + ".definitely_high"],
                                   "status": "PENDING_NAMED_KERNEL_REPLAY"}))
    return obligations


def lower(study, candidate, claims, validation):
    experiment = candidate["experiment"]
    work = experiment["method_work"]
    subject = {"study": study["identity"], "root_source": study["origin"]["source_sha256"],
               "experiment": candidate["identity"], "system": experiment["system"], "solver": experiment["method"],
               "method_work": work["identity"], "input_bindings": experiment["inputs"],
               "nominal_inputs": experiment["untyped_data"], "unresolved_ports": experiment["unresolved_ports"],
               "forecast_availability": candidate["availability"], "archive": candidate.get("archive")}
    obligations = [row for item in work["requests"] for row in _operators(item)]
    obligations.extend(scalar.obligations(experiment, _open, _sampled_comparisons))
    if experiment.get("numerical_work", {}).get("format") == _AFFINE:
        obligations.extend(_affine_obligations(experiment["numerical_work"]))
    if "temporal" in experiment:
        obligations.extend(_decision_obligations(experiment["temporal"]))
    reservoir = candidate.get("archive", {}).get("conservative_run")
    if reservoir is not None:
        obligations.extend(_reservoir_obligations(reservoir))
    for row in claims:
        claim_subject = {"claim": row["identity"], "at": row["origin"], "site": row["reference_sites"]}
        obligations.append(_open(claim_subject, "target_decision", ("observable_enclosure_on_target_support",
                                                                    "threshold_margin", "decision_clock"),
                                 row["proposition"], empirical=("adopted_instrument_and_policy_scope",)))
    return _bound({"format": FORMAT, "subject": subject, "requirements": study.get("requirements"),
                   "validation": [row["identity"] for row in validation], "allowed_axioms": sorted(ALLOWED),
                   "obligations": obligations, "kernel_checked": False, "execution_authorized": False})


def _rat(value):
    q = read(value)
    return f"(({q.numerator} : ℝ) / {q.denominator})"


def _render_affine(obligation):
    rate = _rat(obligation["statement"]["rate_upper_per_s"])
    source = []
    names = []
    for trial in obligation["statement"]["trials"]:
        for index, row in enumerate(trial["rows"]):
            step, gain, earlier, defect, ending, residual = (_rat(row[key]) for key in (
                "elapsed_s", "gain", "previous_error_si", "local_defect_si", "error_upper_si", "discrete_residual_si"))
            tag = f'{trial["level"]}_{index}'
            name = f"gain_{tag}"
            source += [f"theorem {name} (elapsed : ℝ) (within : elapsed ≤ {step}) :",
                       f"    Real.exp ({rate} * elapsed) ≤ {gain} := by",
                       f"  have result := {_GROWTH}.exp_rate_bound_on_slab {rate} {step}",
                       "    elapsed (by norm_num) within (by norm_num)",
                       "  convert result using 1 <;> norm_num"]
            names.append("SciCert.GeneratedMethodProof." + name)
            name = f"check_{tag}"
            source += [f"theorem {name} : {ending} = {gain} * ({earlier} + {defect}) ∧ {residual} = 0 := by",
                       "  norm_num"]
            names.append("SciCert.GeneratedMethodProof." + name)
    return source, names


def _render_reservoir(obligation):
    statement = obligation["statement"]
    gain, step, area, density = (_rat(statement[key]) for key in ("gain_per_s", "step_s", "area_m2", "density_kg_m3"))
    return [
        f"theorem declared_retention : 0 ≤ {_RESERVOIR}.retention {gain} {step} :=",
        f"  {_RESERVOIR}.retention_nonnegative (by norm_num)",
        f"theorem declared_conversion : 0 ≤ {area} ∧ 0 < {density} := by norm_num",
    ], ["SciCert.GeneratedMethodProof.declared_retention", "SciCert.GeneratedMethodProof.declared_conversion"]


def _render_sampled(obligation):
    source, names = [], []
    for i, rule in enumerate(obligation["statement"]):
        for j, row in enumerate(rule["samples"]):
            judgment = row["judgment"]
            if judgment == "open":
                continue
            name = f"sample_{i}_{j}"
            if judgment == "at_or_past":
                lower = _rat(row["signed_margin_si"][0])
                source += [f"theorem {name} (value : ℝ) (cover : {lower} ≤ value) : 0 ≤ value :=",
                           f"  {_SAMPLED}.definitely_high cover (le_refl 0) (by norm_num)"]
            else:
                upper = _rat(row["signed_margin_si"][1])
                source += [f"theorem {name} (value : ℝ) (cover : value ≤ {upper}) : value < 0 :=",
                           f"  {_SAMPLED}.definitely_low cover (le_refl 0) (by norm_num)"]
            names.append("SciCert.GeneratedMethodProof." + name)
    return source, names


def _proof_input(request):
    supported = {scalar.GOAL: (scalar.MODULE, scalar.render),
                 "affine_step_arithmetic_and_scalar_gain": (_GROWTH, _render_affine),
                 "sample_held_retention_and_conversion_signs": (_RESERVOIR, _render_reservoir),
                 "sampled_inclusive_threshold_signs": (_SAMPLED, _render_sampled)}
    imports, statements, names = set(), [], []
    for obligation in request["obligations"]:
        if obligation["goal"] in supported:
            module, render = supported[obligation["goal"]]
            rendered, generated = render(obligation)
            imports.add(module)
            statements.extend(rendered)
            names.extend((*obligation["declarations"], *generated))
    if not statements:
        raise LanguageError("SCI_RSI_PROOF_BRIDGE_OPEN", "No generated arithmetic applies to this request", Span())
    source = [*(f"import {name}" for name in sorted(imports)), "", "namespace SciCert.GeneratedMethodProof",
              *statements, "end SciCert.GeneratedMethodProof", "", *("#print axioms " + name for name in names)]
    rendered = ("\n".join(source) + "\n").encode()
    return {"request_sha256": request["identity"], "proof_source_sha256": raw_digest(rendered),
            "declarations": names, "allowed_axioms": request["allowed_axioms"], "proof_source": rendered}


def render_proof_input(source, artifact, *, request_sha256, dependencies=()):
    """Regenerate exact proof source from a recompiled, selected scientific study."""
    checked = validate_compilation(source, artifact, dependencies)
    graph = checked["scientific"]
    study = next(row for row in graph["nodes"] if row["identity"] == graph["study"])
    request = study.get("proof_work")
    if request is None or request["identity"] != request_sha256:
        raise LanguageError("SCI_RSI_PROOF_WORK_SUBJECT", "Select the exact compiled study proof request", Span())
    return _proof_input(request)
