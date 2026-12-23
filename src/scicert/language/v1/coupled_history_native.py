"""Reconstruct coupled physical histories and check their calibrated inverse projections."""
from pathlib import Path

from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_source import SourceLines, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import calibrated_originals, calibrated_proxy_history, coupled_history, coupled_history_attainment, coupled_history_conflicts
from scicert.evidence import affine_feasibility_native as feasibility, affine_projection_native as projection
from scicert.numerics import affine_forward, calibrated_history_projection, coupled_history as solver
from scicert.packages import evidence, measurement_inference
from . import calibrated_posterior_native as polygon, calibrated_projection_aggregate as union
from . import coupled_conflict_native as conflict
from . import calibrated_projection_native as physical, joint_identification_native as joint, window_history_native

NAMESPACE = "SciCertCoupledHistory"
ORIGINALS = "SciCert.UQ.CoupledHistoryOriginals"
EQUATION = "SciCert.UQ.CoupledHistoryEquation"
HORIZON = "SciCert.UQ.CoupledHistoryHorizon"
MEAN_RATE = "SciCert.UQ.CoupledHistoryMeanRate"
NONEXPANSIVE = "SciCert.UQ.CoupledNonexpansiveHistory"
FORCING_TREND = "SciCert.UQ.CoupledHistoryForcingTrend"
TREND_ORIGINALS = "SciCert.UQ.CoupledHistoryTrendOriginals"
BILINEAR = "SciCert.UQ.CoupledHistoryBilinear"
PRODUCT_ORIGINALS = "SciCert.UQ.CoupledHistoryProductOriginals"
AVERAGE = "SciCert.UQ.CoupledHistoryAverage"
PRODUCT_MEAN = "SciCert.UQ.CoupledHistoryProductMean"
SOLUTIONS = "SciCert.UQ.CoupledHistorySolutions"
SIGNALS = "SciCert.UQ.CoupledHistorySignals"
FORM = "SciCert.Statistics.ContinuousForwardOriginals.Form"
MODULES = [*physical.MODULES, *("SciCert.UQ." + name for name in
           ("CoupledFlowCalculus", "CoupledDissipation", "CoupledHistoryFlow", "CoupledHistoryProbe")),
           EQUATION, "SciCert.UQ.CoupledHistoryExistence", "SciCert.UQ.CoupledHistoryUniqueness", FORCING_TREND,
           BILINEAR, ORIGINALS, "SciCert.UQ.CoupledMeshTrace", SOLUTIONS, SIGNALS, HORIZON, AVERAGE, MEAN_RATE,
           TREND_ORIGINALS, *conflict.MODULES]
METHODS = [*physical.METHODS, *conflict.METHODS, TREND_ORIGINALS + ".certify",
           "SciCert.UQ.CoupledFlowCalculus.step_bound",
           "SciCert.UQ.CoupledFlowCalculus.dissipative_step_bound", ORIGINALS + ".World.meshTrace_eq",
           ORIGINALS + ".World.dissipative_horizon_bound", ORIGINALS + ".World.mean_net_rate_bound",
           "SciCert.UQ.CoupledFlowCalculus.nonexpansive_step_bound", NONEXPANSIVE + ".certify",
           ORIGINALS + ".World.horizon_bound_of_terminal_cap", ORIGINALS + ".World.mean_net_rate_of_terminal_cap",
           ORIGINALS + ".World.mean_coordinate_bound",
           ORIGINALS + ".World.realizable_iff_original", ORIGINALS + ".World.unique_physical_history", ORIGINALS + ".canonical_signal_measurable",
           ORIGINALS + ".canonical_signal_enclosed", "SciCert.UQ.CoupledHistoryFlow.Law.dissipative_prefix_bound",
           "SciCert.UQ.CoupledFlowCalculus.affine_abs_endpoints", "SciCert.UQ.CoupledHistoryFlow.Law.partial_bound",
           "SciCert.UQ.CoupledHistoryFlow.Law.physical_iff_equation",
           "SciCert.UQ.CoupledHistoryFlow.Law.physical_mesh_invariant", "SciCert.UQ.CoupledHistoryFlow.Law.exact_trajectory", "SciCert.UQ.CoupledHistoryFlow.Probe.enclosed",
           *(ORIGINALS + "." + name for name in
           ("probe_enclosed", "World.channel_covered", "World.enclosed", "World.exact_range"))]
BINDING = "COUPLED_HISTORY_NATIVE_BINDING"


def strings(values):
    return joint._list(map(joint._string, values))


class _Study:
    def __init__(self, value, request, adopted_digest, attachments, budget, *, posterior=False, imports=(),
                 include_imports=True, shared_documents=None, evaluated=None, posterior_registration=None):
        require(type(request) is bytes and raw_digest(request) == adopted_digest, BINDING)
        self.budget = budget
        self.raw = {}
        self.mesh_names = {}
        if evaluated is None:
            f = coupled_history.evaluate_source(value, attachments, request, budget=budget,
                                                posterior=posterior, raw_projections=self.raw)
        else:
            f, self.raw = evaluated
        self.finding = f
        require(f["request_sha256"] == adopted_digest and f["model_digest"] == value["model_digest"]
                and f["target_id"] == value["target_id"], BINDING)
        if "diagnostic" in f:
            d = f["diagnostic"]
            raise VerificationError(d["code"], d["message"], d["path"])
        documents = {p: evidence.original_bytes(attachments, p, error_code=BINDING, nonempty=True) for p in f["originals"]}
        wrapper, model_id = f["model_digest"], f["physical_model"]
        model = decode(documents[model_id], budget.limits)
        self.axes = sorted(model["nuisance_bounds"])
        self.channels = sorted(model["channels"])
        self.laws = {k: v["dynamics"] for k, v in sorted(model["worlds"].items())}
        readings = [model["channels"][k]["source"] for k in self.channels]
        measurements = readings
        if f["format"] in coupled_history.PLANNED_FORMATS.values():
            adopted = decode(request, budget.limits)
            planned = {r["channel"] for r in coupled_history.read_planned(adopted, budget)["readings"]}
            require(planned <= set(self.channels), BINDING)
            designs = sorted(model["channels"][k]["source"] for k in planned)
            measurements = [model["channels"][k]["source"] for k in self.channels if k not in planned]
            require(f["planned_instrument_digests"] == designs and set(designs).isdisjoint(measurements), BINDING)
        curves = decode(documents[wrapper], budget.limits)["calibrations"]
        self.wrapper, self.model_id = wrapper, model_id
        require(f["nuisance_axes"] == self.axes and f["target_coordinate"] == model["target_coordinate"]
                and f["model_identity"] == model["model_id"] and curves == f["calibrations"]
                and f["simulation_digests"] == sorted(set(self.laws.values())) and f["measurement_digests"] == sorted(measurements)
                and set(curves) == set(self.channels) and set(f["ode_traces"]) == set(self.laws.values())
                and set(documents) == {wrapper, model_id, *readings, *curves.values(), *self.laws.values()}
                and set(f["histories" if posterior else "worlds"]) == set(self.laws), BINDING)
        if f["format"] == coupled_history.SET_BOUNDS_RESULT:
            from . import coupled_attainment_native, coupled_prior_attainment_native
            imports = (*imports, coupled_attainment_native.MODULE, coupled_prior_attainment_native.MODULE)
            if "reading_conflict" in f:
                from . import coupled_reading_subset_native
                imports = (*imports, coupled_reading_subset_native.MODULE)
        self.lines = lines = SourceLines(budget.limits.bytes)
        self.audits = []
        if include_imports:
            lines.extend([f"import {wire_document_native.MODULE}", f"import {MEAN_RATE}", f"import {SIGNALS}",
                          f"import {TREND_ORIGINALS}", *product_imports([f["ode_traces"]]), f"import {union.MODULE}",
                          *(f"import {m}" for m in imports)])
        lines.extend([f"namespace {NAMESPACE}", "open SciCert.Wire",
                      "set_option maxRecDepth 50000", "set_option maxHeartbeats 18000000",
                      "set_option synthInstance.maxSize 2048"])
        if shared_documents is None:
            self.names = window_history_native.capture(lines, self.audits, NAMESPACE, request, documents, budget)
        else:
            self.names = {p: f"doc{i}" for i, p in enumerate(sorted(documents))}
            originals = [("request", adopted_digest, request), *((self.names[p], p, documents[p]) for p in self.names)]
            for name, pin, raw in originals:
                budget.tick()
                if pin in shared_documents:
                    code, proofs = physical.inverse._document_alias(name, raw, shared_documents[pin])
                else:
                    code, proofs = wire_document_native.render_document(name, raw, source_limit=lines.remaining)
                lines.extend(code)
                self.audits.extend(f"{NAMESPACE}.{proof}" for proof in proofs)
        for ident, suffix, typ in (("originalBytes", "Bytes", "List UInt8"), ("originalValues", "Value", "Value")):
            rows = joint._list(f"({joint._string(p)},{stem}{suffix})" for p, stem in self.names.items())
            lines.append(f"def {ident} : List (String × {typ}) := {rows}")
        inventory = " ".join(strings(ids) for ids in (self.axes, sorted(model["nuisance_constraints"]), self.channels))
        wrapper_id, physical_id, target = map(joint._string, (wrapper, model_id, f["target_id"]))
        recover_world = f"{ORIGINALS}.reconstruct"
        if f["format"] in coupled_history.PLANNED_FORMATS.values():
            recover_world = "SciCert.UQ.CoupledPlannedOriginals.reconstructWorld"
        elif f["format"] in coupled_history.CENSORED_FORMATS.values():
            recover_world = "SciCert.UQ.CoupledCensoredPosterior.reconstructWorld"
        lines.extend(["abbrev Materials := List (String × Value)",
                      "def selectPins (docs : Materials) (pins : List String) : Option Materials :=",
                      "  pins.mapM fun p => do return (p, ← docs.lookup p)",
                      "def recoverWorld (r : Value) (docs : Materials) (name pin : String) := do",
                      f"  let wrapper ← docs.lookup {wrapper_id}", f"  let model ← docs.lookup {physical_id}",
                      "  let law ← docs.lookup pin",
                      f"  let curves ← selectPins docs {strings(sorted(set(curves.values())))}",
                      f"  let readings ← selectPins docs {strings(sorted(set(readings)))}",
                      f"  {recover_world} wrapper model law r curves readings {wrapper_id} {physical_id} pin {target} name {inventory}",
                      "def roster (docs : Materials) : Option Unit := do",
                      f"  let .object fs ← docs.lookup {physical_id} | none",
                      f'  let _ ← Fields.object? {strings(self.laws)} (← Fields.field? fs "worlds")', "  pure ()"])
        self.checked("completeRoster", "roster originalValues = some ()")
        self.chain_claims = self._calibration_chains(curves, documents, posterior_registration)

    def _calibration_chains(self, curves, documents, posterior_registration):
        """Open every chained sensor on the world that supplies its actual dated response."""
        decoded = {pin: decode(documents[pin], self.budget.limits) for pin in sorted(set(curves.values()))}
        chains = calibrated_originals.calibration_chains(curves.values(), decoded.__getitem__, self.budget)
        require(self.finding.get("calibration_chains", {}) == chains, BINDING)
        claims, tables = [], {}
        if not chains:
            return claims
        request = "fit" if posterior_registration else "r"
        fitted_request = [f"  let fit ← {posterior_registration}.setRequest? r"] if posterior_registration else []
        for i, (name, law) in enumerate(self.laws.items()):
            world = f"recoverWorld {request} docs {joint._string(name)} {joint._string(law)}"
            for j, channel in enumerate(self.channels):
                pin = curves[channel]
                if pin not in chains:
                    continue
                self.budget.tick()
                stem = f"sensorChain{i}_{j}"
                sensor = stem + "Source"
                self.lines.extend([
                    f"def {sensor} (r : Value) (docs : Materials) : Option {physical.inverse.ORIGINALS}.Result := do",
                    *fitted_request, f"  let w ← {world}",
                    f"  let c ← w.channels.find? (fun c => c.name == {joint._string(channel)})",
                    "  return c.calibration",
                ])
                names = physical.inverse.emit_chain(self.lines, stem, pin, decoded[pin],
                                                    f"{sensor} requestValue originalValues", self.budget, tables=tables)
                for audit in names:
                    self.audit(audit)
                claims.append((stem + "Original", f"{stem}Claim ({sensor} r docs)"))
        return claims

    def audit(self, name):
        self.lines.append(f"#print axioms {name}")
        self.audits.append(f"{NAMESPACE}.{name}")

    def checked(self, name, claim):
        self.lines.append(f"theorem {name} : {claim} := " + kernel_decision(claim, BINDING))
        self.audit(name)

    def trace(self, i, name, pin):
        f, budget = self.finding, self.budget
        trace = f["ode_traces"][pin]
        states = trace["state_order"]
        require(trace["nuisance_axes"] == self.axes and trace["steps"] == f["steps"]
                and set(states) == set(trace["state_scales"]) and set(trace["channels"]) == set(self.channels), BINDING)
        q = lambda v: polygon._q(v, budget)
        header = [str(f["steps"]), *(q(trace[k]) for k in ("start", "end", "step_size", "weighted_lipschitz")),
                  strings(states), joint._list(q(trace["state_scales"][s]) for s in states)]
        self.checked(f"header{i}", f"checkedWorld{i}.map (fun w => (w.steps,w.start,w.finish,w.h,w.law.growth,"
                     f"w.stateNames,w.stateScales)) = some ({','.join(header)})")
        self.checked(f"horizon{i}", f"checkedWorld{i}.map (fun w => decide ((w.steps : ℚ)*w.h = w.finish-w.start)) = some true")
        self.lines.extend([f"theorem physicalEquation{i} (w : {ORIGINALS}.World {len(self.axes)}) (hw : checkedWorld{i} = some w)",
                           f"    (z : Fin {len(self.axes)} → ℝ) (Y : ℝ → Fin w.states.length → ℝ) :",
                           "    w.law.Physical w.h w.steps z Y ↔ w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y := by",
                           f"  have horizon : (w.steps : ℚ)*w.h = w.finish-w.start := by simpa [hw] using horizon{i}",
                           "  have timeEq : (w.steps : ℝ)*(w.h : ℝ) = ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast horizon",
                           "  rw [← timeEq]", "  exact w.law.physical_iff_equation w.h w.steps z Y w.positiveStep"])
        self.audit(f"physicalEquation{i}")
        self.lines.extend([
            f"theorem uniqueHistory{i} (w : {ORIGINALS}.World {len(self.axes)}) (hw : checkedWorld{i} = some w)",
            f"    (z : Fin {len(self.axes)} → ℝ) : ∃ Y : ℝ → Fin w.states.length → ℝ,",
            "    w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y ∧ ∀ other,",
            "    w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z other →",
            "    Set.EqOn Y other (Set.Icc 0 ((w.finish-w.start : ℚ) : ℝ)) := by",
            f"  exact w.unique_physical_history (by simpa [hw] using horizon{i}) z",
        ])
        self.audit(f"uniqueHistory{i}")
        _dated_signals(self, i)
        if pin not in self.mesh_names:
            stem = f"registeredMesh{i}"
            self.mesh_names[pin] = stem
            self.lines.append(f"def {stem} : List (ℚ × ℚ × ℚ × ℚ × ℚ) := [")
            for step, stage in enumerate(trace["mesh"]):
                values = ",".join(q(stage[k]) for k in
                         ("start", "end", "defect_slope_bound", "scaled_error_start", "scaled_error_end"))
                comma = "," if step + 1 < len(trace["mesh"]) else ""
                self.lines.append(f"  ({values}){comma}")
            self.lines.append("]")
        mesh = self.mesh_names[pin]
        self.checked(f"solverMesh{i}", f"checkedWorld{i}.map (fun w => w.meshTrace) = some {mesh}")
        dissipative = "error_control" in trace
        self.checked(f"errorControl{i}", f"checkedWorld{i}.map (fun w => w.law.dissipative) = "
                     f"some {str(dissipative).lower()}")
        if dissipative and "finite_horizon_error_rule" not in trace:
            require(trace["error_control"] == solver.DISSIPATIVE_ERROR_CONTROL, BINDING)
            _dissipative_bound(self, i, mesh, trace, q)
        row = f.get("histories", f.get("worlds"))[name]
        self.checked(f"flowExact{i}", f"checkedWorld{i}.map (fun w => w.zeroDefect) = some "
                     f"{str(row['euler_path_solves_registered_equations']).lower()}")

        def probe(p):
            require(set(p["affine_coefficients"]) == set(self.axes), BINDING)
            fields = [joint._string(p["state"]), polygon._band(p["age_bounds"], budget), q(p["age_midpoint"]),
                      str(p["midpoint_step"]), *(q(p[k]) for k in ("center_slope", "solver_error", "chronology_error",
                          "reduction_error", "structural_error", "affine_constant")),
                      joint._list(q(p["affine_coefficients"][k]) for k in self.axes)]
            return "⟨" + ",".join(fields) + "⟩"

        self.checked(f"targetProbe{i}", f"checkedWorld{i}.map (fun w => w.probeTrace w.targetProbe) = some "
                     + probe(trace["target"]))
        sensors = joint._list(f"({joint._string(k)},{probe(trace['channels'][k])})" for k in self.channels)
        self.checked(f"sensorProbes{i}", f"checkedWorld{i}.map (fun w => (w.channels.map "
                     f"(fun c => (c.name,w.probeTrace c.probe))).stableSort (fun a b => a.1 ≤ b.1)) = some {sensors}")

        return _registered_dynamics(self, i, trace)

    def finish(self, name, claims):
        """Bind the scientific conclusions to the exact request and original byte collection."""
        witness = "".join(f"apply List.Forall₂.cons ⟨rfl,{v}Valid⟩; " for v in self.names.values())
        all_claims = [("completeRoster", "roster docs = some ()"), *self.chain_claims, *claims]
        body = " ∧\n    ".join(term for _, term in all_claims)
        self.lines.extend(["def documentsMatch := List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) =>",
                           "  b.1 = v.1 ∧ Grammar.ByteDocument b.2 v.2)",
                           f"theorem {name} : ∃ r docs, Grammar.ByteDocument requestBytes r ∧",
                           f"    documentsMatch originalBytes docs ∧ {body} := by",
                           "  refine ⟨requestValue,originalValues,requestValid,?_,?_⟩",
                           f"  · {witness}exact List.Forall₂.nil",
                           "  · exact ⟨" + ",".join(n for n, _ in all_claims) + "⟩"])
        self.audit(name)
        self.lines.append(f"end {NAMESPACE}")


class Source(_Study):
    def __init__(self, selected, request, adopted_digest, attachments, budget, *, posterior=False, imports=(),
                 posterior_registration=None):
        profile = "coupled_history_posterior" if posterior else "coupled_history_set"
        require(selected.category == "inference" and selected.profile == "measurement_inference." + profile, BINDING)
        super().__init__(selected.value, request, adopted_digest, attachments, budget, posterior=posterior, imports=imports,
                         posterior_registration=posterior_registration)


def _registered_dynamics(src, i, trace):
    states = trace["state_order"]
    trending = "forcing_trend_model" in trace
    product = "interaction_model" in trace
    nonexpansive = "finite_horizon_error_rule" in trace
    require(nonexpansive == ("target_state_time_mean" in trace) ==
            (trace.get("error_control") == solver.NONEXPANSIVE_ERROR_CONTROL), BINDING)
    require(not (trending and product) and (trending or product) == ("physical_state_order" in trace)
            and product == ("interaction_drivers" in trace) and product == ("mean_driver_product" in trace), BINDING)
    names = trace.get("physical_state_order", states)
    inventory = strings(names)
    if trending or product:
        require("error_control" not in trace and names == sorted(set(names)), BINDING)
    if product:
        drivers = trace["interaction_drivers"]
        require(trace["interaction_model"] == solver.INTERACTION_MODEL and states == [*names, solver.PRODUCT_STATE]
                and type(drivers) is list and len(drivers) == 2 and drivers[0] != drivers[1]
                and all(name in names for name in drivers), BINDING)
        registration = f"registeredProduct{i}"
        src.checked(registration, f"checkedWorld{i}.bind {PRODUCT_ORIGINALS}.metadata = "
                    f"some ({inventory},{strings(drivers)})")
        module, proof = PRODUCT_ORIGINALS, f"productWorld{i}"
        predicate = f"{module}.Certified {inventory} {strings(drivers)}"
    else:
        schema = solver.DISSIPATIVE_FORMAT if "error_control" in trace else solver.FORMAT
        if nonexpansive:
            schema = solver.NONEXPANSIVE_FORMAT
        if trending:
            require(trace["forcing_trend_model"] == solver.FORCING_TREND_MODEL
                    and states == [*names, *("@forcing/" + name for name in names)], BINDING)
            schema = solver.TREND_FORMAT
        registration = f"registeredDynamics{i}"
        src.checked(registration, f"checkedWorld{i}.map (fun w => (w.dynamicsFormat,w.originalStateNames)) = "
                    f"some ({joint._string(schema)},{inventory})")
        if nonexpansive:
            return _nonexpansive_horizon(src, i, trace)
        if not trending:
            return None
        module, proof = TREND_ORIGINALS, f"trendWorld{i}"
        predicate = f"{module}.Certified {inventory}"
    src.checked(f"physicalProbes{i}", f"checkedWorld{i}.map {module}.probesOK = some true")
    src.lines.extend([f"theorem {proof} : {predicate} checkedWorld{i} :=",
                      f"  {module}.certify {registration} horizon{i} physicalProbes{i}"])
    src.audit(proof)
    if product:
        return _mean_driver_product(src, i, trace["mean_driver_product"], proof, predicate)
    return proof, predicate


def _mean_driver_product(src, i, report, original, predicate):
    require(set(report) == {"affine_constant", "affine_coefficients", "solver_error"}
            and set(report["affine_coefficients"]) == set(src.axes), BINDING)
    q = lambda v: polygon._q(v, src.budget)
    coefficients = joint._list(q(report["affine_coefficients"][axis]) for axis in src.axes)
    center, radius = f"meanProductCenter{i}", f"meanProductRadius{i}"
    src.lines.extend([f"def {center} : {FORM} := ⟨{q(report['affine_constant'])},{coefficients}⟩",
                      f"def {radius} : ℚ := {q(report['solver_error'])}"])
    src.checked(f"meanProductFromMesh{i}", f"checkedWorld{i}.bind {PRODUCT_MEAN}.mean? = some ({center},{radius})")
    combined, proof = f"originalProductClaims{i}", f"originalProductAndMean{i}"
    src.lines.extend([
        f"def {combined} (w : Option ({ORIGINALS}.World {len(src.axes)})) : Prop :=",
        f"  {predicate} w ∧ {PRODUCT_MEAN}.Certified {center} {radius} w",
        f"theorem {proof} : {combined} checkedWorld{i} :=",
        f"  ⟨{original}, {PRODUCT_MEAN}.certify {original} horizon{i} meanProductFromMesh{i}⟩",
    ])
    src.audit(proof)
    return proof, combined


def _dated_signals(src, i):
    n = len(src.axes)
    name = f"originalDatedSignal{i}"
    signal = f"{ORIGINALS}.signal p z (w.law.trajectory z) (offset z)"
    src.lines.extend([
        f"theorem {name} (w : {ORIGINALS}.World {n}) (_hw : checkedWorld{i} = some w)",
        "    (p : SciCert.UQ.CoupledHistoryFlow.Probe w.law w.box w.start w.h w.steps)",
        f"    (offset : (Fin {n} → ℝ) → ℝ) (measured : Measurable offset) :",
        f"    Measurable (fun z => {signal}) ∧",
        f"    ∀ z, {feasibility.MODULE}.Fits {n} w.prior z → |offset z| ≤ (p.structural : ℝ) →",
        f"      |{signal} - {projection.MODULE}.value {n} p.response.base p.response.coefficients z| ≤",
        "        (p.response.radius : ℝ) := by",
        f"  refine ⟨{ORIGINALS}.canonical_signal_measurable p offset measured, ?_⟩",
        "  intro z hz bound",
        f"  exact {ORIGINALS}.canonical_signal_enclosed p z (w.in_box z hz) (offset z) bound",
    ])
    src.audit(name)


def _affine_form(src, row, q):
    require(type(row) is dict and "affine_constant" in row and "solver_error" in row and
            type(row.get("affine_coefficients")) is dict and set(row["affine_coefficients"]) == set(src.axes), BINDING)
    terms = joint._list(q(row["affine_coefficients"][axis]) for axis in src.axes)
    return f"⟨{q(row['affine_constant'])},{terms}⟩"


def _rates(src, trace, q):
    rates = trace["mean_net_rates"]
    require(type(rates) is dict and set(rates) == set(trace["state_order"]), BINDING)
    rows = []
    for state in trace["state_order"]:
        row = rates[state]
        form = _affine_form(src, row, q)
        rows.append(f"({joint._string(state)},{form},{q(row['solver_error'])})")
    return joint._list(rows)


def _nonexpansive_horizon(src, i, trace):
    """Bind the cap, state mean and all state rates to one original flow and its registered mesh."""
    q = lambda v: polygon._q(v, src.budget)
    rule = trace["finite_horizon_error_rule"]
    target = trace["target_state_time_mean"]
    require(rule in ("integrated-defect-sum/v1", "positive-margin-defect-cap/v1") and
            type(target) is dict and set(target) == {"state", "affine_constant", "affine_coefficients", "solver_error"}
            and target["state"] == trace["target"]["state"], BINDING)
    values = [joint._string(rule), *(q(trace[k]) for k in
              ("weighted_dissipation_margin", "maximum_defect_slope_bound", "uniform_scaled_error_bound")),
              joint._string(target["state"]), _affine_form(src, target, q), q(target["solver_error"]), _rates(src, trace, q)]
    report, predicate, proof = f"nonexpansiveReport{i}", f"nonexpansiveClaim{i}", f"originalNonexpansive{i}"
    src.lines.append(f"def {report} : {NONEXPANSIVE}.Report := ⟨" + ",".join(values) + "⟩")
    src.checked(f"nonexpansiveRegistration{i}", f"checkedWorld{i}.map (fun w => (w.dynamicsFormat,w.law.dissipative)) = "
                f"some ({joint._string(solver.NONEXPANSIVE_FORMAT)},true)")
    src.checked(f"nonexpansiveData{i}", f"checkedWorld{i}.map {NONEXPANSIVE}.compute = some {report}")
    src.lines.extend([f"def {predicate} (world : Option ({ORIGINALS}.World {len(src.axes)})) : Prop :=",
                      f"  {NONEXPANSIVE}.Certified {report} world",
                      f"theorem {proof} : {predicate} checkedWorld{i} :=",
                      f"  {NONEXPANSIVE}.certify nonexpansiveRegistration{i} horizon{i} nonexpansiveData{i}"])
    src.audit(proof)
    return proof, predicate


def _dissipative_bound(src, i, mesh, trace, q):
    """Attach the published uniform error to every time of the original initial-value problem."""
    margin, peak, cap, step = (q(trace[k]) for k in ("weighted_dissipation_margin", "maximum_defect_slope_bound",
                                                     "uniform_scaled_error_bound", "step_size"))
    src.checked(f"damping{i}", f"checkedWorld{i}.map (fun w => (w.h,w.law.margin)) = some ({step},{margin})")
    src.checked(f"peakDefect{i}", f"{ORIGINALS}.meshPeakDefect {mesh} = {peak}")
    src.checked(f"uniformRadius{i}", f"0 < ({margin} : ℚ) ∧ ({step} : ℚ)*{peak}/{margin} = {cap}")
    n = len(src.axes)
    src.lines.extend([
        f"theorem dampingFromOriginal{i} (w : {ORIGINALS}.World {n}) (hw : checkedWorld{i} = some w) :",
        f"    w.law.dissipative = true ∧ 0 < w.law.margin ∧ w.h * {ORIGINALS}.meshPeakDefect w.mesh / w.law.margin = {cap} := by",
        f"  have params : w.h = {step} ∧ w.law.margin = {margin} := by simpa [hw] using damping{i}",
        f"  have shape : w.meshTrace = {mesh} := by simpa [hw] using solverMesh{i}",
        f"  have peak : {ORIGINALS}.meshPeakDefect w.mesh = {peak} := by",
        f"    rw [← w.meshTrace_eq, shape, peakDefect{i}]",
        f"  refine ⟨by simpa [hw] using errorControl{i}, ?_, ?_⟩",
        f"  · rw [params.2]; exact uniformRadius{i}.1",
        f"  · rw [peak, params.1, params.2]; exact uniformRadius{i}.2",
    ])
    src.audit(f"dampingFromOriginal{i}")
    world = f"(w : {ORIGINALS}.World {n}) (hw : checkedWorld{i} = some w)"
    assignment = f"    (z : Fin {n} → ℝ) (hz : {feasibility.MODULE}.Fits {n} w.prior z)"
    equation = "    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y)"
    src.lines.extend([
        f"theorem originalTrajectoryError{i} {world}", assignment, equation,
        "    (t : ℝ) (ht : t ∈ Set.Icc 0 ((w.finish-w.start : ℚ) : ℝ)) (j : Fin w.states.length) :",
        f"    |Y t j - w.law.interpolant w.h z w.steps t j| ≤ (w.law.scale j : ℝ) * (({cap} : ℚ) : ℝ) := by",
        f"  obtain ⟨mode, positive, radius⟩ := dampingFromOriginal{i} w hw",
        f"  have horizon : (w.steps : ℚ)*w.h = w.finish-w.start := by simpa [hw] using horizon{i}",
        "  have elapsed : (w.steps : ℝ) * w.h = ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast horizon",
        f"  have estimate := w.dissipative_horizon_bound mode positive z hz Y ((physicalEquation{i} w hw z Y).mpr sol)",
        "    t (by rwa [elapsed]) j",
        "  rwa [radius] at estimate",
    ])
    src.audit(f"originalTrajectoryError{i}")
    src.lines.append(f"def publishedRates{i} : List (String × {FORM} × ℚ) := {_rates(src, trace, q)}")
    src.checked(f"rates{i}", f"checkedWorld{i}.map (fun w => w.meanNetRates {cap}) = some publishedRates{i}")
    src.lines.extend([
        f"theorem originalMeanRates{i} {world}", assignment, equation,
        f"    (name : String) (response : {FORM}) (error : ℚ) (mem : (name,response,error) ∈ publishedRates{i}) :",
        "    ∃ j : Fin w.states.length, (w.states.get j).name = name ∧",
        "    |(∫ t in (0:ℝ)..((w.finish-w.start : ℚ) : ℝ), w.law.physicalRhs z Y j t) /",
        "      ((w.finish-w.start : ℚ) : ℝ) - response.value z| ≤ (error : ℝ) := by",
        f"  obtain ⟨mode, positive, radius⟩ := dampingFromOriginal{i} w hw",
        f"  have table : w.meanNetRates {cap} = publishedRates{i} := by simpa [hw] using rates{i}",
        f"  exact w.mean_net_rate_bound {cap} mode positive (by simpa [hw] using horizon{i}) radius z hz Y sol",
        "    (by rw [table]; exact mem)",
    ])
    src.audit(f"originalMeanRates{i}")


def _coverage(src, i, j, channel, raw, row):
    lines, budget = src.lines, src.budget
    sensor = row["channels"][channel]
    tree, ck = f"sensorTree{i}_{j}", f"sensorCheck{i}_{j}"
    extent, domain, age, reading = (polygon._band(sensor[k], budget) for k in
                                    ("prior_input_enclosure", "calibration_domain", "reading_age_bounds", "reading_bounds"))
    n = len(src.axes)
    evaluated = f"{physical.TREE}.check {n} w.prior c.response.base c.response.coefficients c.response.radius [] {tree}"
    lines.extend([f'def {tree} : {physical.TREE}.Tree := {physical._leaf(raw["channels"][channel]["prior_projection"], budget)}',
                  f"def {ck} := do", f"  let w ← checkedWorld{i}", f"  let c ← w.channels[{j}]?",
                  f"  return ({physical.ORIGINALS}.curveDomain? c.calibration.knots,{evaluated})"])
    src.checked(f"domain{i}_{j}", f"{ck} = some (some {domain},some [{extent}])")
    bands, preimage = (physical._bands(sensor[k], budget) for k in ("nominal_input_bands", "calibration_preimage"))
    amount = polygon._q(sensor["calibration_output_discrepancy"], budget)
    src.checked(f"reading{i}_{j}", f"(checkedWorld{i}.bind fun w => w.channels[{j}]?.map "
                "(fun c => (c.name,c.sensor.bands,c.calibration.components,c.calibration.ageBand,c.calibration.readingBand,"
                f"c.calibration.discrepancy))) = some ({joint._string(channel)},{bands},{preimage},{age},{reading},{amount})")
    label = f"physicalCoverage{i}_{j}"
    arguments = [
        f"(w : {ORIGINALS}.World {n}) (hw : checkedWorld{i} = some w)",
        f"    (c : {ORIGINALS}.Channel w.law w.box w.start w.h w.steps) (hc : w.channels[{j}]? = some c)",
        f"    (z : Fin {n} → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (hz : {feasibility.MODULE}.Fits {n} w.prior z)",
        "    (flow : w.law.Physical w.h w.steps z Y) (d : ℝ) (hd : |d| ≤ (c.probe.structural : ℝ)) :",
    ]
    signal = f"({ORIGINALS}.signal c.probe z Y d)"
    lines.extend([f"theorem {label}", *arguments,
                  f"    ∃ s ∈ c.calibration.segments, {physical.inverse.CALIBRATION}.inside (s.x0,s.x1) {signal} := by",
                  f"  have eq : ({physical.ORIGINALS}.curveDomain? c.calibration.knots,{evaluated}) = "
                  f"(some {domain},some [{extent}]) := by simpa [{ck},hw,hc] using domain{i}_{j}",
                  f"  exact w.channel_covered c {tree} {extent} {domain} (congrArg Prod.snd eq) (congrArg Prod.fst eq) "
                  "(by decide +kernel) (by decide +kernel) z Y hz flow d hd"])
    src.audit(label)
    reading = f"originalSensorResponse{i}_{j}"
    lines.extend([f"theorem {reading}", *arguments,
                  f"    (∃ y : ℝ, c.calibration.originalGraph {signal} y) ∧",
                  f"    ({projection.MODULE}.covers {signal} c.calibration.components ↔ ∃ y : ℝ,",
                  f"      c.calibration.originalGraph {signal} y ∧ ∃ v : ℝ,",
                  f"      {physical.inverse.CALIBRATION}.inside c.calibration.readingBand v ∧",
                  "      |v - y| ≤ (c.calibration.discrepancy : ℝ)) := by",
                  f"  obtain ⟨s, hs, hd'⟩ := {label} w hw c hc z Y hz flow d hd",
                  f"  exact ⟨⟨s.value {signal}, (c.calibration.graph_iff_original _ _).mp ⟨s, hs, hd', rfl⟩⟩,",
                  f"    {physical.inverse.ORIGINALS}.components_original_reading_iff c.calibration _⟩"])
    src.audit(reading)


def _world(src, i, name, pin):
    lines, budget = src.lines, src.budget
    prior, target, channels, raw, observations, curves = src.raw[pin]
    row = src.finding["worlds"][name]
    attainable = row["euler_path_solves_registered_equations"]
    replay = calibrated_proxy_history._report_world(raw, tuple(prior), src.axes, target, channels, observations,
                                                    curves, budget, attainable=attainable)
    require(row == {"dynamics": pin, "euler_path_solves_registered_equations": attainable, **replay}, BINDING)
    exact = row["result_kind"] == "exact-attainable-set"
    lines.append(f"def checkedWorld{i} := recoverWorld requestValue originalValues {joint._string(name)} {joint._string(pin)}")
    dynamics = src.trace(i, name, pin)
    src.checked(f"worldKind{i}", f"checkedWorld{i}.map (fun w => w.exact) = some {str(exact).lower()}")
    ordered = sorted(channels, key=lambda k: (len(raw["channels"][k]["nominal_bands"]), k))
    for j, channel in enumerate(ordered):
        _coverage(src, i, j, channel, raw, row)
    for fit in (False, True):
        phase, flag = ("fit", "true") if fit else ("prior", "false")
        key = ("identified_target_intervals" if fit else "prior_target_intervals") if exact else (
               "target_enclosure_intervals" if fit else "prior_target_enclosure_intervals")
        tree = physical._tree(lines, i, tuple(prior), raw, ordered, budget) if fit else physical._leaf(raw["prior_projection"], budget)
        cert, bands = f"{phase}Tree{i}", f"{phase}Set{i}"
        check, pred = f"{phase}Checked{i}", f"physical{phase.title()}{i}"
        lines.extend([f"def {cert} : {physical.TREE}.Tree := {tree}",
                      f"def {bands} : List (ℚ × ℚ) := {physical._bands(row[key], budget)}",
                      f"def {check} := checkedWorld{i}.bind fun w => w.project {flag} {cert}"])
        src.checked(f"{phase}Certificate{i}", f"{check} = some {bands}")
        rel = "↔" if exact else "→"
        lines.extend([f"def {pred} (y : ℝ) : Prop := ∃ w, checkedWorld{i} = some w ∧ w.realizable {flag} y",
                      f"theorem {phase}Range{i} (y : ℝ) : {pred} y {rel} {projection.MODULE}.covers y {bands} := by",
                      f"  have hp := {phase}Certificate{i}", f"  cases hw : checkedWorld{i} with",
                      f"  | none => simp [{check}, hw] at hp", "  | some w =>",
                      f"    have ok : w.project {flag} {cert} = some {bands} := by simpa [{check},hw] using hp"])
        if exact:
            lines.append(f"    have ex : w.exact = true := by simpa [hw] using worldKind{i}")
        method = f"w.exact_range {flag} {cert} {bands} ok ex y" if exact else f"w.enclosed {flag} {cert} {bands} ok y"
        lines.append(f"    simpa [{pred},hw] using ({method})")
        src.audit(f"{phase}Range{i}")
    claims = conflict.render(src, i, name, pin, raw, row)
    predicate = f"originalWorldReadings{i}"
    label = f"sharedReadingRealization{i}"
    lines.extend([
        f"def {predicate} (r : Value) (docs : Materials) : Prop :=",
        f"  ∀ w : {ORIGINALS}.World {len(src.axes)}, recoverWorld r docs {joint._string(name)} {joint._string(pin)} = some w →",
        "  ∀ (conditioned : Bool) (y : ℝ), w.realizable conditioned y ↔ ∃ z Y,",
        f"    {feasibility.MODULE}.Fits {len(src.axes)} w.prior z ∧ w.law.Physical w.h w.steps z Y ∧",
        "    (conditioned = true → ∀ c ∈ w.channels, c.originalCompatible z Y) ∧",
        f"    ∃ d : ℝ, |d| ≤ (w.targetProbe.structural : ℝ) ∧ y = {ORIGINALS}.signal w.targetProbe z Y d",
        f"theorem {label} : {predicate} requestValue originalValues := by",
        "  intro w _ conditioned y", "  exact w.realizable_iff_original conditioned y",
    ])
    src.audit(label)
    claims.append((label, f"{predicate} r docs"))
    if dynamics:
        proof, predicate = dynamics
        claims.append((proof, f"{predicate} (recoverWorld r docs {joint._string(name)} {joint._string(pin)})"))
    return {"world_id": name, "index": i, "exact": exact, "claims": claims}


def render_study(selected, request, adopted_digest, attachments, budget, *, decision=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_history_set", BINDING)
    return (*render_value(selected.value, request, adopted_digest, attachments, budget, decision=decision),
            selected.module_lock_sha256)


def render_value(value, request, adopted_digest, attachments, budget, *, decision=None, include_imports=True,
                 shared_documents=None, evaluated=None):
    """Render an original coupled-set request, including one derived from an alternatives protocol."""
    imports = (conflict.MODULE,)
    if decision is not None:
        from . import coupled_reading_decision_native as grading
        require(type(decision) is tuple and len(decision) == 2 and type(decision[0]) is bytes
                and type(decision[1]) is dict, "READING_DECISION_SOURCE_BINDING")
        imports += (grading.MODULE,)
    src = _Study(value, request, adopted_digest, attachments, budget, imports=imports, include_imports=include_imports,
                 shared_documents=shared_documents, evaluated=evaluated)
    specs = [_world(src, i, name, pin) for i, (name, pin) in enumerate(src.laws.items())]
    union.render(src.lines, src.audits, specs, src.finding, budget, namespace=NAMESPACE)
    preds = joint._list(f"(fun y : ℝ => ∃ w, recoverWorld r docs {joint._string(name)} {joint._string(pin)} = some w ∧ "
                        "w.realizable conditioned y)" for name, pin in src.laws.items())
    src.lines.append(f"def physicalSet (r : Value) (docs : Materials) (conditioned : Bool) := {union.MODULE}.anyPhysical {preds}")
    exact = all(s["exact"] for s in specs)
    claims = [claim for spec in specs for claim in spec["claims"]]
    for phase, flag in (("prior", "false"), ("fit", "true")):
        rel = "↔" if exact else "→"
        stmt = f"∀ y, physicalSet r docs {flag} y {rel} {projection.MODULE}.covers y {phase}Published"
        link = f"{phase}Original"
        src.lines.extend([f"theorem {link} : {stmt.replace('r docs', 'requestValue originalValues')} := by",
                          f"  intro y", f"  have h : {union.MODULE}.possible {phase}Worlds y ↔ "
                          f"physicalSet requestValue originalValues {flag} y := {union.MODULE}.possible_iff {phase}Worlds y",
                          f"  exact " + (f"h.symm.trans ({phase}Projection y)" if exact else f"fun hy => {phase}Projection y (h.mpr hy)")])
        src.audit(link)
        claims.append((link, "(" + stmt + ")"))
    if src.finding["format"] == coupled_history.SET_BOUNDS_RESULT:
        from . import coupled_attainment_native as attainment, coupled_prior_attainment_native as prior_attainment
        src.lines.extend(["def setRequestFormat (r : Value) : Option Value := do",
                          "  let .object fs := r | none", '  Fields.field? fs "format"'])
        literal = f"some (.string {joint._string(coupled_history.SET_BOUNDS_REQUEST)})"
        src.checked("attainmentRequestFormat", f"setRequestFormat requestValue = {literal}")
        claims.append(("attainmentRequestFormat", f"setRequestFormat r = {literal}"))
        claims.extend(attainment.render(src, specs))
        claims.extend(prior_attainment.render(src, specs))
        if "reading_conflict" in src.finding:
            from . import coupled_reading_subset_native
            claims.extend(coupled_reading_subset_native.emit(src, decode(request, budget.limits)))
    if decision is not None:
        require(src.finding["format"] == coupled_history.SET_BOUNDS_RESULT and "reading_conflict" in src.finding,
                "READING_DECISION_SOURCE_BINDING")
        claims.extend(grading.emit(src, *decision))
    src.finish("originalCoupledHistory", claims)
    return src.lines.source(), src.audits, src.finding


HELPERS = (wire_document_native, evidence, measurement_inference, calibrated_originals, coupled_history, solver,
           affine_forward, calibrated_proxy_history, calibrated_history_projection, physical, window_history_native,
           physical.affine_worlds, physical.affine_projection, physical.affine_feasibility, physical.continuous_forward,
           physical.proxy_calibration, physical.finite_world_measurements, physical.forward_worlds, physical.closed_intervals,
           joint, union, feasibility, projection, polygon, physical.inverse, physical.inverse.measures, conflict, coupled_history_conflicts)


# Each extra source-equation claim covers only the laws reconstructed with that model.
DYNAMICS_CLAIMS = (("forcing_trend_model", "original_time_varying_forcing"),
                   ("interaction_model", "original_bilinear_interaction"),
                   ("mean_driver_product", "original_mean_driver_product"),
                   ("finite_horizon_error_rule", "original_nonexpansive_horizon"))


def product_imports(archive_traces):
    if any("interaction_model" in trace for traces in archive_traces for trace in traces.values()):
        return [f"import {PRODUCT_MEAN}"]
    return []


def with_product_proofs(modules, methods, claims):
    if "original_bilinear_interaction_kernel_checked" not in claims:
        return modules, methods
    return ([*modules, PRODUCT_ORIGINALS, PRODUCT_MEAN], [*methods, PRODUCT_ORIGINALS + ".certify", PRODUCT_MEAN + ".certify"])


def dynamics_receipt(traces):
    receipt = {}
    for marker, claim in DYNAMICS_CLAIMS:
        laws = sorted(pin for pin, trace in traces.items() if marker in trace)
        if laws:
            receipt.update({claim + "_kernel_checked": True, claim + "_laws": laws})
    return receipt


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     decision=None):
    modules, methods, helpers = MODULES, METHODS, HELPERS
    bounds_receipt = {}
    receipt_format = "scicert-native-coupled-history-set/1"
    if finding["format"] == coupled_history.SET_BOUNDS_RESULT:
        from . import coupled_attainment_native as attainment, coupled_prior_attainment_native as prior_attainment
        modules = [*modules, *attainment.MODULES, *prior_attainment.MODULES]
        methods = [*methods, *attainment.METHODS, *prior_attainment.METHODS]
        helpers = (*helpers, coupled_history_attainment, attainment, prior_attainment)
        receipt_format = "scicert-native-coupled-history-set/2"
        bounds_receipt = {"prior_target_bounds_kernel_checked": True, "conditioned_target_bounds_kernel_checked": True,
                          "complete_world_ranges_kernel_checked": coupled_history_attainment.complete_ranges(finding),
                          "physical_fit_witnesses_kernel_checked": True,
                          "conditioned_target_exact_kernel_checked": finding["conditioned_target"]["exact"]}
    if "reading_conflict" in finding:
        from scicert.evidence import reading_conflict
        from . import coupled_reading_subset_native as subset
        modules = [*modules, subset.MODULE]
        methods = [*methods, *subset.METHODS]
        helpers = (*helpers, reading_conflict, subset)
        bounds_receipt["original_reading_subset_conflict_kernel_checked"] = True
    if decision is not None:
        from . import coupled_reading_decision_native as grading
        from scicert.policy import reading_conflict_decisions
        require("reading_conflict" in finding and f"{NAMESPACE}.originalReadingDecision" in audits,
                "READING_DECISION_SOURCE_BINDING")
        task_bytes, arms = decision
        modules = [*modules, grading.MODULE]
        methods = [*methods, *grading.METHODS]
        helpers = (*helpers, grading, reading_conflict_decisions)
        status = "UNASSESSABLE" if finding["reading_conflict"]["status"] == "unresolved" else "SCORED"
        bounds_receipt.update(original_reading_conflict_decision_utilities_kernel_checked=True,
                              decision_assessment_status=status, decision_task_sha256=raw_digest(task_bytes),
                              decision_assessment_sha256=raw_digest(canonical(arms, budget.limits)))
    dynamics = dynamics_receipt(finding["ode_traces"])
    chain_claims = physical.inverse.chain_receipt(finding, audits, namespace=NAMESPACE)
    if "original_nonexpansive_horizon_kernel_checked" in dynamics:
        audited = set(audits)
        for i, (_, row) in enumerate(sorted(finding["worlds"].items())):
            if "finite_horizon_error_rule" in finding["ode_traces"][row["dynamics"]]:
                require(f"{NAMESPACE}.originalNonexpansive{i}" in audited, BINDING)
    modules, methods = with_product_proofs(modules, methods, dynamics)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)], source_limit=budget.limits.bytes)
    exact = (bounds_receipt["complete_world_ranges_kernel_checked"] if bounds_receipt else
             finding["result_kind"] == "exact-attainable-set")
    return {"format": receipt_format, **bounds_receipt, "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding, "native": native,
            "original_ode_mesh_and_probe_errors_kernel_checked": True, "original_sensor_fit_kernel_checked": True,
            **dynamics, **chain_claims,
            "individual_and_joint_fit_diagnostics_kernel_checked": True,
            "prior_calibration_domain_coverage_kernel_checked": True, "original_target_projection_kernel_checked": True,
            "exact_attainment_kernel_checked": exact, "prior_target_set_kernel_checked": exact,
            "identified_target_set_kernel_checked": exact, "target_enclosure_kernel_checked": not exact,
            "digest_computation": "host SHA-256", "source_binding": "host scientific language admission",
            "empirical_qualification_established": False, "causal_identification_established": False}
