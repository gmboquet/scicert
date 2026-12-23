"""Bind calibrated coupled-flow posterior diagnostics to the original dated study."""
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_stratigraphic_native as field
from . import joint_identification_native as joint


ORIGINALS = "SciCert.UQ.StratigraphicPosteriorOriginals"
REPORTS = "SciCert.UQ.StratigraphicPosteriorReports"
BOUNDS = "SciCert.UQ.CalibratedPosteriorBounds"
BINDING = "COUPLED_STRATIGRAPHIC_POSTERIOR_NATIVE_BINDING"
DIRECTIONS = (("first-before-second", ".before"), ("second-before-first", ".after"), ("equal", ".tie"))


def _bool(value):
    require(type(value) is bool, BINDING)
    return "true" if value else "false"


def _pair(row, left, right, budget):
    return f"({polygon._q(row[left], budget)},{polygon._q(row[right], budget)})"


def _archive_records(finding, budget):
    archives, splits = [], []
    for name, a in sorted(finding["archives"].items()):
        reports, traces = a["world_reports"], a["ode_traces"]
        laws = {w: v["dynamics"] for w, v in reports.items()}
        require(set(laws.values()) == set(traces) == set(a["simulation_laws"]), BINDING)
        sensors = sorted(a["calibrations"])
        archives.append(field.ArchiveTraces(name, a["nuisance_axes"], sensors, laws, finding["steps"], traces))
        worlds = []
        for world, record in sorted(reports.items()):
            trace = traces[laws[world]]
            target = _pair(record, "target_solver_error", "target_chronology_error", budget)
            require(set(record["channels"]) == set(sensors) and
                    record["target_solver_error"] == trace["target"]["solver_error"] and
                    record["target_chronology_error"] == trace["target"]["chronology_error"], BINDING)
            inputs = []
            for channel, data in sorted(record["channels"].items()):
                require(data["calibration"] == a["calibrations"][channel]
                        and data["physical_input_solver_error"] == trace["channels"][channel]["solver_error"]
                        and data["physical_input_chronology_error"] == trace["channels"][channel]["chronology_error"],
                        BINDING)
                pair = _pair(data, "physical_input_solver_error", "physical_input_chronology_error", budget)
                inputs.append(f"({joint._string(channel)},{pair})")
            zero = _bool(record["euler_path_solves_registered_equations"])
            worlds.append(f"({joint._string(world)},({zero},{target},{joint._list(inputs)}))")
        splits.append(f"({joint._string(name)},{joint._list(worlds)})")
    return archives, joint._list(splits)


def _world_phase(record, heldout, ordered, budget):
    prefix = "heldout_" if heldout else ""
    masses = []
    if ordered:
        pieces = record[prefix + "temporal_order_masses"]
        complements = record[prefix + "temporal_order_complement_masses"]
        require(set(pieces) == set(complements) == {label for label, _ in DIRECTIONS}, BINDING)
        masses = [f"({polygon._band(pieces[label],budget)},{polygon._band(complements[label],budget)})"
                  for label, _ in DIRECTIONS]
    else:
        require(prefix + "temporal_order_masses" not in record and prefix + "temporal_order_complement_masses" not in record,
                BINDING)
    outputs = []
    for name, sensor in sorted(record["channels"].items()):
        radii = sensor[prefix + "on_dated_support"]
        if not radii:
            continue
        errors = [polygon._q(radii[k], budget) for k in
                  ("max_abs_slope", "reduction_error", "structural_error", "calibration_discrepancy")]
        split = _pair(radii, "solver_error", "chronology_error", budget)
        outputs.append(f"({joint._string(name)},(⟨{','.join(errors)}⟩,{split}))")
    fields = [polygon._band(record[prefix + k], budget) for k in ("evidence", "event_mass", "complement_mass")]
    fields += [joint._list(masses), joint._list(outputs), _bool(record[prefix + "effective_sensor_and_target_radii_zero"])]
    return "⟨" + ",".join(fields) + "⟩"


def _phase(lines, finding, heldout, budget):
    label = "followup" if heldout else "fitted"
    phase = finding["heldout_validation"] if heldout else finding
    ordered = "temporal_order" in finding
    require(("temporal_order" in phase) == ordered, BINDING)
    follow = _bool(heldout)
    archives = []
    for archive, data in sorted(finding["archives"].items()):
        worlds = [f"({joint._string(w)},{_world_phase(r,heldout,ordered,budget)})"
                  for w, r in sorted(data["world_reports"].items())]
        archives.append(f"({joint._string(archive)},{joint._list(worlds)})")
    published = label + "CoupledWorlds"
    lines.append(f"def {published} : List (String × List (String × CoupledPhase)) := {joint._list(archives)}")
    result = [(label + "OriginalWorldMassesAndErrors", f"recovered.bind (fun s => coupledPhases s {follow}) = some {published}")]
    zero_radii = phase["effective_sensor_and_target_radii_zero"]
    result.append((label + "EffectiveRadii", f"recovered.bind (fun s => (s.phaseIntegrals {follow}).map "
                   f"(fun rows => rows.all (fun r => r.2.exact))) = some {_bool(zero_radii)}"))
    all_flows = all(r["euler_path_solves_registered_equations"]
                    for archive in finding["archives"].values() for r in archive["world_reports"].values())
    result.append((label + "EffectivePhysicalExactness", f"recovered.bind (fun s => s.phaseExact {follow}) = "
                   f"some {_bool(all_flows and zero_radii)}"))
    if not heldout:
        method = "exact-rational-polygon-integrals/v1" if zero_radii else "rational-polygon-integrals-of-triangular-envelopes/v1"
        require(finding["integration_method"] == method and finding["solver_method"] == coupled_history.METHOD, BINDING)

    def enclosure(suffix, direction, value):
        interval = polygon._optional(value, lambda band: polygon._band(band, budget))
        result.append((label + suffix, f"recovered.bind (fun s => ({label}Report s).map "
                       f"({REPORTS}.enclosure {direction})) = some ({interval} : Option (ℚ × ℚ))"))

    enclosure("EventProbabilityAcrossPriors", "none", phase["target_event_probability_over_priors"])
    if ordered:
        hulls = phase["temporal_order_probabilities_over_priors"]
        require(hulls is None or set(hulls) == {leg for leg, _ in DIRECTIONS}, BINDING)
        for leg, direction in DIRECTIONS:
            enclosure(direction[1:].capitalize() + "ProbabilityAcrossPriors", f"(some {direction})",
                      None if hulls is None else hulls[leg])
        order = phase["temporal_order"]
        relation = polygon._optional(order["almost_sure_relation"], joint._string)
        established = _bool(order["direction_established"])
        result.append((label + "OrderRelation", f"recovered.bind (fun s => ({label}Report s).map "
                       f"(fun rs => let rel := {REPORTS}.relation rs; (rel,rel == some \"first-before-second\" || "
                       f"rel == some \"second-before-first\"))) = some ({relation},{established})"))
    else:
        require("temporal_order_probabilities_over_priors" not in phase, BINDING)
    return result


def emit(lines, audits, finding, budget, flow_study, namespace):
    """Return arithmetic obligations and the original flow claims already proved on the decoded worlds."""
    archives, published = _archive_records(finding, budget)
    sources = field.emit_traces(lines, audits, archives, budget, study=flow_study, byte_study=flow_study,
                                namespace=namespace)
    lines.extend([
        "abbrev CoupledBand := ℚ × ℚ",
        f"def publishedFlowSplits : List (String × List (String × (Bool × {ORIGINALS}.Split))) := {published}",
        f"def flowSplits (s : {ORIGINALS}.Reconstruction) := s.archives.mapM (m := Option) fun a => do",
        "  let ws ← a.worlds.mapM fun w => do",
        "    let (target,channels) ← w.split",
        "    guard (target.1+target.2 = w.target.reduction)",
        "    let registered ← w.sensors.mapM fun (name,response,_) => do",
        "      let pair ← channels.lookup name",
        "      guard (pair.1+pair.2 = response.reduction)",
        "      return (name,pair)",
        "    guard (registered.length = channels.length)",
        "    return (w.name,(w.zeroDefect,target,registered.mergeSort (fun p q => p.1 ≤ q.1)))",
        "  return (a.name,ws)",
        "structure CoupledPhase where",
        "  evidence : CoupledBand",
        "  event : CoupledBand",
        "  complement : CoupledBand",
        "  orderMasses : List (CoupledBand × CoupledBand)",
        f"  outputs : List (String × ({polygon.INTEGRALS}.SensorErrors × CoupledBand))",
        "  zeroRadii : Bool",
        "  deriving DecidableEq",
        f"def coupledPhases (s : {ORIGINALS}.Reconstruction) (released : Bool) := s.archives.mapM (m := Option) fun a => do",
        "  let worlds ← a.worlds.mapM fun w => do",
        "    let data ← if released then w.followup else some w.fit",
        "    let (_,inputs) ← w.split",
        "    let outputs ← data.errors.mapM fun (name,e) => do",
        "      let (solver,age) ← inputs.lookup name",
        "      guard (e.slope*solver+e.slope*age = e.reduction)",
        "      return (name,(e,(e.slope*solver,e.slope*age)))",
        f"    let directions : List {BOUNDS}.Direction := if s.order then [.before,.after,.tie] else []",
        "    let pairs := directions.map fun d => (d.part data.masses,d.other data.masses)",
        "    let phase : CoupledPhase := ⟨data.masses.evidence,data.masses.event,data.masses.complement,pairs,",
        "      outputs.mergeSort (fun p q => p.1 ≤ q.1),data.exact⟩",
        "    return (w.name,phase)",
        "  return (a.name,worlds)",
    ])
    claims = [("originalSolverAndAgeRadii", "recovered.bind flowSplits = some publishedFlowSplits"),
              ("coupledOrderRequested", "recovered.map (fun s => s.order) = some " + _bool("temporal_order" in finding))]
    claims.extend(_phase(lines, finding, False, budget))
    if "heldout_validation" in finding:
        claims.extend(_phase(lines, finding, True, budget))
    return claims, [claim for src in sources.values() for claim in src.dynamics_claims]
