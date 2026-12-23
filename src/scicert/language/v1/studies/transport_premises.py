"""Host-side premise matching for the conditional moving transport lemmas.

The numerical trial statements in step_proof use rational arithmetic. The
general method lemmas quantify over real functions and finite partitions.
Matching source roles is not a proof that the supplied trajectory realizes
those functions or satisfies the assumptions on every intermediate mesh.
"""
from fractions import Fraction as Q
from importlib.resources import files
import re

from scicert.core.codec import raw_digest

from ..ast import LanguageError
from ..physical_source import _literal, _record
from ..types import unit_info
from . import encoded
from .balance import wire
from .inverse import exact


FORMAT = "scicert-transport-premises/1"
NAMESPACE = "SciCert.Transport.Moving."
GEOMETRY = ("mesh_width", "uniform_state", "width_growth")
FLUX = ("paired_balance", "nonnegative_step", "uniform_state")
ERROR = ("swept_jump", "mean_error_bound")
GOAL = ("observed_goal",)
METHOD = tuple(dict.fromkeys(GEOMETRY + FLUX + ERROR + GOAL))
MASS = "tracer_mass_balance"
POSITIVE = "nonnegative_inventory"
GEOMETRIC = "geometric_conservation"
SPATIAL = "spatial_mean_error_bound"
BUDGET = "finest_mesh_within_allowance"
COMPARISON = "numerical_support_for_comparison"
ALL = (MASS, POSITIVE, GEOMETRIC, SPATIAL, BUDGET, COMPARISON)

HOST = {
    "translation": "Source roles, exact SI conversions and the emitted rational statements agree.",
    "physics": "The reach has constant cross section and a constant passive advection speed in each trial.",
    "flux": "The host uses one shared signed upwind flux per face and reports extrema over all updates.",
    "reference": "The translated piecewise constant profile is the intended weak solution.",
    "partition": "A common finite partition resolves all moving cells, translated jumps and swept strips. "
                 "Its normalized lengths satisfy growth and each strip satisfies the cover hypothesis.",
    "observations": "Observation provenance, instrument radius, fit separation and applicability to the field "
                    "need independent evidence.",
}


def _site(node):
    return {"line": node.span.line, "column": node.span.column}


def _unit(name):
    dimension, scale = unit_info(name)
    return {"unit": name, "dimension": list(dimension), "scale_to_si": wire(Q(scale))}


def _quantity(node):
    literal = node
    while literal.kind == "unary":
        literal = literal["operand"]
    return {**_unit(literal.get("unit", "1")), "value_si": wire(_literal(node).reference_value),
            **_site(node)}


def _argument(role, names, evidence, assumptions, fallback, *, met=True, loses=()):
    return {"role": role, "met": met, "evidence": evidence,
            "theorems": [NAMESPACE + name for name in names],
            "host_assumptions": list(assumptions), "fallback": fallback,
            "lost_conclusions": [] if met else list(loses)}


def _report(module, arguments, **details):
    failed = [row for row in arguments if not row["met"]]
    lost = {conclusion for row in failed for conclusion in row["lost_conclusions"]}
    return {"format": FORMAT, "source_sha256": module.source_sha256, "arguments": arguments,
            "first_unmet": ({"premise": failed[0]["role"], "remedy": failed[0]["fallback"]} if failed else None),
            "lost_conclusions": [c for c in ALL if c in lost],
            "fallback": failed[0]["fallback"] if failed else "Keep the host results conditional on the declared assumptions.",
            "host_assumptions": HOST.copy(), "kernel_checked": False,
            "full_solver_proved": False, "empirical_qualification_established": False, **details}


def refusal(module, error):
    """Attach the first failed source premise without relaxing the solver guard."""
    role = "source_admission"
    for block in module.declarations:
        if block.kind != "scientific":
            continue
        for row in block["members"]:
            if row.span.start <= error.span.start < row.span.end:
                role = row["name"] if row.kind == "property" else row.kind
                break
    failed = _argument(role, METHOD, {"diagnostic": error.code, "reason": error.message, **_site(error)},
                       ("translation",), "Correct the source premise before claiming a transport bound.",
                       met=False, loses=ALL)
    return _report(module, [failed])


def _source_arguments(module, props, law, reach, speeds, meshes, budget, schedule):
    model = next(n for n in module.declarations if n["name"] == props["model"]["name"])
    fields = {p["name"]: p["value"] for p in model["members"] if p.kind == "property"}
    variables = {p["role"]: p for p in model["members"] if p.kind == "model_variable"}
    state, parameter = variables["state"], variables["input"]
    unknown = _record(props["unknowns"])[parameter["name"]]
    domain, motion = _record(fields["domain"]), _record(fields["motion"])
    sampler, boundary = _record(fields["sampler"]), _record(fields["boundary"])
    inlet = "left" if reach.direction == 1 else "right"
    outlet = "right" if reach.direction == 1 else "left"
    knots = [motion["left"], *(motion["interior"]["items"] if "interior" in motion else ()), motion["right"]]
    flux = law["right"]["operand"]["arguments"][0]["value"]
    oriented = [reach.direction * speed for speed in speeds]
    widths = [reach.width / (len(knots) - 1) + (b - a) * reach.duration
              for a, b in zip(reach.motion, reach.motion[1:])]
    # Match physical bindings after the same inlet-oriented reflection and
    # translation used by the solver. Identity never authorizes reuse of a proof.
    normalized = exact({
        "law": "dt(concentration) = -dx(velocity * concentration)",
        "duration_s": reach.duration, "length_m": reach.width, "area_m2": reach.area,
        "initial_kg_m3": list(reach.initial), "inlet_kg_m3": list(reach.inlet), "outlet": "outflow",
        "face_knots_m_s": list(reach.motion), "velocities_m_s": oriented,
        "sampler": [reach.low, reach.high], "meshes": [list(pair) for pair in meshes],
        "budget_kg_m3": budget,
        "outputs": [{"elapsed_s": t, "targets": dict(schedule[t])} for t in sorted(schedule)],
    })
    rows = [
        _argument("equation", FLUX + ERROR, {
            **_site(law), "model": model["name"], "equation": law["name"],
            "state": {"name": state["name"], **_unit(state["type"]["args"][0]), **_site(state)},
            "velocity": {"name": parameter["name"], **_unit(parameter["type"]["args"][0]), **_site(parameter)},
            "flux_order": [flux["left"]["name"], flux["right"]["name"]],
            "normalized": normalized["law"],
            "transformations": ["consistent role renaming", "commutative scalar product",
                                "exact conversion of quantity literals to SI"]},
            ("translation", "physics"), "Require the admitted conservative flux and typed state."),
        _argument("domain", GEOMETRY + ERROR, {
            "declared": {key: _quantity(node) for key, node in domain.items()},
            "time_origin_s": reach.start, "duration_s": reach.duration, "length_m": reach.width,
            "area_m2": reach.area, "orientation": reach.direction, "spatial_origin": inlet,
            "transformation": "elapsed time from start and oriented distance from the initial inlet"},
            ("translation", "physics"), "Require a positive interval, reach length and fixed area."),
        _argument("initial", FLUX + ERROR, {
            "declared": [_quantity(n) for n in fields["initial"]["items"]],
            "oriented_kg_m3": list(reach.initial), "segment_length_m": reach.width / len(reach.initial)},
            ("translation", "reference"), "Require a nonnegative concentration on each equal initial segment."),
        _argument("boundary", FLUX + ERROR, {
            "inlet": inlet, "outlet": outlet, "downstream": boundary[outlet]["value"],
            "declared": [_quantity(n) for n in boundary[inlet]["items"]],
            "inlet_interval_s": reach.duration / len(reach.inlet)},
            ("physics", "reference"), "Require a time-ordered nonnegative inlet and free outflow."),
        _argument("motion", GEOMETRY + ERROR, {
            "declared": [_quantity(n) for n in knots], "oriented_m_s": list(reach.motion),
            "initial_knot_width_m": reach.width / (len(knots) - 1), "final_knot_widths_m": widths,
            "sampler": {k: _quantity(n) for k, n in sampler.items()},
            "oriented_sampler": [reach.low, reach.high],
            "reflection": "For a right inlet reverse initial data and knot order, negate velocities and "
                          "map sampler [a,b] to [1-b,1-a]. Preserve the inlet time order."},
            ("translation", "partition"), "Keep all affine cells positive and sampler edges on the mesh."),
        _argument("velocity_candidates", ("mesh_width",) + FLUX + ERROR, {
            "kind": "finite_points", "parameter": parameter["name"],
            "declared": [_quantity(n) for n in unknown["items"]], "oriented_m_s": oriented,
            "relative_inlet_m_s": [u - reach.motion[0] for u in oriented],
            "relative_outlet_m_s": [u - reach.motion[-1] for u in oriented]},
            ("physics", "translation"), "Supply discrete admissible velocities. Do not interpolate a continuum."),
        _argument("mesh_schedule", GEOMETRY + FLUX + ERROR, {
            **_site(props["resources"]), "meshes": normalized["meshes"], "outputs": normalized["outputs"],
            "allowance": _quantity(_record(props["resources"])["max_mean_error"])},
            ("flux", "partition"), "Realign initial segments, inlet changes, samples and refinement levels."),
    ]
    return rows, normalized


def _rational(value):
    if type(value) is Q:
        return value
    if type(value) is str and re.fullmatch(r"-?[0-9]{1,1234}/[1-9][0-9]{0,1233}", value):
        result = Q(value)
        if value == wire(result):
            return result
    raise ValueError("expected a bounded exact trial rational")


def _trial_arguments(verification, props, law, reach, speeds, meshes, budget, schedule):
    trials = verification["trials"]
    expected = [(u, n, m) for u in speeds for n, m in meshes]
    if (type(trials) is not list or len(trials) != len(expected)
            or verification["model"] != props["model"]["name"] or verification["equation"] != law["name"]
            or [_rational(t) for t in verification["domain_s"]] != [reach.start, reach.start + reach.duration]
            or _rational(verification["max_mean_error_si"]) != budget):
        raise ValueError("unmatched source and trace")
    failures = {key: [] for key in ("trial_bindings", "mass_balance", "geometry", "courant",
                                   "error_enclosure", "finest_budget")}
    finest = []
    initial = reach.area * reach.width * sum(reach.initial) / len(reach.initial)
    targets = {name for timed in schedule.values() for name in timed}
    for i, (row, (velocity, cells, steps)) in enumerate(zip(trials, expected, strict=True)):
        def q(key):
            return _rational(row[key + "_si"])

        imported = (reach.area * reach.duration * (velocity * reach.direction - reach.motion[0])
                    * sum(reach.inlet) / len(reach.inlet))
        if (type(row["cells"]) is not int or type(row["steps"]) is not int
                or (q("velocity"), row["cells"], row["steps"]) != (velocity, cells, steps)
                or set(row["predictions"]) != targets):
            failures["trial_bindings"].append(i)
        if (q("initial_mass") != initial or q("imported") != imported or q("conservation_residual") != 0
                or q("final_mass") + q("exported") != initial + imported
                or q("reference_mass") + q("reference_exported") != initial + imported):
            failures["mass_balance"].append(i)
        if q("geometric_residual") != 0:
            failures["geometry"].append(i)
        if not 0 <= _rational(row["max_courant"]) <= 1:
            failures["courant"].append(i)
        passed = q("peak_error") <= budget
        if not (0 <= q("checkpoint_error") <= q("peak_error") and row["within_budget"] is passed):
            failures["error_enclosure"].append(i)
        if (cells, steps) == meshes[-1]:
            finest.append(i)
            if not passed:
                failures["finest_budget"].append(i)
    if verification["resolved"] is not (not failures["finest_budget"]):
        raise ValueError("inconsistent trial resolution")

    def check(role, names, statement, host, fallback, lost, selected=None):
        evidence = {"source": "verification.trials", "predicate": statement,
                    "failed_indices": failures[role]}
        row = _argument(role, names, evidence, host, fallback, met=not failures[role], loses=lost)
        indexes = range(len(expected)) if selected is None else selected
        row["generated_statements"] = [f"trial{i}" for i in indexes]
        return row

    return [
        check("trial_bindings", METHOD, "Each speed and mesh has one ordered trial with the scheduled outputs.",
              ("translation",), "Recompute the full declared trial roster.", ALL),
        check("mass_balance", ("paired_balance",), "Both final masses plus exports equal initial mass plus inlet mass. "
              "Initial and imported totals agree with the declared piecewise constant profiles.",
              ("flux", "reference"), "Reconstruct shared signed fluxes and the inlet integral.", (MASS, COMPARISON)),
        check("geometry", GEOMETRY, "The maximum moving-width residual is zero.",
              ("flux",), "Reconstruct both face trajectories from the same declared knots.",
              (GEOMETRIC, POSITIVE, SPATIAL, BUDGET, COMPARISON)),
        check("courant", ("nonnegative_step",), "The maximum combined outward swept fraction lies in [0,1].",
              ("flux",), "Increase the step count or reduce the cell count.", (POSITIVE, SPATIAL, BUDGET, COMPARISON)),
        check("error_enclosure", ("width_growth",) + ERROR,
              "The checkpoint error is nonnegative and no larger than the reported whole-step bound. "
              "The budget comparison has the recorded sign.",
              ("reference", "partition"), "Recompute the jump strips and normalized width growth.",
              (SPATIAL, BUDGET, COMPARISON)),
        check("finest_budget", ("mean_error_bound",), "Every candidate passes the allowance on its finest mesh.",
              ("reference", "partition"), "Refine space and time before using confirmation measurements.",
              (BUDGET, COMPARISON), finest),
    ]


def match_transport(module, verification):
    """Explain host conditions for one admitted model and its numerical trials.

    This matches roles and numerical summaries, not arbitrary supplied evidence.
    The caller must still reconstruct the trials from the selected original.
    """
    from .moving import _plan

    try:
        _, props, law, reach, speeds, meshes, budget, schedule, _ = _plan(module)
    except LanguageError as error:
        return refusal(module, error)
    arguments, normalized = _source_arguments(module, props, law, reach, speeds, meshes, budget, schedule)
    trace = None
    try:
        checked = _trial_arguments(verification, props, law, reach, speeds, meshes, budget, schedule)
        trace = raw_digest(encoded(exact(verification["trials"])))
        arguments.extend(checked)
    except (KeyError, TypeError, ValueError):
        arguments.append(_argument("trial_bindings", METHOD, {"source": "verification.trials"},
                                    ("translation",), "Reconstruct the exact trial roster from this source.",
                                    met=False, loses=ALL))
    method = files(__package__).joinpath("MovingTransport.lean").read_bytes()
    return exact(_report(module, arguments, theorem_sha256=raw_digest(method), trace_sha256=trace,
                         normalized=normalized, normalized_sha256=raw_digest(encoded(normalized)),
                         conditional_only={
                             NAMESPACE + "uniform_state": "Equal neighboring and inlet concentrations are hypothetical.",
                             NAMESPACE + "mean_error_bound": "The partition and strip coverage remain host assumptions.",
                             NAMESPACE + "observed_goal": "Instrument, discrepancy, enclosure and budget inequalities "
                                                          "require separate claim evidence. No readings were matched.",
                         }))
