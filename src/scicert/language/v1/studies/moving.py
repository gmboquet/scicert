"""Moving-mesh finite volumes and an independent solution by characteristics.

The field is piecewise constant in each moving cell until the next update.
The bound controls the spatial mean absolute concentration error for every
time in the stated interval, including times between the mesh checkpoints.
"""
from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction as Q

from ..ast import LanguageError
from ..physical_source import _record, _text
from ..types import unit_info
from .balance import bounded, require
from .enclosure import Interval
from .equations import LENGTH, SCALAR, TIME, dimension
from .experiment import count, fields, ref, roster
from .inverse import _claim, exact, measurements, number

PROFILE = "moving-transport/v1"
DENSITY = unit_info("kg/m^3")[0]
SPEED = unit_info("m/s")[0]
MASS = unit_info("kg")[0]
OUTPUTS = {"mean": DENSITY, "mass": MASS, "exported": MASS}


@dataclass(frozen=True)
class Reach:
    start: Q
    duration: Q
    width: Q
    area: Q
    direction: int
    motion: tuple[Q, ...]
    initial: tuple[Q, ...]
    inlet: tuple[Q, ...]
    low: Q
    high: Q

    def face_speeds(self, cells):
        # Knots split the initial reach into equal spans. All refinement levels
        # share these material labels, including the two sampler edges.
        span = cells // (len(self.motion) - 1)
        return [a + (b-a)*j/span for a, b in zip(self.motion, self.motion[1:])
                for j in range(span)] + [self.motion[-1]]


def _argument(call, operator):
    require(call.kind == "call" and len(call["arguments"]) == 1
            and call["arguments"][0]["name"] is None, f"Expected {operator}(value)", call)
    ref(call["callee"], operator)
    return call["arguments"][0]["value"]


def _law(block):
    """Only dispatch the solver for the conservative flux and typed state it implements."""
    members = block["members"]
    require(len({m["name"] for m in members}) == len(members), "Duplicate model member", block)
    variables = [m for m in members if m.kind == "model_variable"]
    equations = [m for m in members if m.kind == "equation"]
    require(len(equations) == 1 and len(variables) == 2
            and {v["role"] for v in variables} == {"state", "input"}
            and all(v["value"] is None and v["name"] not in OUTPUTS for v in variables),
            "Declare one concentration state, one velocity input and one transport equation", block)
    roles = {v["role"]: v for v in variables}
    state, velocity = roles["state"], roles["input"]
    require(dimension(state) == DENSITY and dimension(velocity) == SPEED,
            "Use mass per volume for the state and length per time for velocity", block)
    law = equations[0]
    ref(_argument(law["left"], "dt"), state["name"])
    neg = law["right"]
    require(neg.kind == "unary" and neg["op"] == "-", "Expected negative flux divergence", neg)
    product = _argument(neg["operand"], "dx")
    require(product.kind == "binary" and product["op"] == "*"
            and product["left"].kind == product["right"].kind == "name"
            and {product[x]["name"] for x in ("left", "right")} == {v["name"] for v in variables},
            "Flux must multiply this velocity by this concentration", product)
    props = replace(block, fields={**block.fields, "members": [
        m for m in members if m.kind not in ("equation", "model_variable")]})
    return fields(props, "domain initial motion boundary sampler"), velocity["name"], law


def _values(node, unit):
    require(node.kind == "array" and 1 <= len(node["items"]) <= 16, "Give 1–16 values", node)
    return tuple(number(item, unit) for item in node["items"])


def _domain(model):
    box = fields(model["domain"], "start end left right area")
    start, stop = (number(box[k], TIME) for k in ("start", "end"))
    width = number(box["right"], LENGTH) - number(box["left"], LENGTH)
    area = number(box["area"], unit_info("m^2")[0])
    require(width > 0 and area > 0 and stop > start, "Use positive length, area and duration", model["domain"])
    knots = "interior" in _record(model["motion"])
    motion = fields(model["motion"], "left right interior" if knots else "left right")
    speeds = (number(motion["left"], SPEED), *(_values(motion["interior"], SPEED) if knots else ()),
              number(motion["right"], SPEED))
    require(all(width / (len(speeds)-1) + (b-a)*(stop-start) > 0 for a, b in zip(speeds, speeds[1:])),
            "Mesh faces meet or cross before completion", model["motion"])
    sample = fields(model["sampler"], "low high")
    low, high = (number(sample[k], SCALAR) for k in ("low", "high"))
    require(0 <= low < high <= 1, "Sampler must be a subinterval of [0, 1]", model["sampler"])
    boundary = fields(model["boundary"], "left right")
    direction = 1 if boundary["left"].kind == "array" else -1
    upstream, outlet = ("left", "right") if direction == 1 else ("right", "left")
    require(_text(boundary[outlet]) == "outflow", "Specify free outflow at the downstream end", boundary[outlet])
    inlet = _values(boundary[upstream], DENSITY)
    initial = _values(model["initial"], DENSITY)
    require(min(initial) >= 0, "Negative initial concentration", model["initial"])
    require(min(inlet) >= 0, "Negative inlet concentration", boundary[upstream])
    if direction < 0:
        # In the mirrored frame the inlet always sits at the lower coordinate.
        initial, low, high = initial[::-1], 1 - high, 1 - low
        speeds = tuple(-v for v in reversed(speeds))
    return Reach(start, stop - start, width, area, direction, speeds, initial, inlet, low, high)


def _plan(module):
    groups = {k: [] for k in ("study", "model", "observation", "claim")}
    names = set()
    for block in module.declarations:
        require(block.kind == "scientific" and block["category"] in groups and block["name"] not in names,
                "Use distinct models, observations, claims and one study", block)
        names.add(block["name"])
        groups[block["category"]].append(block)
    require(len(groups["study"]) == 1 and 1 <= len(groups["observation"]) <= 16
            and 1 <= len(groups["claim"]) <= 16, "Give one study and up to 16 observations and claims")
    study = groups["study"][0]
    props = fields(study, "assurance use model unknowns resources claims")
    require(_text(props["assurance"]) == PROFILE and _text(props["use"]).strip(),
            "State the study profile and intended use", study)
    roster(props["claims"], [c["name"] for c in groups["claim"]])
    selected = props["model"]
    require(selected.kind == "name", "Select a transport model", selected)
    block = next((m for m in groups["model"] if m["name"] == selected["name"]), None)
    require(block is not None, "Unknown transport model", selected)
    groups["model"].remove(block)
    model, key, law = _law(block)
    reach = _domain(model)
    speeds = _values(fields(props["unknowns"], key)[key], SPEED)
    require(len(speeds) == len(set(speeds)), "Duplicate velocity", props["unknowns"])
    require(all(reach.direction*u > max(reach.motion[0], reach.motion[-1]) for u in speeds),
            "Each velocity relative to both moving boundaries must point from the inlet to the outlet",
            props["unknowns"])
    resources = fields(props["resources"], "cells steps refinements max_mean_error")
    cells = count(resources["cells"], 1, 128)
    steps = count(resources["steps"], 1, 256)
    levels = count(resources["refinements"], 0, 6)
    budget = number(resources["max_mean_error"], DENSITY)
    require(budget >= 0, "Require a nonnegative spatial mean error allowance", resources["max_mean_error"])
    require(cells % len(reach.initial) == steps % len(reach.inlet) == 0,
            "Align cells with the initial profile and time steps with inlet changes", props["resources"])
    require(cells % (len(reach.motion)-1) == 0, "Align cells with interior motion knots", resources["cells"])
    require(all((x * cells).denominator == 1 for x in (reach.low, reach.high)),
            "Align both sampler edges with base mesh faces", model["sampler"])
    # Compare time refinement alone, then double the spatial resolution at that finer time step.
    meshes = [(cells, steps)]
    for level in range(levels):
        meshes.extend([(cells << level, steps << (level+1)), (cells << (level+1), steps << (level+1))])
    require((cells << levels) <= 256 and (steps << levels) <= 512
            and len(speeds)*sum(n*m for n, m in meshes) <= 131072,
            "Reduce cells, steps, refinements or velocity count", props["resources"])
    schedule, targets = defaultdict(dict), {}
    for row in groups["observation"]:
        fields_ = fields(row, "role sample target raw at sensor")
        target = fields_["target"]
        require(target.kind == "field" and target["name"] in OUTPUTS,
                "Observe mean, mass or exported", target)
        ref(target, block["name"], target["name"])
        when = number(fields_["at"], TIME) - reach.start
        require(0 <= when <= reach.duration and (steps * when / reach.duration).denominator == 1,
                "Observe at a base time step inside the domain", fields_["at"])
        targets[row["name"]] = schedule[when][row["name"]] = target["name"]
    return groups, props, law, reach, speeds, meshes, budget, schedule, targets


class _Characteristics:
    """Integrate the exact weak solution in the coordinate y = x − ut.

    At the inlet y decreases as time advances, so later inlet data lie to
    the left of earlier data. The original domain starts at y = 0.
    """

    def __init__(self, reach, relative_inlet):
        length = reach.duration * relative_inlet
        k, n = len(reach.inlet), len(reach.initial)
        self.faces = ([-length*i/k for i in range(k, 0, -1)]
                      + [reach.width*i/n for i in range(n+1)])
        self.values = reach.inlet[::-1] + reach.initial
        self.variation = sum(abs(a-b) for a, b in zip(self.values, self.values[1:]))

    def integrate(self, low, high, estimate=Q(0)):
        """Integral of concentration, and integral of absolute error against one constant."""
        require(self.faces[0] <= low <= high <= self.faces[-1], "Characteristic outside supplied data")
        mass = error = Q(0)
        i = bisect_right(self.faces, low) - 1
        while low < high:
            edge = min(high, self.faces[i+1])
            mass += self.values[i] * (edge-low)
            error += abs(self.values[i] - estimate) * (edge-low)
            low = edge
            i += 1
        return bounded(mass), bounded(error)



def _trial(reach, speed, cells, steps, schedule, node):
    u = speed * reach.direction
    velocity = reach.face_speeds(cells)
    rel = [u-v for v in velocity]
    dt = reach.duration / steps
    reference = _Characteristics(reach, rel[0])
    first, last = int(reach.low*cells), int(reach.high*cells)
    dx = reach.width / cells
    amounts = [reach.area * dx * c for c in reach.initial for _ in range(cells // len(reach.initial))]
    initial_mass = bounded(sum(amounts))
    imported = exported = max_courant = peak = peak_bound = Q(0)
    mass_error = geometric_error = Q(0)
    predictions = {}

    def mesh(t):
        faces = [i*dx + v*t for i, v in enumerate(velocity)]
        widths = [b-a for a, b in zip(faces, faces[1:])]
        require(min(widths) > 0, "Nonpositive cell width", node)
        return faces, widths, faces[-1]-faces[0]

    faces, widths, length = mesh(Q(0))
    for j in range(steps + 1):
        elapsed = j * dt
        mass = bounded(sum(amounts))
        mass_error = max(mass_error, abs(mass - initial_mass - imported + exported))
        require(mass_error == 0, "Discrete tracer mass failed to balance", node)
        c = [bounded(m / (reach.area*w)) for m, w in zip(amounts, widths, strict=True)]
        y = [x - u*elapsed for x in faces]
        # Integrate across discontinuities, including those inside numerical cells.
        mean_error = bounded(sum(reference.integrate(y[i], y[i+1], value)[1]
                                 for i, value in enumerate(c)) / length)
        peak = max(peak, mean_error)
        if elapsed in schedule or j == steps:
            volume = reach.area * (faces[last]-faces[first])
            numerical = dict(mean=sum(amounts[first:last]) / volume, mass=mass, exported=exported)
            analytic = dict(
                mean=reference.integrate(y[first], y[last])[0] / (y[last]-y[first]),
                mass=reach.area * reference.integrate(y[0], y[-1])[0],
                exported=reach.area * reference.integrate(y[-1], reach.width)[0])
            require(analytic["mass"] + analytic["exported"] == initial_mass + imported,
                    "Inlet history and characteristic mass disagree", node)
            for name, key in schedule.get(elapsed, {}).items():
                predictions[name] = dict(estimate_si=bounded(numerical[key]), reference_si=bounded(analytic[key]),
                                         error_si=bounded(abs(numerical[key] - analytic[key])))
        if j == steps:
            peak_bound = max(peak_bound, mean_error)
            break

        new_faces, new_widths, new_length = mesh(elapsed + dt)
        geometric_error = max(geometric_error, max(abs(new_widths[i]-w-dt*(rel[i]-rel[i+1]))
                                                   for i, w in enumerate(widths)))
        require(geometric_error == 0, "Moving faces violate geometric conservation", node)
        # Each normalized cell width is a ratio of affine functions of time.
        # Its maximum on a step is at an endpoint. A material mesh label can
        # cross a reference jump only within a strip of width 'sweep' in y.
        growth = max(Q(1), max(b/a for a, b in zip(widths, new_widths, strict=True)) * length/new_length)
        sweep = dt * (max(rel) - min(0, min(rel)))
        bound = bounded(growth * (mean_error + reference.variation * sweep / length))
        peak_bound = max(peak_bound, bound)

        outgoing = max((max(rel[i+1], 0) - min(rel[i], 0))*dt/w for i, w in enumerate(widths))
        max_courant = max(max_courant, outgoing)
        require(max_courant <= 1, "Courant limit exceeded. Increase steps or reduce cells", node)
        inlet = reach.inlet[j*len(reach.inlet)//steps]
        # A moving interior face can overtake the fluid. Select its upwind
        # state by relative speed and share one signed flux between neighbours.
        left_states = [inlet, *c]
        flux = [bounded(reach.area * dt * a * (left_states[i] if a >= 0 else c[i]))
                for i, a in enumerate(rel)]
        amounts = [bounded(m + flux[i] - flux[i+1]) for i, m in enumerate(amounts)]
        require(min(amounts) >= 0, "Negative cell inventory", node)
        imported, exported = bounded(imported + flux[0]), bounded(exported + flux[-1])
        faces, widths, length = new_faces, new_widths, new_length
    return dict(velocity_si=speed, cells=cells, steps=steps, max_courant=max_courant,
                initial_mass_si=initial_mass, imported_si=imported, exported_si=exported,
                final_mass_si=mass, reference_mass_si=analytic["mass"],
                reference_exported_si=analytic["exported"], conservation_residual_si=mass_error,
                geometric_residual_si=geometric_error, predictions=predictions,
                checkpoint_error_si=peak, peak_error_si=peak_bound)


def evaluate(module, asset):
    from .transport_premises import match_transport, refusal

    try:
        groups, props, law, reach, speeds, meshes, budget, schedule, targets = _plan(module)
        trials, finest = [], []
        for speed in speeds:
            for cells, steps in meshes:
                row = _trial(reach, speed, cells, steps, schedule, props["resources"])
                row["within_budget"] = row["peak_error_si"] <= budget
                trials.append(row)
            finest.append(trials[-1])

    except LanguageError as error:
        error.proof_premises = refusal(module, error)
        raise

    resolved = all(row["within_budget"] for row in finest)
    verification = dict(model=props["model"]["name"], equation=law["name"],
                        equation_line=law.span.line, resource_line=props["resources"].span.line,
                        domain_s=[reach.start, reach.start+reach.duration],
                        max_mean_error_si=budget, resolved=resolved, trials=trials)
    proof_premises = match_transport(module, verification)

    # Compute every refinement and all forecasts before reading the measured values.
    observed = measurements(groups, targets, OUTPUTS)
    fit = {k: obs for k, obs in observed.items() if obs["role"] == "fit"}
    retained, excluded, candidates = [], Counter(), []
    if resolved:
        for row in finest:
            values = row["predictions"]
            missed = [name for name, obs in fit.items()
                      if abs(values[name]["reference_si"] - obs["value"]) > obs["radius"]]
            if missed:
                excluded.update(missed)
                continue
            retained.append(row["velocity_si"])
            # The exact solution identifies feasible inputs. Claims charge the
            # full numerical discrepancy against the user's enclosure allowance.
            candidates.append({k: Interval(r["estimate_si"]-r["error_si"], r["estimate_si"]+r["error_si"])
                               for k, r in values.items()})
    claims = {c["name"]: _claim(c, observed, candidates, enclosed=True) for c in groups["claim"]}
    require({r["observation"] for r in claims.values()} == observed.keys() - fit.keys(),
            "Use every confirmation in a claim", props["claims"])
    status = next(s for s in ("REFUTED", "BLOCKED", "INCONCLUSIVE", "SUPPORTED")
                  if any(c["decision"] == s for c in claims.values()))
    if not resolved:
        status = "ERROR_BUDGET_UNRESOLVED"
        for claim in claims.values():
            claim["reason"] = "A finest-mesh mean error bound exceeds the numerical allowance"
    return exact(dict(profile=PROFILE, status=status, use=_text(props["use"]), optimization=None, geometry={},
                      search=dict(visited=len(speeds), retained=len(retained), witnesses=len(retained),
                                  excluded=len(speeds)-len(retained) if resolved else 0,
                                  excluded_by_fit=dict(excluded), velocities_si=retained),
                      verification=verification, proof_premises=proof_premises,
                      observations=observed, claims=claims,
                      scope="1-D constant-speed passive transport with affine face motion, constant area "
                            "and piecewise constant input data. Host arithmetic. Sensor provenance, field "
                            "independence and applicability of the advection law remain assumptions."))


def describe(result, name, fmt, unit):
    check, search = result["verification"], result["search"]
    yield (f'  PASS  {name}:{check["equation_line"]}  {check["equation"]}  '
           'tracer mass and geometric conservation at every update')
    yield (f'  {name}:{check["resource_line"]}  peak spatial mean error allowance '
           f'{fmt(check["max_mean_error_si"])} kg/m^3')
    for row in check["trials"]:
        flag = "PASS" if row["within_budget"] else "UNRESOLVED"
        yield (f'  {flag}  {fmt(row["velocity_si"])} m/s  {row["cells"]} cells  {row["steps"]} steps  '
               f'Courant {fmt(row["max_courant"])}  bound {fmt(row["peak_error_si"])} kg/m^3')
    if premises := result.get("proof_premises"):
        if failed := premises["first_unmet"]:
            yield f'  Unmet transport premise {failed["premise"]}. {failed["remedy"]}'
            yield "  Lost support for " + ", ".join(premises["lost_conclusions"])
        yield "  The moving-front partition, instrument evidence and host translation remain assumptions."
    if not check["resolved"]:
        yield "  Comparison blocked. Refine the mesh and time steps."
    else:
        yield f'  {search["retained"]} of {search["visited"]} velocities survive fitting'
        for key, total in search["excluded_by_fit"].items():
            yield f'  {name}:{result["observations"][key]["line"]}  {key} excludes {total} velocities'
        if not search["retained"]:
            yield "  No fit. Inspect the velocity range, inlet history and sensor calibration."
