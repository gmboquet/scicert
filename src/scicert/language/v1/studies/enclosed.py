"""An interval inverse problem, conservation checks and end-use claims in one study."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

from ..ast import LanguageError
from ..physical_source import _record, _text
from .balance import require
from .enclosure import Interval, Unresolved, point
from .equations import System, TIME
from .experiment import count, fields, ref
from .inverse import _claim, _geometry, exact, measurements, number
from .requirements import assess, read_study
from .readings import bind_tables, observation_fields

PROFILE = "enclosed-study/v1"


def _axes(node, system, fixed):
    axes, widths = {}, {}
    for key, spec in _record(node).items():
        require(key in system.inputs and key not in fixed, "Expected one binding per input", spec)

        def read(value):
            q = number(value, system.inputs[key])
            require(q.denominator.bit_length() <= 128, "Use a shorter input fraction", value)
            return q

        if spec.kind == "array":
            values = [read(x) for x in spec["items"]]
            require(values and len(values) == len(set(values)), "Give distinct candidates", spec)
            axes[key] = [point(x) for x in values]
        else:
            bounds = fields(spec, "lower upper")
            a, b = read(bounds["lower"]), read(bounds["upper"])
            require(a < b, "Require a positive input range", spec)
            axes[key] = [Interval(a, b)]
            widths[key] = b - a
    require(len(axes) <= 16 and axes.keys() | fixed.keys() == system.inputs.keys(),
            "Bind every input once with at most 16 unknowns", node)
    return axes, widths


def _parts(module):
    try:
        return _typed_parts(module)
    except LanguageError as error:
        from .proof_premises import refusal

        error.proof_premises = refusal(module, error)
        raise


def _typed_parts(module):
    groups = {k: [] for k in ("dataset", "model", "observation", "claim", "study")}
    names = set()
    for block in module.declarations:
        require(block.kind == "scientific" and block["category"] in groups and block["name"] not in names,
                "Use distinct model, dataset, observation, claim and study blocks", block)
        groups[block["category"]].append(block)
        names.add(block["name"])
    require(len(groups["study"]) == 1 and 1 <= len(groups["claim"]) <= 16
            and 1 <= len(groups["observation"]) <= 16 and len(groups["dataset"]) <= 4,
            "Give one study, 1–16 observations and claims, and at most four geometry or sensor datasets")
    request = groups["study"][0]
    minimize = any(m["name"] == "minimize" for m in request["members"])
    keys = "assurance model unknowns resources claims use" + (" minimize gap" if minimize else "")
    props, plan = read_study(request, keys, groups["claim"], names)
    require(_text(props["assurance"]) == PROFILE and _text(props["use"]).strip(),
            "State the study profile and intended use", request)
    model = props["model"]
    require(model.kind == "name", "Name the physical model", model)
    systems = [m for m in groups["model"] if m["name"] == model["name"]]
    require(len(systems) == 1, "Unknown physical model", model)
    groups["model"].remove(systems[0])
    return groups, props, System(systems[0]), plan


def _targets(groups, system, props):
    targets = {}
    for block in groups["observation"]:
        target = observation_fields(block)["target"]
        require(target.kind == "field" and target["name"] in system.outputs,
                "Measure a named model output", target)
        ref(target, system.block["name"], target["name"])
        targets[block["name"]] = target["name"]
    observed = measurements(groups, targets, system.dimensions)
    schedule = defaultdict(dict)
    for key, obs in observed.items():
        when = obs["epoch_s"] if system.states else system.end
        require(system.start <= when <= system.end, "Observation outside the model domain",
                next(b for b in groups["observation"] if b["name"] == key))
        schedule[when][key] = obs["target"]
    schedule.setdefault(system.end, {})  # Always check the entire stated domain.
    objective = gap = None
    if "minimize" in props:
        target = props["minimize"]
        require(target.kind == "field" and target["name"] in system.outputs,
                "Minimize one terminal output", target)
        objective = target["name"]
        ref(target, system.block["name"], objective)
        gap = number(props["gap"], system.dimensions[objective])
        require(gap >= 0, "Use a nonnegative optimization tolerance", props["gap"])
        schedule[system.end]["$objective"] = objective
    # Observation times partition integration steps. An extra confirmation
    # time must never refine a search box, its fit witness or the optimum.
    confirmation = {k for k, obs in observed.items() if obs["role"] == "confirmation"}
    search = {}
    for when, row in schedule.items():
        targets = {k: v for k, v in row.items() if k not in confirmation}
        if targets or when == system.end:
            search[when] = targets
    if search.keys() == schedule.keys():
        # System.evaluate computes every output at each time regardless of
        # which results are read. Only the returned dictionary changes here.
        return observed, schedule, None, objective, gap
    # Keep the original observation grid for confirming the predictions.
    # Request no new fit or objective values on that grid.
    held = {when: {k: v for k, v in row.items() if k in confirmation}
            for when, row in schedule.items()}
    return observed, search, held, objective, gap


def _run(system, inputs, schedule, steps, refinements, trace=None):
    envelope, trials = None, []
    for level in range(refinements + 1):
        n = steps << level
        try:
            values = system.evaluate(inputs, schedule, n, trace=trace)
        except Unresolved as error:
            if level == refinements:
                raise
            trials.append(dict(steps=n, unresolved=str(error)))
            continue
        trials.append(dict(steps=n, ranges_si=_bounds(values)))
        envelope = values if envelope is None else {k: v.intersect(envelope[k]) for k, v in values.items()}
    return envelope, trials


def _bounds(values):
    return {k: [r.lo, r.hi] for k, r in values.items()}


def _bisect(box, widths):
    key = max(widths, key=lambda k: box[k].radius / widths[k])
    r = box[key]
    return [{**box, key: Interval(a, b)} for a, b in ((r.lo, r.mid), (r.mid, r.hi))]


def evaluate(module, asset, *, trace=None):
    groups, props, system, plan = _parts(module)
    # Inspect the inputs on every attempted box, including excluded boxes
    # and unresolved refinements. Only a requested proof retains step rows.
    if trace is None:
        from .step_proof import Trace
        trace = Trace(module, collect=False)
    else:
        trace.bind(module)
    groups = bind_tables(groups, asset)
    originals, bindings = {}, {}
    for dataset in groups["dataset"]:
        _geometry(dataset, asset, bindings, originals)
    fixed = {}
    for key, value in bindings.items():
        require(system.inputs.get(key) == value.dimension, "Geometry input has incompatible units", system.block)
        fixed[key] = point(value.reference_value)
    axes, widths = _axes(props["unknowns"], system, fixed)
    observed, schedule, held, objective, gap = _targets(groups, system, props)
    # Enclosures can widen predictions, never the measurement acceptance window.
    fit = {k: (r["value"] - r["radius"], r["value"] + r["radius"])
           for k, r in observed.items() if r["role"] == "fit"}
    def fits(values):
        return all(lo <= values[k].lo and values[k].hi <= hi for k, (lo, hi) in fit.items())

    resources = fields(props["resources"], "steps refinements splits")
    steps = count(resources["steps"], 1, 512)
    levels = count(resources["refinements"], 0, 8)
    splits = count(resources["splits"], 0, 16)
    require(not splits or widths, "Splits require continuous unknowns", resources["splits"])
    require(system.states or (steps, levels) == (1, 0),
            "A static model uses one evaluation and zero time refinements", props["resources"])
    roots = prod(map(len, axes.values()))
    require(roots <= 256 and (steps << levels) <= 1024, "Reduce the starting grid or steps", props["resources"])
    candidates, cells, rejected = [], [], defaultdict(int)
    retained_boxes = []
    visited = excluded = witnesses = work = 0
    best = best_point = None

    def solve(box, grid=schedule):
        nonlocal work
        work += steps * (2**(levels + 1) - 1) * len(grid) * max(1, len(system.states))
        require(work <= 500000, "Search exceeded the integration budget. Reduce steps or splits", props["resources"])
        return _run(system, {**fixed, **box}, grid, steps, levels, trace)

    pending = [(dict(zip(axes, values)), 0) for values in product(*axes.values())]
    while pending:
        box, depth = pending.pop()
        visited += 1
        require(visited <= 8192, "Search exceeded 8192 boxes. Reduce splits", props["resources"])
        try:
            values, trials = solve(box)
        except Unresolved as error:
            if depth < splits:
                pending.extend((b, depth + 1) for b in _bisect(box, widths))
                continue
            raise LanguageError("STUDY_UNRESOLVED", str(error), getattr(error, "span", system.block.span)) from error
        missed = [k for k, (lo, hi) in fit.items() if values[k].lo > hi or values[k].hi < lo]
        if missed:
            excluded += 1
            for k in missed:
                rejected[k] += 1
            continue
        if depth < splits:
            pending.extend((b, depth + 1) for b in _bisect(box, widths))
            continue
        require(len(cells) < 512, "More than 512 possible boxes. Reduce splits or supply tighter inputs",
                props["resources"])
        # Overlap cannot establish feasibility. Certify a point independently.
        middle = {k: point(x.mid) for k, x in box.items()}
        if not widths:
            witness = values
        elif not objective and fits(values):
            witness = values
        else:
            try:
                witness, _ = solve(middle)
            except Unresolved:
                witness = None
        proved = witness is not None and fits(witness)
        if proved:
            witnesses += 1
            if objective and (best is None or witness["$objective"].hi < best):
                best = witness["$objective"].hi
                best_point = {k: r.mid for k, r in middle.items()}
        if held is not None:
            retained_boxes.append(box)
        candidates.append(values)
        cells.append(dict(inputs_si=_bounds(box), possible_si=_bounds(values), witness=proved,
                          trials=trials, witness_si=_bounds(witness) if proved else None))

    opt = None
    if objective and candidates:
        lower = min(row["$objective"].lo for row in candidates)
        opt = dict(target=objective, dimension=list(system.dimensions[objective]), lower_si=lower, upper_si=best,
                   gap_si=None if best is None else best - lower, tolerance_si=gap,
                   converged=best is not None and best - lower <= gap, witness_inputs_si=best_point)
    schedules = {}
    if held is not None:
        # Selection is complete. Evaluate every retained box, including boxes
        # without a proven witness. Confirmation cannot prune, split or reorder
        # them, and an unresolved box cannot be silently dropped.
        schedules["schedules"] = dict(search_s=sorted(schedule), confirmation_s=sorted(held),
                                      objective_s=system.end if objective else None,
                                      witness_scope="search")
        for i, (box, values, cell) in enumerate(zip(retained_boxes, candidates, cells, strict=True)):
            try:
                predictions, trials = solve(box, held)
            except Unresolved as error:
                raise LanguageError("STUDY_UNRESOLVED", f"Confirmation on retained box {i}: {error}",
                                    getattr(error, "span", system.block.span)) from error
            values.update(predictions)
            cell["possible_si"].update(_bounds(predictions))
            cell["confirmation_trials"] = trials
    claims = {c["name"]: _claim(c, observed, candidates, enclosed=True) for c in groups["claim"]}
    require({r["observation"] for r in claims.values()} == observed.keys() - fit.keys(),
            "Use every confirmation in at least one claim", props["claims"])
    for claim in claims.values():
        if candidates and not witnesses and claim["decision"] == "SUPPORTED":
            claim.update(decision="INCONCLUSIVE", reason="No input is proven to satisfy all fit constraints")
    status, hierarchy = assess(claims, plan, converged=opt is None or opt["converged"])
    return exact(dict(profile=PROFILE, status=status, use=_text(props["use"]), geometry=originals,
                      proof_premises=trace.premises(),
                      verification=dict(balances=system.laws, model=system.block["name"],
                                        domain_s=[system.start, system.end] if system.states else None,
                                        moving_faces=[k for pair in system.boundaries for k in pair],
                                        steps=steps, refinements=levels, **schedules),
                      search=dict(visited=visited, excluded=excluded, excluded_by_fit=dict(rejected),
                                  retained=len(cells), witnesses=witnesses, splits=splits),
                      cells=cells, optimization=opt, observations=observed, claims=claims,
                      **hierarchy,
                      scope="Enclosures for the declared finite-dimensional system and observations. "
                            "Spatial closure error, calibration history and field independence remain assumptions."))


def describe(result, name, fmt, unit):
    search, verification = result["search"], result["verification"]
    if premises := result.get("proof_premises"):
        if premises["analytic_applicable"]:
            yield "  The model and inputs match the analytic tank theorem under the recorded host assumptions."
        elif unmet := premises["first_unmet"]:
            yield f'  The first unmet premise for the analytic tank theorem is {unmet["premise"]}.'
            yield f'    {unmet["remedy"]}'
            if premises["lost_conclusions"]:
                yield '  This removes theorem support for ' + ", ".join(premises["lost_conclusions"]) + "."
        if "step_certificate" not in result:
            yield "  No kernel certificate accompanies this source assessment."
    for key, line in verification["balances"].items():
        yield f"  PASS  {name}:{line}  {key} conserved by paired terms"
    if verification["domain_s"]:
        yield (f'  Enclosed integration  {verification["steps"]} to '
               f'{verification["steps"] << verification["refinements"]} steps per observation interval')
    if "schedules" in verification:
        yield "  Confirmation used a separate integration grid after fitting and optimization."
    if verification["moving_faces"]:
        yield f'  PASS  Ordered boundaries  {", ".join(verification["moving_faces"])}'
    yield (f'  {search["retained"]} possible input boxes, {search["witnesses"]} with proven fit, '
           f'{search["excluded"]} excluded')
    for key, total in search["excluded_by_fit"].items():
        yield f'  {name}:{result["observations"][key]["line"]}  {key} excludes {total} boxes'
    if not search["witnesses"]:
        yield "  No proven fit. Inspect the input ranges, measurement limits and refinement depth."
    opt = result["optimization"]
    if opt:
        high = fmt(opt["upper_si"]) if opt["upper_si"] is not None else "unknown"
        flag = "PASS" if opt["converged"] else "UNRESOLVED"
        yield (f'  {flag}  Minimum {opt["target"]} bounded by {fmt(opt["lower_si"])} to {high} '
               f'{unit(opt["dimension"])}  allowed gap {fmt(opt["tolerance_si"])}')
