"""Cover continuous and discrete priors. No data reader enters this module."""
from collections import deque
from fractions import Fraction as Q
from itertools import product

from scicert.core.codec import raw_digest
from . import encoded
from .enclosed import _bisect, _bounds, _run
from .enclosure import Interval, Unresolved, point
from .family_plan import PROFILE, design
from .inverse import exact


def _schedule(system, targets):
    schedule = {system.end: {}}
    for name, row in targets.items():
        schedule.setdefault(row["at"] if system.states else system.end, {})[name] = row["target"]
    return schedule


def _absolute(value):
    a, b = abs(value.lo), abs(value.hi)
    return Interval(Q(0) if value.lo <= 0 <= value.hi else min(a, b), max(a, b))


def _classify(p, values):
    failed, partial, loss = [], [], point(0)
    for key, obs in {**p.constraints, **p.fit}.items():
        prediction = values[key]
        if key in p.fit:
            residual = _absolute(prediction - point(obs["value"]))
            excess = residual - point(obs["radius"])
            cost = Interval(max(Q(0), excess.lo), max(Q(0), excess.hi)) / point(obs["scale"])
            loss = Interval(max(cost.lo, loss.lo), max(cost.hi, loss.hi))
            radius = obs["radius"] + obs["tolerance"]
            low, high = obs["value"]-radius, obs["value"]+radius
        else:
            low, high = obs["lower"], obs["upper"]
        if prediction.hi < low or high < prediction.lo:
            failed.append(key)
        elif prediction.lo < low or high < prediction.hi:
            partial.append(key)
    regularizer = point(p.weight) * _absolute(values["$penalty"])
    ranges = _bounds(dict(data=loss, prior_penalty=regularizer, objective=loss+regularizer))
    return dict(failed=failed, partial=partial, ranges_si=_bounds(values), **ranges)


def _evaluate(p, schedule, box, remaining):
    units = p.steps * (2**(p.refinements+1)-1) * len(schedule) * max(1, len(p.system.states))
    if remaining[0] < units:
        raise Unresolved("integration budget")
    remaining[0] -= units
    values, _ = _run(p.system, box, schedule, p.steps, p.refinements)
    return values


def _search(p):
    schedule = _schedule(p.system, {**p.constraints, **p.fit})
    schedule[p.system.end]["$penalty"] = p.penalty
    pending = deque((dict(zip(p.axes, values, strict=True)), 0) for values in product(*p.axes.values()))
    cells, witnesses, excluded = [], [], []
    remaining = [250_000]
    visited = 0
    while pending:
        box, depth = pending.popleft()
        summary = dict(box_si=_bounds(box), depth=depth)
        if visited >= p.budget:
            cells.append(dict(summary, state="unresolved", reason="box budget"))
            continue
        visited += 1
        try:
            result = _classify(p, _evaluate(p, schedule, box, remaining))
        except Unresolved as exc:
            result = None
            reason = str(exc)
        if result and result["failed"]:
            excluded.append({**summary, **result})
            continue
        if depth < p.splits and visited + len(pending) + 2 <= p.budget and remaining[0] > 0:
            pending.extend((b, depth+1) for b in _bisect(box, p.widths))
            continue
        if result is None:
            cells.append(dict(summary, state="unresolved", reason=reason))
            continue
        state = "boundary" if result["partial"] else "inner"
        cell = dict(summary, state=state, **result)
        cells.append(cell)
        center = {k: point(r.mid) for k, r in box.items()}
        try:
            candidate = result if center == box else _classify(p, _evaluate(p, schedule, center, remaining))
        except Unresolved as exc:
            cell["center_open"] = str(exc)
            continue
        if not candidate["failed"] and not candidate["partial"]:
            cell["witness"] = len(witnesses)
            witnesses.append(dict(inputs_si={k: r.mid for k, r in box.items()}, **candidate))
        else:
            cell["center_not_admitted"] = candidate["failed"] + candidate["partial"]
    return dict(visited=visited, reserved_work=250_000-remaining[0],
                search_times_s=sorted(schedule), cells=cells, excluded=excluded, witnesses=witnesses)


def _summarize(p, search):
    cells, witnesses = search["cells"], search["witnesses"]
    lower = min((cell["objective"][0] if "objective" in cell else Q(0) for cell in cells), default=None)
    upper = min((w["objective"][1] for w in witnesses), default=None)
    gap = None if upper is None else upper-lower
    different = [k for k in p.axes if len({w["inputs_si"][k] for w in witnesses}) > 1]
    status = ("INFEASIBLE" if not cells else "NONUNIQUE" if different
              else "FEASIBLE" if witnesses or any(c["state"] == "inner" for c in cells) else "UNRESOLVED")
    return dict(status=status, differing_witness_inputs=different,
                identifiability="multiple_feasible_witnesses" if different else "no_uniqueness_claim",
                objective=dict(loss="maximum_scaled_excess", absolute_penalty=p.penalty, weight=p.weight,
                               requested_gap=p.gap, lower=lower, best_upper=upper, gap=gap,
                               gap_met=gap is not None and gap <= p.gap,
                               contenders=[i for i, c in enumerate(cells)
                                           if upper is None or "objective" not in c or c["objective"][0] <= upper]))


def _predict(p, cells):
    # No feedback from this grid into feasibility, search costs or stopping.
    schedule = _schedule(p.system, p.reserved)
    remaining = [250_000]
    results = []
    for i, cell in enumerate(cells):
        box = {k: Interval(*r) for k, r in cell["box_si"].items()}
        try:
            values = _evaluate(p, schedule, box, remaining)
            results.append(dict(cell=i, ranges_si=_bounds(values)))
        except Unresolved as exc:
            results.append(dict(cell=i, open_reason=str(exc)))
    return dict(times_s=sorted(schedule), reserved_work=250_000-remaining[0], cells=results)


def issue(module):
    p = design(module)
    search = _search(p)
    summary = _summarize(p, search)
    contract = dict(roles=p.roles, priors_si={k: [[v.lo, v.hi] for v in choices] for k, choices in p.axes.items()},
                    units={k: list(dim) for k, dim in p.system.inputs.items()},
                    constraints=p.constraints, fit=p.fit, cutoff_s=p.cutoff, steps=p.steps, refinements=p.refinements,
                    splits=p.splits, boxes=p.budget, balances=p.system.laws)
    frozen = exact(dict(contract=contract, search=search, **summary))
    identity = raw_digest(encoded(frozen))
    predictions = _predict(p, search["cells"])
    return dict(profile=PROFILE, use=p.use, issuance="prediction_only", status=summary["status"],
                fit_result_sha256=identity, frozen=frozen, reserved=exact(p.reserved),
                predictions=exact(predictions), confirmation_source=p.confirmation,
                scope="Conditional on the declared model, support, priors and calibration. "
                      "Independent custody and physical applicability remain open.")


def describe(result):
    if "confirmation" in result:
        return [f'  {name}  {row["decision"]}' for name, row in result["confirmation"].items()]
    frozen = result["frozen"]
    search = frozen["search"]
    gap = frozen["objective"]["gap"]
    lines = [result["use"], f'  {len(search["cells"])} retained boxes, {len(search["excluded"])} excluded, '
             f'{len(search["witnesses"])} feasible centers, objective gap {gap or "open"}',
             "  " + frozen["identifiability"]]
    if frozen["differing_witness_inputs"]:
        lines.append("  Feasible differences in " + ", ".join(frozen["differing_witness_inputs"]))
    return lines + ["  " + result["scope"]]
