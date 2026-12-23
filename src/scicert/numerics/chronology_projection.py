"""Project original chronology and physical constraints on the same coordinates."""
from fractions import Fraction

from ..core.errors import require
from . import affine_feasibility, affine_projection, closed_intervals


def _cell_planes(vertices, budget):
    """Recover edge inequalities for the version 1 polygon evidence."""
    first = vertices[0]
    if len(vertices) == 1:
        x, y = first
        yield from ((1, 0, x), (-1, 0, -x), (0, 1, y), (0, -1, -y))
        return

    def edge_plane(p, q):
        a, b = budget.fraction(q[1] - p[1]), budget.fraction(p[0] - q[0])
        h = budget.fraction(budget.fraction(a * p[0]) + budget.fraction(b * p[1]))
        return a, b, h

    a, b, h = edge_plane(first, vertices[1])
    for x, y in vertices[2:]:
        side = budget.fraction(budget.fraction(a * x) + budget.fraction(b * y) - h)
        if side:
            sign = 1 if side < 0 else -1
            previous = vertices[-1]
            for current in vertices:
                a, b, h = edge_plane(previous, current)
                yield sign * a, sign * b, sign * h
                previous = current
            return

    # A one-dimensional cell needs the affine hull and its two end caps.
    yield a, b, h
    yield -a, -b, -h
    if b:
        yield 1, 0, max(x for x, _ in vertices)
        yield -1, 0, -min(x for x, _ in vertices)
    else:
        yield 0, 1, max(y for _, y in vertices)
        yield 0, -1, -min(y for _, y in vertices)


def _projection(labelled_rows, world, budget):
    dimension = len(world["variables"])
    result = affine_projection.project_or_exclude(tuple(labelled_rows.values()), dimension,
                                                 *world["objective"], budget=budget)
    return result, tuple(labelled_rows)


def _columns(variables, parameter_order):
    require(len(parameter_order) == 2 and parameter_order[0] != parameter_order[1]
            and all(name in variables for name in parameter_order), "CHRONOLOGY_PROJECTION_AXES")
    return variables.index(parameter_order[0]), variables.index(parameter_order[1])


def project_cell(world, vertices, parameter_order, budget, *, include_prior=True):
    """Reconstruct the original version 1 row order and witnesses for historical replay."""
    x, y = _columns(world["variables"], parameter_order)
    budget.tick(len(vertices) + 1)
    points = list(dict.fromkeys(tuple(p) for p in vertices))
    if not points:
        return None, None
    rows = {}
    for index, (a, b, h) in enumerate(_cell_planes(points, budget)):
        coefficients = [affine_feasibility.ZERO] * len(world["variables"])
        coefficients[x], coefficients[y] = Fraction(a), Fraction(b)
        rows["chronology", str(index), "upper"] = (tuple(coefficients), h)
    model_rows = world["affine_rows"]
    rows.update((label, row) for label, row in model_rows.items() if label[0] != "channel")
    prior = _projection(rows, world, budget) if include_prior else None
    if prior is not None and "multipliers" in prior[0]:
        return prior, prior
    if not world["feasible"]:
        return prior, (world["certificate"], tuple(model_rows))
    rows.update((label, row) for label, row in model_rows.items() if label[0] == "channel")
    return prior, _projection(rows, world, budget)


def lift_rows(variables, planes, parameter_order, budget):
    """Place the two dated coefficients in their original named physical columns."""
    x, y = _columns(variables, parameter_order)
    budget.tick(len(planes) + 1)
    rows = {}
    for plane in planes:
        coefficients = [affine_feasibility.ZERO] * len(variables)
        coefficients[x], coefficients[y] = map(closed_intervals.endpoint, plane["coefficients"])
        label = tuple(plane["constraint"])
        require(label not in rows, "CHRONOLOGY_PROJECTION_DUPLICATE_ROW")
        rows[label] = (tuple(coefficients), closed_intervals.endpoint(plane["upper"]))
    return rows


def combined_rows(world, planes, parameter_order, budget):
    """Assemble physical prior, chronology and measurement rows in certificate order."""
    dated_rows = lift_rows(world["variables"], planes, parameter_order, budget)
    model_rows = world["affine_rows"]
    physical_prior = {label: row for label, row in model_rows.items() if label[0] != "channel"}
    channels = {label: row for label, row in model_rows.items() if label[0] == "channel"}
    return {**physical_prior, **dated_rows}, channels


def project_rows(world, planes, parameter_order, budget, *, include_prior=True):
    """Project the prior and conditioned target on the original chronological inequalities."""
    rows, channels = combined_rows(world, planes, parameter_order, budget)
    prior = _projection(rows, world, budget) if include_prior else None
    channel_padding = (affine_feasibility.ZERO,) * len(channels)
    if prior is not None and "multipliers" in prior[0]:
        certificate, labels = prior
        return prior, ({"multipliers": tuple(certificate["multipliers"]) + channel_padding}, labels + tuple(channels))
    if not world["feasible"]:
        physical = tuple(world["certificate"]["multipliers"])
        split = len(rows) - len(planes)
        weights = physical[:split] + (affine_feasibility.ZERO,) * len(planes) + physical[split:]
        return prior, ({"multipliers": weights}, tuple(rows) + tuple(channels))
    rows.update(channels)
    return prior, _projection(rows, world, budget)
