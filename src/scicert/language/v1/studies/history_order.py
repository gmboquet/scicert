"""Closed difference bounds for ages and offsets, in one declared time scale."""
from dataclasses import dataclass
from fractions import Fraction as Q

ZERO = "$origin"


@dataclass(frozen=True)
class Band:
    """A named, indivisible requirement on left minus right."""
    name: str
    left: str
    right: str
    lower: Q | None
    upper: Q | None
    process: str
    line: int

    def record(self):
        return vars(self).copy()


def closure(nodes, rows):
    """d[i,j] bounds x[j]-x[i]. No edge represents a missing side."""
    d = {i: {i: Q(0)} for i in nodes}
    for r in rows:
        for i, j, q in ((r.right, r.left, r.upper),
                        (r.left, r.right, None if r.lower is None else -r.lower)):
            if q is not None and (j not in d[i] or q < d[i][j]):
                d[i][j] = q
    for k in nodes:
        for i in nodes:
            if k not in d[i]:
                continue
            for j, cost in tuple(d[k].items()):
                q = d[i][k] + cost
                if j not in d[i] or q < d[i][j]:
                    d[i][j] = q
        if any(d[i][i] < 0 for i in nodes):
            return None
    return d


def witness(d, root=None):
    # With constraints deleted, a virtual source reaches every isolated node.
    if root is None:
        potential = {j: min(row[j] for row in d.values() if j in row) for j in d}
    else:
        potential = d[root]
    return {j: potential[j]-potential[ZERO] for j in d if j != ZERO}


def conflict(nodes, rows):
    """Delete whole physical rows, including both sides of each date interval."""
    core = list(rows)
    for candidate in rows:
        proposed = [r for r in core if r.name != candidate.name]
        if closure(nodes, proposed) is None:
            core = proposed
    omissions = {}
    for r in core:
        solution = closure(nodes, [b for b in core if b.name != r.name])
        if solution is None:
            raise ValueError("Conflict omission did not restore feasibility")
        omissions[r.name] = witness(solution)
    return dict(kind="inclusion_minimal", rows=[r.record() for r in core],
                feasible_after_single_omission=omissions)


def difference(d, left, right):
    return [-d[left][right], d[right][left]]


def compare(d, left, right):
    low, high = difference(d, left, right)
    orders = []
    if low < 0:
        orders.append("younger")
    if low <= 0 <= high:
        orders.append("coincident")
    if high > 0:
        orders.append("older")
    return dict(left=left, right=right, range=[low, high], possible=orders,
                lower_witness=witness(d, left), upper_witness=witness(d, right))


def solve(nodes, rows, queries):
    d = closure(nodes, rows)
    if d is None:
        return dict(status="CONTRADICTORY", conflict=conflict(nodes, rows))
    return dict(status="POSSIBLE", witness=witness(d, ZERO),
                ranges={name: difference(d, name, ZERO) for name in nodes if name != ZERO},
                comparisons={k: compare(d, *pair) for k, pair in queries.items()},
                missing_intervals={r.name: difference(d, r.left, r.right) for r in rows
                                   if r.process in {"hiatus", "unrecovered"}})
