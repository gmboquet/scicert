"""Exact feasibility and original cut certificates for signed flux networks."""

from collections import deque
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from types import MappingProxyType

from ..core.budget import Budget
from ..core.errors import require
from .conservative_cut import _band, _valid_node

Interval = tuple[Fraction, Fraction]
ZERO = Fraction(0)


@dataclass(frozen=True)
class CirculationCut:
    nodes: tuple[str, ...]
    inward_edges: tuple[str, ...]
    outward_edges: tuple[str, ...]
    inward_bounds: Interval
    outward_bounds: Interval
    gap: Fraction


@dataclass(frozen=True)
class BoundedCirculation:
    witness: Mapping[str, Fraction] | None
    conflict: CirculationCut | None


@dataclass(frozen=True)
class _Edge:
    name: str
    tail: int
    head: int
    lower: Fraction
    upper: Fraction


@dataclass
class _Arc:
    head: int
    remaining: Fraction


def _arc(adjacency, arcs, tail, head, capacity):
    """Use paired residual IDs even when several physical edges share endpoints."""
    index = len(arcs)
    adjacency[tail].append(index)
    adjacency[head].append(index + 1)
    arcs.extend((_Arc(head, capacity), _Arc(tail, ZERO)))
    return index


def _reachable_levels(adjacency, arcs, source, budget):
    levels = [-1] * len(adjacency)
    levels[source] = 0
    pending = deque((source,))
    while pending:
        tail = pending.popleft()
        budget.tick()
        for index in adjacency[tail]:
            budget.tick()
            arc = arcs[index]
            if arc.remaining > 0 and levels[arc.head] < 0:
                levels[arc.head] = levels[tail] + 1
                pending.append(arc.head)
    return levels


def _block_flow(adjacency, arcs, levels, source, sink, demand, budget):
    """Find blocking flow on the level graph without recursive traversal."""
    cursor = [0] * len(adjacency)
    tail = source
    sent = ZERO
    path = []
    while sent < demand:
        budget.tick()
        if tail == sink:
            bulk = path[-1][2]
            for _, index, _ in path:
                arcs[index].remaining = budget.fraction(arcs[index].remaining - bulk)
                arcs[index ^ 1].remaining = budget.fraction(arcs[index ^ 1].remaining + bulk)
            sent = budget.fraction(sent + bulk)
            path.clear()
            tail = source
            continue

        for position in range(cursor[tail], len(adjacency[tail])):
            budget.tick()
            index = adjacency[tail][position]
            arc = arcs[index]
            if arc.remaining > 0 and levels[arc.head] == levels[tail] + 1:
                prior_cap = path[-1][2] if path else budget.fraction(demand - sent)
                path.append((tail, index, min(prior_cap, arc.remaining)))
                cursor[tail] = position
                tail = arc.head
                break
        else:
            # No remaining level-forward route from this node. A residual
            # reverse arc goes to a lower level and cannot reopen it.
            levels[tail] = -1
            if not path:
                return sent
            tail, _, _ = path.pop()
            cursor[tail] += 1
    return sent


def _edge_roster(nodes, edges, budget):
    require(type(nodes) is tuple and type(edges) is dict, "BOUNDED_CIRCULATION_ROSTER")
    require(len(nodes) + len(edges) <= budget.limits.objects, "RESOURCE_LIMIT", "Circulation has too many operands")
    budget.tick(len(nodes) + len(edges))
    require(all(map(_valid_node, nodes)) and len(set(nodes)) == len(nodes) and all(map(_valid_node, edges)),
            "BOUNDED_CIRCULATION_ROSTER")
    index = {label: i for i, label in enumerate(nodes)}
    index[None] = len(nodes)  # One shared exterior, never split by outlet or time.
    records = []
    budget.tick(len(edges) * max(1, len(edges).bit_length()))
    for name, value in sorted(edges.items()):
        budget.tick()
        require(type(value) in (tuple, list) and len(value) == 3, "BOUNDED_CIRCULATION_EDGE")
        tail, head, raw_band = value
        require(all((endpoint is None or type(endpoint) is str) and endpoint in index
                    for endpoint in (tail, head)), "BOUNDED_CIRCULATION_ENDPOINT")
        lower, upper = _band(raw_band, budget)
        records.append(_Edge(name, index[tail], index[head], lower, upper))
    return records


def _witness(records, adjacency_size, arc_ids, arcs, budget):
    net = [ZERO] * adjacency_size
    values = {}
    for edge, index in zip(records, arc_ids, strict=True):
        budget.tick()
        value = edge.lower if index is None else budget.fraction(edge.lower + arcs[index ^ 1].remaining)
        require(edge.lower <= value <= edge.upper, "BOUNDED_CIRCULATION_INTERNAL_WITNESS")
        values[edge.name] = value
        if edge.tail != edge.head:
            net[edge.tail] = budget.fraction(net[edge.tail] - value)
            net[edge.head] = budget.fraction(net[edge.head] + value)
    budget.tick(len(net))
    require(all(amount == 0 for amount in net), "BOUNDED_CIRCULATION_INTERNAL_WITNESS")
    return BoundedCirculation(MappingProxyType(values), None)


def _original_cut(nodes, records, levels, unsent, budget):
    # If the residual cut includes the exterior, use its complement. The
    # certificate then always refers only to the caller's named volumes.
    exterior_reached = levels[len(nodes)] >= 0
    budget.tick(len(nodes))
    chosen = {i for i in range(len(nodes)) if (levels[i] >= 0) != exterior_reached}
    inward_edges, outward_edges = [], []
    in_lo = in_hi = out_lo = out_hi = ZERO
    for edge in records:
        budget.tick()
        tail_inside, head_inside = edge.tail in chosen, edge.head in chosen
        if tail_inside == head_inside:
            continue
        if head_inside:
            inward_edges.append(edge.name)
            in_lo, in_hi = budget.fraction(in_lo + edge.lower), budget.fraction(in_hi + edge.upper)
        else:
            outward_edges.append(edge.name)
            out_lo, out_hi = budget.fraction(out_lo + edge.lower), budget.fraction(out_hi + edge.upper)
    gap = budget.fraction(out_lo - in_hi if exterior_reached else in_lo - out_hi)
    require(bool(chosen) and gap > 0 and gap == unsent, "BOUNDED_CIRCULATION_INTERNAL_CUT")
    cut = CirculationCut(tuple(label for i, label in enumerate(nodes) if i in chosen),
                         tuple(inward_edges), tuple(outward_edges), (in_lo, in_hi), (out_lo, out_hi), gap)
    return BoundedCirculation(None, cut)


def solve_bounded_circulation(nodes, edges, *, budget=None):
    """Solve exact conserved edge balances or return a violating original cut.

    The node roster is an ordered tuple of strings. Edges map stable names to
    (tail, head, (lower, upper)); positive flux leaves the tail. An endpoint
    of None denotes one common exterior, whose net is fixed by summing the
    interior balances. Self-loops use their lower feasible value. Interval
    endpoints are integers or exact Fractions in a shared conserved unit.
    Budget exhaustion raises a resource error before claiming either result.
    """
    work = budget or Budget()
    records = _edge_roster(nodes, edges, work)
    physical_count = len(nodes) + 1
    source, sink = physical_count, physical_count + 1
    adjacency = [[] for _ in range(physical_count + 2)]
    arcs, arc_ids = [], []
    lower_net = [ZERO] * physical_count
    for edge in records:
        work.tick()
        if edge.tail == edge.head:
            arc_ids.append(None)
            continue
        arc_ids.append(_arc(adjacency, arcs, edge.tail, edge.head, work.fraction(edge.upper - edge.lower)))
        lower_net[edge.tail] = work.fraction(lower_net[edge.tail] - edge.lower)
        lower_net[edge.head] = work.fraction(lower_net[edge.head] + edge.lower)
    demand = ZERO
    for node, net in enumerate(lower_net):
        work.tick()
        if net > 0:
            _arc(adjacency, arcs, source, node, net)
            demand = work.fraction(demand + net)
        elif net < 0:
            _arc(adjacency, arcs, node, sink, -net)

    remaining = demand
    while remaining > 0:
        levels = _reachable_levels(adjacency, arcs, source, work)
        if levels[sink] < 0:
            return _original_cut(nodes, records, levels, remaining, work)
        sent = _block_flow(adjacency, arcs, levels, source, sink, remaining, work)
        require(sent > 0, "BOUNDED_CIRCULATION_INTERNAL_PROGRESS")
        remaining = work.fraction(remaining - sent)
    return _witness(records, physical_count, arc_ids, arcs, work)
