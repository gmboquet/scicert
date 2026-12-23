"""Bounded search for a disjoint cover of a finite named target roster."""

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from typing import Literal

from .errors import require


@dataclass(frozen=True)
class ExactCoverResult:
    status: Literal["FEASIBLE", "INFEASIBLE", "OPEN"]
    reason: str
    selected: tuple[str, ...] | None
    expanded_states: int


def _children(remaining, selected, options, covers):
    for option in options:
        yield remaining - covers[option], (*selected, option)


def find_exact_cover(targets: frozenset[str], covers: Mapping[str, frozenset[str]], *,
                     max_states: int) -> ExactCoverResult:
    """Use each target once, with each selected option applying to its entire support.

    The budget counts unique nonempty residual problems expanded after indexing.
    Reaching an empty residual or closing a completed search costs no expansion.
    Exhausting the budget with unexplored residual problems leaves feasibility open.
    """
    require(type(max_states) is int and max_states >= 0, "EXACT_COVER_STATE_BUDGET")
    require(isinstance(targets, frozenset) and all(type(target) is str and target for target in targets)
            and isinstance(covers, Mapping), "EXACT_COVER_TARGETS")
    covers = dict(covers)
    require(all(type(option) is str and option and isinstance(members, frozenset)
                and bool(members) and members <= targets for option, members in covers.items()),
            "EXACT_COVER_OPTIONS")
    if not targets:
        return ExactCoverResult("FEASIBLE", "EXACT_COVER_FOUND", (), 0)

    # Identical supports are interchangeable. Keep the first option name for a stable witness.
    incidence = {target: [] for target in targets}
    indexed_supports = set()
    for option, members in sorted(covers.items()):
        if members in indexed_supports:
            continue
        indexed_supports.add(members)
        for target in members:
            incidence[target].append(option)
    if any(not options for options in incidence.values()):
        return ExactCoverResult("INFEASIBLE", "TARGET_WITHOUT_OPTION", None, 0)

    stack: list[Iterator[tuple[frozenset[str], tuple[str, ...]]]] = [iter(((targets, ()),))]
    expanded = set()
    while stack:
        item = next(stack[-1], None)
        if item is None:
            stack.pop()
            continue
        remaining, selected = item
        if remaining in expanded:
            continue
        if len(expanded) == max_states:
            return ExactCoverResult("OPEN", "STATE_BUDGET_EXHAUSTED", None, len(expanded))
        expanded.add(remaining)

        # An exact cover must choose one available option incident to every remaining target.
        # Branch on the least-supported target, breaking ties by target name.
        options = min(
            (tuple(option for option in incidence[target] if covers[option] <= remaining)
             for target in sorted(remaining)),
            key=len,
        )
        finishing = next((option for option in options if covers[option] == remaining), None)
        if finishing is not None:
            return ExactCoverResult("FEASIBLE", "EXACT_COVER_FOUND", tuple(sorted((*selected, finishing))),
                                    len(expanded))
        if options:
            stack.append(_children(remaining, selected, options, covers))

    return ExactCoverResult("INFEASIBLE", "EXACT_COVER_SEARCH_EXHAUSTED", None, len(expanded))


@dataclass(frozen=True)
class MaximumExactCoverResult:
    status: Literal["OPTIMAL", "INFEASIBLE", "OPEN"]
    reason: str
    selected: tuple[str, ...] | None
    lower: int | None
    upper: int | None
    expanded_states: int


def _maximum_children(remaining, path, options, covers):
    for option in options:
        yield remaining - covers[option], (path, option)


def _maximum_selection(path):
    selected = []
    while path is not None:
        path, option = path
        selected.append(option)
    return tuple(sorted(selected))


def maximize_exact_cover(required: frozenset[str], optional: frozenset[str],
                         covers: Mapping[str, frozenset[str]], *, max_states: int) -> MaximumExactCoverResult:
    """Cover each required column exactly once and maximize distinct optional columns.

    Every option must cover a required column. All columns, including optional
    ones, are mutually exclusive across the selected options. The lower bound
    is present only with a complete mandatory-cover witness. The upper bound
    is present on an open search and equals the optimum on a closed feasible
    search. Both bounds are absent for a proved mandatory-infeasible problem.
    """
    require(type(max_states) is int and max_states >= 0, "EXACT_COVER_STATE_BUDGET")
    require(isinstance(required, frozenset) and isinstance(optional, frozenset)
            and required.isdisjoint(optional) and all(type(column) is str and column for column in required | optional)
            and isinstance(covers, Mapping), "MAXIMUM_EXACT_COVER_COLUMNS")
    covers = dict(covers)
    columns = required | optional
    require(all(type(option) is str and option and isinstance(support, frozenset)
                and support <= columns and not support.isdisjoint(required) for option, support in covers.items()),
            "MAXIMUM_EXACT_COVER_OPTIONS")
    if not required:
        return MaximumExactCoverResult("OPTIMAL", "MAXIMUM_EXACT_COVER_PROVED", (), 0, 0, 0)

    incidence = {column: [] for column in required}
    distinct = set()
    optional_support = {}
    root_optional = set()
    for option, support in sorted(covers.items()):
        if support in distinct:
            continue
        distinct.add(support)
        for column in support & required:
            incidence[column].append(option)
        optional_support[option] = support & optional
        root_optional.update(optional_support[option])
    if any(not options for options in incidence.values()):
        return MaximumExactCoverResult("INFEASIBLE", "REQUIRED_COLUMN_WITHOUT_OPTION", None, None, None, 0)

    # Siblings inherit a common bound. Descendants can only remove feasible
    # rows and optional columns, so the bound also covers unvisited siblings.
    stack = [(iter(((columns, None),)), 1, len(root_optional))]
    expanded = set()
    best_selection, best = None, None
    while stack:
        pending, count, bound = stack.pop()
        if best is not None and bound <= best:
            continue
        remaining, path = next(pending)
        if count > 1:
            stack.append((pending, count - 1, bound))
        mandatory = remaining & required
        covered = len(optional) - len(remaining & optional)
        if not mandatory:
            if best is None or covered > best:
                best_selection, best = _maximum_selection(path), covered
            continue
        if remaining in expanded:
            continue
        if len(expanded) == max_states:
            frontier = max((upper for _, _, upper in stack), default=bound)
            return MaximumExactCoverResult("OPEN", "STATE_BUDGET_EXHAUSTED", best_selection, best,
                                           max(bound, frontier), len(expanded))
        expanded.add(remaining)

        # With this residual roster, an unselected row is usable exactly when
        # it touches no column already covered. Any further event must appear
        # in one such row. Their optional union bounds all completions.
        available, potential = {}, set()
        options = None
        for column in sorted(mandatory):
            candidates = []
            for option in incidence[column]:
                if option not in available:
                    available[option] = covers[option] <= remaining
                    if available[option]:
                        potential.update(optional_support[option])
                if available[option]:
                    candidates.append(option)
            if not candidates:
                options = ()
                break
            if options is None or len(candidates) < len(options):
                options = candidates
        if not options:
            continue
        child_bound = covered + len(potential)
        if best is not None and child_bound <= best:
            continue
        options = sorted(options, key=lambda option: (-len(optional_support[option]), option))
        stack.append((_maximum_children(remaining, path, options, covers), len(options), child_bound))

    if best is None:
        return MaximumExactCoverResult("INFEASIBLE", "MANDATORY_COVER_SEARCH_EXHAUSTED", None, None, None, len(expanded))
    return MaximumExactCoverResult("OPTIMAL", "MAXIMUM_EXACT_COVER_PROVED", best_selection, best, best, len(expanded))
