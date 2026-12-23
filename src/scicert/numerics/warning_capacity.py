"""Feasible target matching and paired-decision coverage.

The pure routines are adapted from the exposed GC040 historical diagnosis
in the retained field application. The application has separate custody,
clock and data adapters. These routines accept no observations or files.
Original source SHA-256 in diagnosis/
19f24352c10a3bf975cc74541c25f93391b4d9e59ccb3b4f7ecf59a2f2f6bf60  causal_capacity.py
e5aeb53b65132e6f3253e101f55e41c7460869dd6578ddce9bd69fd01f7bc323  separability.py
"""
from collections import defaultdict, deque
from dataclasses import dataclass


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def match_events(edges):
    """Return a maximum assignment and its equally sized constructive upper bound."""
    owners, assigned = {}, {}
    for start in sorted(edges):
        reached = {start: None}
        queue = deque([start])
        vacancy = None
        while queue and vacancy is None:
            event = queue.popleft()
            for cycle in sorted(edges[event]):
                if cycle not in owners:
                    vacancy = cycle
                    break
                owner = owners[cycle]
                if owner not in reached:
                    reached[owner] = event
                    queue.append(owner)
        if vacancy is None:
            continue
        while event is not None:
            old_slot = assigned.get(event)
            assigned[event] = vacancy
            owners[vacancy] = event
            vacancy, event = old_slot, reached[event]

    # A Hall deficit gives a short independently checkable upper-bound
    # witness. Start from every target left unmatched by the assignment.
    events = set(edges) - assigned.keys()
    cycles, queue = set(), deque(sorted(events))
    while queue:
        for cycle in sorted(edges[queue.popleft()]):
            cycles.add(cycle)
            need(cycle in owners, "CAUSAL_CAPACITY_AUGMENTING_PATH_REMAINS")
            if owners[cycle] not in events:
                events.add(owners[cycle])
                queue.append(owners[cycle])
    shortage = len(events) - len(cycles)
    need(cycles == {cycle for event in events for cycle in edges[event]}
         and shortage == len(edges) - len(assigned), "CAUSAL_CAPACITY_INVALID_HALL_BOUND")
    witness = [{"group": event, "site": cycle[0], "cycle_index": cycle[1],
                "phase": min(edges[event][cycle])} for event, cycle in sorted(assigned.items())]
    need(len({(row["site"], row["cycle_index"]) for row in witness}) == len(witness)
         and all(row["phase"] in edges[row["group"]][row["site"], row["cycle_index"]] for row in witness),
         "CAUSAL_CAPACITY_INVALID_ASSIGNMENT")
    return {"maximum_timely_warnings": len(witness), "minimum_missed_given_this_scope": shortage, "assignment": witness,
            "hall_obstruction": None if not shortage else {
                "target_groups": sorted(events), "candidate_gauge_cycles": [list(key) for key in sorted(cycles)],
                "deficit": shortage,
            }}


def _cycle_components(cycles, events_for):
    """Group cycles that share an action class or a potentially covered event."""
    relevant, linked = {}, defaultdict(list)
    for cycle in cycles:
        key = cycle.cycle
        early, late = cycle.early, cycle.active_late
        terms = [(5, early.information_class), (6, late.information_class)]
        terms += [(0, event) for slot in (early, late) for event in events_for(slot)]
        relevant[key] = terms
        for term in terms:
            linked[term].append(key)
    visited, visited_terms = set(), set()
    for key in sorted(relevant):
        if key in visited:
            continue
        pending, group = [key], []
        visited.add(key)
        while pending:
            item = pending.pop()
            group.append(item)
            for term in relevant[item]:
                if term in visited_terms:
                    continue
                visited_terms.add(term)
                for other in linked[term]:
                    if other not in visited:
                        visited.add(other)
                        pending.append(other)
        yield sorted(group)


def _cover_columns(cycles, events_for):
    """Encode paired suppression and the policy consistency columns."""
    class_options = defaultdict(set)
    covers, required, events, selected_meanings, send_meanings = {}, set(), set(), {}, {}
    for n, cycle in enumerate(cycles):
        pair = (cycle.early, cycle.active_late)
        for i, (phase, row) in enumerate(zip((5, 6), pair, strict=True)):
            for action in (0, 1):
                token = f"state/{n}/{i}/{1-action}"
                class_options[phase, row.information_class, action].add(token)
                required.add(token)
        required.add(f"cycle/{n}")
        for first, second in ((0, 0), (0, 1), (1, 0), (1, 1)):
            effective = pair[0] if first else pair[1] if second else None
            bundle = {f"cycle/{n}", f"state/{n}/0/{first}", f"state/{n}/1/{second}"}
            alternatives = (None,) if effective is None else sorted(events_for(effective))
            for index, event in enumerate(alternatives):
                name = f"cycle/{n}/{first}/{second}"
                if len(alternatives) > 1:
                    name += f"/{index}"
                if event is None:
                    covers[name] = frozenset(bundle)
                else:
                    target = f"event/{event}"
                    events.add(target)
                    covers[name] = frozenset(bundle | {target})
                    send_meanings[name] = (cycle.cycle, effective.slot, event)
    class_names = sorted({key[:2] for key in class_options})
    class_tokens = {key: f"class/{n}" for n, key in enumerate(class_names)}
    required.update(class_tokens.values())
    for n, (key, incidences) in enumerate(sorted(class_options.items())):
        phase, label, action = key
        token = class_tokens[phase, label]
        option = f"class-option/{n}"
        covers[option] = frozenset(incidences | {token})
        selected_meanings[option] = phase, label, bool(action)
    return frozenset(required), frozenset(events), covers, selected_meanings, send_meanings


@dataclass(frozen=True)
class CapacityDeadline:
    slot: str
    information_class: str
    possible_events: frozenset[str]


@dataclass(frozen=True)
class CapacityCycle:
    cycle: str
    early: CapacityDeadline
    active_late: CapacityDeadline


def paired_warning_ceiling(cycles: tuple[CapacityCycle, ...], *, max_search_states: int) -> dict:
    """Maximize distinct timely targets in an admitted or optimistic information table."""
    from scicert.core.exact_cover import maximize_exact_cover

    if type(max_search_states) is not int or max_search_states < 0:
        raise ValueError("INVALID_INFORMATION_CLASS_SEARCH_BUDGET")
    slots = [row for cycle in cycles for row in (cycle.early, cycle.active_late)]
    if (len({cycle.cycle for cycle in cycles}) != len(cycles)
            or len({row.slot for row in slots}) != len(slots)
            or any(type(cycle.cycle) is not str or not cycle.cycle for cycle in cycles)
            or any(type(row.slot) is not str or not row.slot
                   or type(row.information_class) is not str or not row.information_class
                   or type(row.possible_events) is not frozenset
                   or any(type(event) is not str or not event for event in row.possible_events) for row in slots)):
        raise ValueError("MALFORMED_INFORMATION_CAPACITY_TABLE")

    def events_for(row):
        return row.possible_events

    by_cycle = {cycle.cycle: cycle for cycle in cycles}
    upper, expanded, optimal = 0, 0, True
    sends = []
    for group in _cycle_components(cycles, events_for):
        group_rows = [by_cycle[key] for key in group]
        if not any(row.possible_events for cycle in group_rows for row in (cycle.early, cycle.active_late)):
            continue
        targets = {event for c in group_rows for row in (c.early, c.active_late) for event in events_for(row)}
        if len(group_rows) > 256 or expanded >= max_search_states:
            # All-silent is feasible. One message per cycle is still an
            # upper bound when branching would exceed the work allowance.
            upper += min(len(targets), len(group_rows))
            optimal = False
            continue
        required, events, covers, class_options, send_options = _cover_columns(group_rows, events_for)
        result = maximize_exact_cover(required, events, covers, max_states=max_search_states - expanded)
        if result.status == "INFEASIBLE" or result.upper is None:
            raise ValueError("QUIET_POLICY_MISSING_FROM_INFORMATION_CAPACITY")
        expanded += result.expanded_states
        upper += result.upper
        optimal &= result.status == "OPTIMAL"
        if result.selected is None:
            continue
        policy = {(phase, label): action for key in result.selected if key in class_options
                  for phase, label, action in (class_options[key],)}
        selected = {cycle: (slot, event) for key in result.selected if key in send_options
                    for cycle, slot, event in (send_options[key],)}
        for cycle in group_rows:
            early, late = cycle.early, cycle.active_late
            action = early if policy[5, early.information_class] else (
                late if policy[6, late.information_class] else None)
            decision = selected.get(cycle.cycle)
            if ((action is None) != (decision is None)
                    or (decision is not None and (decision[0] != action.slot or decision[1] not in action.possible_events))):
                raise ValueError("INFORMATION_CAPACITY_INVALID_WITNESS")
        if len(selected) != result.lower:
            raise ValueError("INFORMATION_CAPACITY_INVALID_WITNESS")
        sends.extend({"cycle": cycle, "slot": slot, "group": event} for cycle, (slot, event) in sorted(selected.items()))
    if len({row["group"] for row in sends}) != len(sends) or not len(sends) <= upper:
        raise ValueError("INFORMATION_CAPACITY_INVALID_WITNESS")
    return {"status": "OPTIMAL" if optimal else "OPEN", "lower": len(sends), "upper": upper,
            "expanded_states": expanded, "optimistic_witness_sends": sends}
