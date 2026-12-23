"""Recompute compatible explanations and admissible actions after every returned attempt."""
import csv
from io import StringIO

from scicert.core.codec import raw_digest
from ..exact_wire import parse_rational
from . import encoded
from .balance import require
from .inverse import exact
from .survey_choice import choose, initial


def update(plan, expected, supplied, asset, study):
    require(encoded(expected) == encoded(supplied) and expected["choice"]["tied"],
            "Freeze an informative and permissible choice before admitting outcomes", study)
    raw = asset(plan["outcomes"], study)
    try:
        rows = list(csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True))
    except (UnicodeError, csv.Error) as exc:
        raise ValueError("Invalid ordered attempt record") from exc
    header = "attempt,placement,lineage,finished_s,outcome,unit,value".split(",")
    require(2 <= len(rows) <= 1+len(plan["placements"]) and rows[0] == header,
            "Use a nonempty ordered survey log", study)
    history, attempts = [], set()
    state = initial(plan)
    for row in rows[1:]:
        require(len(row) == len(header), "Invalid survey row width", study)
        attempt, name, group, time, outcome, unit, value = row
        require(name in state["tied"] and attempt.strip() == attempt and attempt and attempt not in attempts,
                "Repeated attempt or selection outside the current recommendation set", study)
        attempts.add(attempt)
        spec = plan["placements"][name]
        finish = parse_rational(time)
        require(unit == plan["readout_unit"] and group == spec["lineage"]
                and finish >= state["options"][name]["finish_s"]
                and max(finish.numerator.bit_length(), finish.denominator.bit_length()) <= 96,
                "Different support, measurement unit, dependence group or clock", study)
        require((outcome == "measured" and value) or (outcome == "missing" and not value),
                "Use one exact reading or an explicit missing outcome", study)
        late = finish > min(plan["deadline_s"], spec["expires_s"])
        retained = state["active"]
        if outcome == "measured":
            y = parse_rational(value)
            if not late:
                retained = [k for k in retained if spec["readings"][k][0] <= y <= spec["readings"][k][1]]
        after = choose(plan, retained, set(state["used_lineages"]) | {group}, finish,
                       state["remaining_cost"] - spec["cost"], state["remaining_exposure"] - spec["exposure"])
        history.append(dict(attempt=attempt, placement=name, lineage=group, finished_s=finish,
                            outcome=outcome, value=value or None, late=late, prior=state["active"],
                            remaining=retained, next_tied=after["tied"], reason=after["reason"],
                            remaining_cost=after["remaining_cost"], remaining_exposure=after["remaining_exposure"]))
        state = after
    return exact(dict(profile=expected["profile"], status=state["status"], use=plan["use"], design=plan,
                      frozen_issue_sha256=raw_digest(encoded(expected)), attempts=history, choice=state,
                      field_action_authorized=False, scope=expected["scope"]))
