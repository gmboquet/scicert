"""Evaluator-only paired contrast on a fixed population of unseen investigations.

The evaluator independently retains the design digest before transfer and
the history digest in the custody journal after the cycles. Hashes establish
correspondence only. This reducer cannot authenticate a custodian, establish
that the declared ancestry is complete, or disclose results to the editor.
"""
from __future__ import annotations

from .assurance import _is_digest
from .ast import LanguageError
from .compiler import canonical, decode_json, digest

DESIGN = "scicert-investigation-transfer-design/1"
HISTORY = "scicert-investigation-transfer-history/1"
FORMAT = "scicert-private-investigation-transfer/1"
CYCLE = "scicert-private-cycle/1"
_ARMS = ("baseline", "revised")
_LIMITS = ("limit", "memory_limit", "slots")
_USAGE = {"work": "limit", "memory": "memory_limit", "attempts": "slots"}
_CASE = ("question", "policy", "registration", "issue_utc_s")
_MEMBER = ("member", "information", "evidence", "ancestry")
_WINS = ("BASELINE_BETTER", "REVISED_BETTER")
_VERDICTS = (*_WINS, "TIED", "UNRESOLVED")


def _need(ok, code, message):
    if not ok:
        raise LanguageError("TRANSFER_" + code, message)


def _natural(n):
    return type(n) is int and n >= 0


def _list(items):
    return type(items) is list and bool(items)


def _pins(values):
    return _list(values) and all(map(_is_digest, values)) and len(set(values)) == len(values)


def _limits(limits):
    _need(type(limits) is dict and limits.keys() == set(_LIMITS)
          and all(_natural(limits[k]) for k in _LIMITS)
          and limits["limit"] > 0 and limits["slots"] > 0, "CAPACITY",
          "Freeze work, memory and attempt limits for both procedures.")


def _procedures(pair):
    _need(type(pair) is dict and pair.keys() == set(_ARMS) and all(map(_is_digest, pair.values())),
          "PROCEDURE", "Seal both the unchanged baseline and the revised procedure.")


def _cycle(report):
    _need(type(report) is dict and report.get("format") == CYCLE
          and _list(report.get("members")) and _is_digest(report.get("trial"))
          and report.get("identity") == digest({k: v for k, v in report.items() if k != "identity"}),
          "HISTORY", "Use the complete sealed private cycle, including all attempts and failures.")
    _procedures(report.get("procedures"))
    _need(_natural(report.get("selected_at")) and _natural(report.get("issue_utc_s"))
          and _natural(report.get("completed_at"))
          and report["selected_at"] < report["issue_utc_s"] <= report["completed_at"], "FREEZE",
          "Select the policy and every opportunity strictly before issue.")
    return report["identity"]


def history_pin(development, transfers):
    """Identity of the complete ordered history, including the development boundary."""
    _need(_list(development) and _list(transfers), "HISTORY",
          "Retain development followed by at least one independent transfer cycle.")
    canonical([development, transfers])
    before, after = ([_cycle(r) for r in group] for group in (development, transfers))
    _need(_pins(before + after) and _pins([r["trial"] for r in development + transfers]), "REPLAY",
          "A cycle or trial cannot be counted twice.")
    for key in ("seal", "assessment"):
        pins = [m[key] for r in development + transfers for m in r["members"]
                if type(m) is dict and _is_digest(m.get(key))]
        _need(len(pins) == len(set(pins)), "REPLAY",
              "A sealed issue or assessment cannot serve a second opportunity.")
    return digest({"format": HISTORY, "development": before, "transfers": after})


def _roster(report):
    """Prospective fields only. Every selected inventory remains in the denominator."""
    members = []
    for row in report["members"]:
        _need(type(row) is dict, "MEMBER", "Retain each selected opportunity, including unavailable ones.")
        members.append({k: row.get(k) for k in _MEMBER})
    return {**{k: report.get(k) for k in _CASE}, "members": members}


def _frozen_materials(row):
    return {row["member"], row["information"], row["evidence"], *row["ancestry"]}


def _realizations(reports):
    """Compare completed acquisitions against every other opportunity in either order.

    The validated roster stays prospective. A location or group committed in
    advance may reappear in its own completion. Shared frozen context within
    one population alone is not a second use of a realized measurement.
    """
    seen, realized = set(), set()
    for report in reports:
        for row in report["members"]:
            frozen = _frozen_materials(row)
            pins = row.get("realized_ancestry", [])
            if "realized_ancestry" in row:
                _need(type(pins) is list and all(map(_is_digest, pins)) and pins == sorted(set(pins))
                      and (pins or row["status"] == "UNAVAILABLE"), "ANCESTRY",
                      "Retain sorted unique acquisition pins, including any partial unavailable acquisition.")
            # Compare before inserting this member. An earlier completion can
            # collide with a later commitment, or vice versa. Even a failed slot
            # can have acquired material that must never count as fresh again.
            _need(seen.isdisjoint(pins) and realized.isdisjoint(frozen), "REUSE",
                  "An acquired observation, alias, group, location or parent crosses opportunities.")
            seen.update(frozen)
            seen.update(pins)
            realized.update(pins)
    return realized


def _materials(case):
    _need(type(case) is dict and case.keys() == {*_CASE, "members"}
          and all(_is_digest(case[k]) for k in ("question", "policy", "registration"))
          and _natural(case["issue_utc_s"]) and _list(case["members"]),
          "POPULATION", "Bind a nonempty registered population to its question, policy and issue.")
    materials = set()
    members = set()
    for row in case["members"]:
        _need(type(row) is dict and row.keys() == set(_MEMBER)
              and all(_is_digest(row[k]) for k in ("member", "information", "evidence"))
              and _pins(row["ancestry"]), "MEMBER",
              "Commit an inventory, available information, assessment evidence and full ancestry.")
        _need(row["information"] != row["evidence"], "EXPOSED",
              "A protected assessment cannot be the prediction information.")
        _need(row["member"] not in members, "POPULATION", "Count each registered opportunity exactly once.")
        members.add(row["member"])
        materials.update(_frozen_materials(row))
    return materials


def transfer_design(development, population, *, procedures, frozen_at, limits):
    """Build the exact prospective statement for independent adoption before fresh selection.

    Each population row contains question, policy, registration, issue_utc_s
    and ordered members with member, information, evidence and ancestry pins.
    Supply blinded commitments only. The host must have selected and sealed
    the complete opportunity roster independently of procedure performance.
    """
    _need(_list(development) and _list(population), "POPULATION",
          "Freeze a nonempty development history and at least one fresh question.")
    canonical([development, population, procedures, frozen_at, limits])
    _procedures(procedures)
    _limits(limits)
    before = [_cycle(r) for r in development]
    _need(_pins(before) and _pins([r["trial"] for r in development]), "REPLAY",
          "Retain each development trial once.")
    _need(procedures == development[-1]["procedures"], "PROCEDURE",
          "Compare the sealed procedures from the selected development cycle.")
    _need(_natural(frozen_at) and max(r["completed_at"] for r in development) < frozen_at, "FREEZE",
          "Freeze the completed development history before seeing any transfer opportunity.")
    questions, registrations, used = set(), set(), set()
    for r in development:
        used.update(_materials(_roster(r)))
        _summary(r, None)
        questions.add(r["question"])
        registrations.add(r["registration"])
    used.update(_realizations(development))
    for case in population:
        materials = _materials(case)
        _need(case["question"] not in questions and case["registration"] not in registrations
              and used.isdisjoint(materials), "REUSE",
              "Choose fresh questions without shared opportunities, observations or ancestry.")
        _need(frozen_at < case["issue_utc_s"], "FREEZE", "Commit both procedures before transfer issue.")
        questions.add(case["question"])
        registrations.add(case["registration"])
        used.update(materials)
    statement = {"format": DESIGN, "development": before, "population": population,
                 "procedures": procedures, "frozen_at": frozen_at, "limits": limits}
    return decode_json(canonical(statement))


def _counters():
    return {"opportunities": 0, "paired": 0, "unavailable": 0, "inconclusive": 0,
            "unchanged": 0, "baseline_failures": 0, "revised_failures": 0,
            **{v.lower(): 0 for v in _VERDICTS}}


def _costs():
    return {name: {"work": 0, "attempts": 0, "peak_memory": 0} for name in _ARMS}


def _arm(name, arm, row, procedure, costs):
    _need(type(arm) is dict and _is_digest(arm.get("identity")) and arm.get("procedure") == procedure
          and arm.get("status") in ("CONDITIONAL", "INCONCLUSIVE", "REFUSED"),
          "PROCEDURE", "Keep each attempt bound to its sealed procedure and actual status.")
    # The pair's inventory is common. If the host also carries arm-level
    # bindings, they must agree with that inventory, including its ancestry.
    _need(all(k not in arm or arm[k] == row[k] for k in _MEMBER)
          and arm.get("exposed", False) is False, "MATCH",
          "Use identical authorized information and independent evidence across arms.")
    cost = arm.get("cost")
    _need(type(cost) is dict, "COST", "Retain work, attempts and memory even on refused issues.")
    limits = {k: cost.get(k) for k in _LIMITS}
    _limits(limits)
    _need(all(_natural(cost.get(k)) and cost[k] <= limits[cap] for k, cap in _USAGE.items())
          and (arm["status"] == "REFUSED" or cost["attempts"] > 0), "COST",
          "Supply nonnegative measured usage within every declared limit.")
    totals = costs[name]
    totals["work"] += cost["work"]
    totals["attempts"] += cost["attempts"]
    totals["peak_memory"] = max(totals["peak_memory"], cost["memory"])
    return limits


def _decision(counts):
    """Require weak dominance everywhere with a strict gain somewhere."""
    if counts["unresolved"]:
        return "INCONCLUSIVE", "UNRESOLVED"
    if counts["unchanged"] == counts["opportunities"]:
        return "NO_CHANGE", "TIED"
    if counts["baseline_better"] and counts["revised_better"]:
        return "TRADEOFF", "UNRESOLVED"
    for verdict in _WINS:
        if counts[verdict.lower()]:
            return "DIRECTIONAL", verdict
    return "TIED", "TIED"


def _summary(report, limits):
    _need(report.get("exposed", False) is False, "EXPOSED", "Protected feedback reached the procedure.")
    counts, costs, pairs = _counters(), _costs(), []
    for row in report["members"]:
        _need(row.get("exposed") is False, "EXPOSED", "Require an unexposed opportunity.")
        arms, status, verdict = row.get("arms"), row.get("status"), row.get("verdict")
        _need(type(arms) is dict and arms.keys() == set(_ARMS)
              and type(row.get("changed")) is bool and verdict in _VERDICTS
              and status in ("PAIRED", "INCONCLUSIVE", "UNAVAILABLE"),
              "PAIR", "Preserve both arms and an explicit disposition for every opportunity.")
        for key in ("seal", "assessment"):
            _need(key in row and (_is_digest(row[key]) or status == "UNAVAILABLE" and row[key] is None),
                  "SEAL", "Retain the sealed issue and private assessment, or record unavailability.")
        for name in _ARMS:
            capacity = _arm(name, arms[name], row, report["procedures"][name], costs)
            if limits is None:
                limits = capacity
            _need(capacity == limits, "CAPACITY", "Match work limits, memory and slots on both arms.")
            counts[name + "_failures"] += int(arms[name]["status"] == "REFUSED")
        eligible = status == "PAIRED" and all(arms[name]["status"] == "CONDITIONAL" for name in _ARMS)
        selected = [arms[name].get("prediction_inputs") for name in _ARMS]
        if any(value is not None for value in selected) and status != "UNAVAILABLE":
            _need(_is_digest(selected[0]) and selected[0] == selected[1], "MATCH",
                  "Both forecasts must use one immutable prediction input selection.")
        _need((eligible and verdict != "UNRESOLVED")
              or (status != "PAIRED" and verdict == "UNRESOLVED"), "PAIR",
              "A failed, incomplete or inconclusive pair cannot supply directional evidence.")
        _need(verdict not in _WINS or row["changed"]
              and report["procedures"]["baseline"] != report["procedures"]["revised"],
              "PAIR", "A no-change control cannot establish directional evidence.")
        counts["opportunities"] += 1
        counts[status.lower()] += 1
        counts[verdict.lower()] += 1
        counts["unchanged"] += int(not row["changed"])
        pairs.append({"member": row["member"], "status": status, "verdict": verdict, "changed": row["changed"],
                      "arms": {name: {"status": arms[name]["status"], "cost": arms[name]["cost"]}
                               for name in _ARMS}})
    status, verdict = _decision(counts)
    return {"question": report["question"], "cycle": report["identity"], "policy": report["policy"],
            "registration": report["registration"], "status": status, "verdict": verdict,
            "counts": counts, "costs": costs, "pairs": pairs}


def compare(development, transfers, *, registration, expected_registration, expected_history):
    """Summarize the entire preselected population for the independent evaluator.

    Both expected pins must come from separate trusted records. Supply private
    cycle results reconstructed by the host, never author-provided ratings.
    Neither history_pin nor this comparison authenticates external evidence.
    """
    development, transfers, registration = decode_json(canonical([development, transfers, registration]))
    _need(type(registration) is dict and registration.get("format") == DESIGN
          and digest(registration) == expected_registration, "REGISTRATION",
          "Use the independently retained pre-outcome design.")
    _need(history_pin(development, transfers) == expected_history, "HISTORY",
          "Supply exactly the ordered cycles retained in the evaluator's journal.")
    plan = transfer_design(development, registration.get("population"), procedures=registration.get("procedures"),
                           frozen_at=registration.get("frozen_at"), limits=registration.get("limits"))
    _need(digest(plan) == expected_registration, "REGISTRATION",
          "The development history or registered procedure changed.")
    _need(len(transfers) == len(plan["population"]), "POPULATION",
          "Account for the full transfer population, including incomplete opportunities.")
    prior = [_summary(r, None) for r in development]
    questions, counts, costs = [], _counters(), _costs()
    for case, report in zip(plan["population"], transfers, strict=True):
        _need(report["procedures"] == plan["procedures"], "PROCEDURE",
              "Use the sealed baseline and revision throughout transfer.")
        _need(report["selected_at"] > plan["frozen_at"], "FREEZE",
              "Freeze both procedures before any fresh selection.")
        _need(digest(_roster(report)) == digest(case), "POPULATION",
              "Keep the registered question, policy, opportunity order and blinded evidence unchanged.")
        summary = _summary(report, plan["limits"])
        questions.append(summary)
        for key, amount in summary["counts"].items():
            counts[key] += amount
        for name, totals in summary["costs"].items():
            for key, amount in totals.items():
                current = costs[name][key]
                costs[name][key] = max(current, amount) if key == "peak_memory" else current + amount
    _realizations(development + transfers)
    status, verdict = _decision(counts)
    result = {
        "format": FORMAT, "registration": expected_registration, "history": expected_history,
        "procedures": plan["procedures"], "limits": plan["limits"],
        "development": prior, "questions": questions, "question_count": len(questions),
        "complete_questions": sum(q["counts"]["unresolved"] == 0 for q in questions),
        "counts": counts, "costs": costs, "status": status, "verdict": verdict,
        "scope": "private matched contrast on the registered finite population only",
        "authority": {"external_authentication_established": False, "feedback_authorized": False,
                      "promotion_authorized": False, "scientific_qualification": False,
                      "generalization_established": False, "rsi_eligibility": False},
    }
    return decode_json(canonical({**result, "identity": digest(result)}))
