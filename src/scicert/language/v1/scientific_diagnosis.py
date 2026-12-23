"""Conditional sensitivity of released scientific comparisons."""

from fractions import Fraction

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import digest

from .exact_wire import format_rational, parse_rational
from .investigation import Investigation
from .scientific_discrepancy import _gap, _q, need
from .studies.diagnosis import CHANNELS

FORMAT = "scicert-development-sensitivity/1"
RESULT = "scicert-development-diagnosis/1"
COORDINATES = ("field", "site", "unit", "clock", "start", "end")


def _fields(row, fields):
    need(type(row) is dict and row.keys() == fields, "Use the declared development diagnostic fields")
    return row


def _label(value):
    need(type(value) is str and 0 < len(value) <= 256 and value.isprintable() and value == value.strip(),
         "Use a bounded development label")
    return value


def _band(value):
    if value is None:
        return None
    need(type(value) is list and len(value) == 2, "Supply two exact closed-band endpoints")
    low, high = (_q(parse_rational(x)) for x in value)
    need(low <= high, "Supply ordered closed-band endpoints")
    return low, high


def _wire(value):
    if value is None:
        return None
    if type(value) is tuple:
        return [format_rational(x) for x in value]
    return format_rational(value)


def _versions(value):
    _fields(value, set(CHANNELS))
    need(all(is_pin(value[key]) for key in CHANNELS), "Bind each error channel to its exact development version")
    return value


def _support(row):
    _fields(row, set(COORDINATES))
    for key in ("field", "site", "unit", "clock"):
        _label(row[key])
    need(type(row["start"]) is type(row["end"]) is int and
         -(2**63) <= row["start"] <= row["end"] < 2**63, "Match a bounded observation window")
    return row


def _effect(band, rule):
    if band is None or rule is None:
        return None
    sense, target = rule
    lo, hi = band
    if sense == "at_or_below":
        lo, hi, target = -hi, -lo, -target
    if lo >= target:
        return ["fires"]
    if hi < target:
        return ["quiet"]
    return ["quiet", "fires"]


def _difference(left, right):
    if left is None or right is None:
        return None
    return left[0] - right[1], left[1] - right[0]


def _compare(prediction, measurement, threshold, unresolved):
    # Signed reading minus prediction, with all dependencies between endpoints left open.
    gap = _gap(prediction, measurement)
    disposition = ("OPEN" if unresolved or gap is None else
                   "SEPARATED_UNDER_DECLARED_BOUNDS" if gap else "MARGINAL_OVERLAP")
    return {"disposition": disposition, "prediction": _wire(prediction), "measurement": _wire(measurement),
            "residual_measurement_minus_prediction": _wire(_difference(measurement, prediction)),
            "gap": _wire(gap), "predicted_decision": _effect(prediction, threshold),
            "observed_decision": _effect(measurement, threshold)}


def _hypothesis(item, versions, baseline, threshold, baseline_gap):
    _fields(item, {"id", "versions", "prediction", "measurement", "open", "diagnostic",
                   "component", "discriminator"})
    ident = _label(item["id"])
    updated = _versions(item["versions"])
    changed = [key for key in CHANNELS if updated[key] != versions[key]]
    need(changed, "Hold all other channel versions fixed and identify which channels change")
    prediction, measurement = (_band(item[key]) for key in ("prediction", "measurement"))
    need(("measurement" in changed or measurement == baseline[1]) and
         (changed != ["measurement"] or prediction == baseline[0]),
         "A measurement intervention may only change the reported reading unless another channel changes jointly")
    guards = item["open"]
    need(type(guards) is list and len(guards) <= 16 and len(set(map(_label, guards))) == len(guards),
         "Keep each open premise once")
    diagnostic = _label(item["diagnostic"])
    component = _fields(item["component"], {"support", "change"})
    component_bounds = _band(component["change"])
    discriminator = _fields(item["discriminator"], {"support", "expected"})
    expected = _band(discriminator["expected"])
    result = _compare(prediction, measurement, threshold, guards)
    active_gap = _gap(prediction, measurement)
    reduction = None if guards or baseline_gap is None or active_gap is None else baseline_gap - active_gap
    result.update(id=ident, channels=changed, kind="single" if len(changed) == 1 else "joint",
                  versions=item["versions"], open=guards, diagnostic=diagnostic, gap_reduction=_wire(reduction),
                  component={"support": _support(component["support"]), "predicted_change": _wire(component_bounds)},
                  discriminator={"support": _support(discriminator["support"]), "expected": _wire(expected),
                                 "reject_if": None if expected is None else "independent_matched_band_is_disjoint"})
    return result, reduction


def diagnose(view, document, *, decision, field=None, site=None, start=None, end=None):
    """Rank a frozen exposed-development document at one exact released comparison."""
    need(type(view) is Investigation and view.comparison_audience == "exposed-development"
         and type(decision) is str and bool(decision), "Select one exposed development decision")
    comparison = view.ask("discrepancy", decision, field=field, site=site, start=start, end=end)["view"]
    raw = _fields(document, {"format", "audience", "closure", "decision", "comparison_sha256",
                             "versions", "threshold", "hypotheses"})
    need(raw["format"] == FORMAT and raw["audience"] == "exposed-development" and
         raw["closure"] == view.closure and raw["decision"] == comparison["decision"]
         and is_pin(raw["comparison_sha256"]), "Select the exact released development decision and source closure")
    matches = [row for row in comparison["rows"] if row["comparison_sha256"] == raw["comparison_sha256"]]
    need(len(matches) == 1, "Select one exact exposed comparison, including unit, clock and support")
    row = matches[0]
    versions = _versions(raw["versions"])
    threshold = raw["threshold"]
    if threshold is not None:
        rule = _fields(threshold, {"sense", "value"})
        need(rule["sense"] in ("at_or_above", "at_or_below"), "Use an inclusive threshold on the selected observable")
        threshold = rule["sense"], _q(parse_rational(rule["value"]))
    bands = tuple(_band(row[key]) for key in ("prediction_support", "measurement_band"))
    baseline = _compare(*bands, threshold, row["missing"])
    baseline["open"] = row["missing"]
    base_gap = _gap(*bands) if not row["missing"] else None
    hypotheses = raw["hypotheses"]
    need(type(hypotheses) is list and len(hypotheses) <= 32, "Use at most 32 frozen development hypotheses")
    evaluations = [_hypothesis(item, versions, bands, threshold, base_gap) for item in hypotheses]
    ids = [result["id"] for result, _ in evaluations]
    need("baseline" not in ids and len(set(ids)) == len(ids), "Name each nonbaseline hypothesis uniquely")
    # The screening order is conditional and gives neither likelihood nor experimental credit.
    order = {"MARGINAL_OVERLAP": 0, "OPEN": 1, "SEPARATED_UNDER_DECLARED_BOUNDS": 2}
    evaluations.sort(key=lambda item: (order[item[0]["disposition"]], item[1] is None,
                                       -(item[1] or Fraction(0)), item[0]["id"]))
    ranked = [result for result, _ in evaluations]
    for candidate in ranked:
        previous, after = (r["predicted_decision"] for r in (baseline, candidate))
        candidate["decision_possibility_change"] = (None if previous is None or after is None else
            {"gained": sorted(set(after) - set(previous)), "lost": sorted(set(previous) - set(after))})
        candidate["discriminator_sha256"] = digest({"comparison": raw["comparison_sha256"],
                                                   "hypothesis": candidate["id"], "versions": candidate["versions"],
                                                   "component": candidate["component"],
                                                   "discriminator": candidate["discriminator"]})
    active = [r for r in ranked if r["disposition"] != "SEPARATED_UNDER_DECLARED_BOUNDS"]
    singleton = {r["channels"][0] for r in ranked if r["kind"] == "single"}
    unexamined = [key for key in CHANNELS if key not in singleton]
    has_joint = any(r["kind"] == "joint" for r in ranked)
    return {"format": RESULT, "audience": "exposed-development", "closure": raw["closure"],
            "decision": raw["decision"], "comparison_sha256": raw["comparison_sha256"],
            "sensitivity_sha256": digest(document), "support": {key: row[key] for key in COORDINATES},
            "source_path": row["path"], "threshold": raw["threshold"], "baseline_versions": versions,
            "baseline": baseline, "ranked": ranked, "possible": [r["id"] for r in active],
            "unexamined_channels": unexamined, "joint_alternatives": "DECLARED" if has_joint else "OPEN",
            "underdetermination": "OPEN", "improvement_credit": False, "promotion_authorized": False,
            "next_measurement": {"status": "DESIGN_REQUIRED",
                                 "candidates": [dict(r["discriminator"], hypothesis=r["id"]) for r in active]}}


def select_discriminating_measurement(report, plan, *, supports):
    """Screen compiled survey placements whose readouts match all enrolled hypotheses."""
    from .studies.inverse import exact
    from .studies.survey_choice import choose

    need(report.get("format") == RESULT and report.get("audience") == "exposed-development",
         "Use a released development diagnostic")
    alternatives = {r["id"]: r for r in report["ranked"] if r["id"] in report["possible"]}
    if report["baseline"]["disposition"] != "SEPARATED_UNDER_DECLARED_BOUNDS":
        alternatives["baseline"] = {**report["baseline"], "discriminator": {
            "support": report["support"], "expected": report["baseline"]["prediction"]}}
    active = sorted(alternatives.keys() & plan["worlds"].keys())
    need(type(supports) is dict and supports.keys() == plan["placements"].keys(),
         "Match the physical scope of every proposed native placement")
    placements, unmatched = {}, []
    for name, placement in plan["placements"].items():
        support = _support(supports[name])
        if support["unit"] == plan["readout_unit"] and all(
            support == alternatives[key]["discriminator"]["support"]
            and _band(alternatives[key]["discriminator"]["expected"]) == tuple(placement["readings"][key])
            for key in active
        ):
            placements[name] = placement
        else:
            unmatched.append(name)
    choices = {key: tuple(alternatives[key]["predicted_decision"] or ("open",)) for key in active}
    use = "decision" if len(set(choices.values())) > 1 else "physical_discrimination"
    worlds = choices if use == "decision" else {name: name for name in active}
    screening = choose({**plan, "worlds": worlds, "placements": placements}, active, set(), plan["start_s"],
                       plan["budget"], plan["exposure_limit"])
    return exact({"diagnostic_sha256": digest(report), "plan_sha256": digest(exact(plan)),
                  "supports_sha256": digest(supports), "purpose": use, "unmatched_placements": sorted(unmatched),
                  "uncovered": sorted(alternatives.keys() - set(active)), "choice": screening})


def render(report):
    lines = [report["decision"], "Baseline  " + report["baseline"]["disposition"]]
    for item in report["ranked"]:
        sensor = item["discriminator"]["support"]
        lines.extend([f'{item["id"]}  {", ".join(item["channels"])}  {item["disposition"]}',
                      f'  Gap reduction  {item["gap_reduction"] or "open"}',
                      f'  {item["diagnostic"]}',
                      f'  Match {sensor["field"]} at {sensor["site"]}',
                      "  Falsifying reading  " + (item["discriminator"]["reject_if"] or "open")])
    lines.append("Unexamined channels  " + (", ".join(report["unexamined_channels"]) or "none"))
    lines.append("Cause remains open. Independent measurement design is required.")
    return "\n".join(lines)
