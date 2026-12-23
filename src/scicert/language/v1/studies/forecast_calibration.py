"""Marginal simultaneous prediction for a fresh six-hour path, conditional on exchangeability."""
from fractions import Fraction as Q
from scicert.core.budget import Budget
from scicert.core.codec import raw_digest
from scicert.numerics.uncertainty_calibration import block_calibration_rank, interval_containment_score

from ..compiler import digest
from ..physical_source import _text
from ..questions import semantic_tree
from . import portable
from .balance import require, wire
from .experiment import fields
from .forecast_data import _ID, _identity, _need, _pin, _quantity, _rows, _stamp
from .workflow import literal


HEADER = ("block", "site", "partition", "issue_s", "issued_s", "available_s", "lead_h", "forecast_m3_s",
          "observed_m3_s", "observed_radius_m3_s", "policy_sha256", "forecast_sha256", "measurement_sha256")


def _scores(raw, cutoff, policy, excluded, partitions):
    groups, roster, traces, observed, stations = {}, set(), {}, {}, set()
    work = Budget()
    for row, _ in _rows(raw, HEADER, 60000):
        _need(all(_ID.fullmatch(row[k]) for k in ("block", "site", "partition")), "Invalid donor identity")
        key, site, partition = map(_identity, (row["block"], row["site"], row["partition"]))
        issue, issued, available = map(_stamp, (row["issue_s"], row["issued_s"], row["available_s"]))
        _need(key.strip() and site.strip() and partition.strip() and site not in excluded and partition not in partitions,
              "Calibration requires distinct earlier donor blocks outside the evaluation partitions")
        _need(issued <= issue and issue+21600 <= available < cutoff and _pin(row["policy_sha256"]) == policy,
              "Calibration must predate the roster and use the frozen issuance policy")
        forecast, measurement = _pin(row["forecast_sha256"]), _pin(row["measurement_sha256"])
        _need(forecast != measurement and forecast not in observed and measurement not in traces,
              "Prediction and observation must be separate originals")
        identity = (site, partition, issue, issued, forecast)
        if key not in groups:
            _need(partition not in roster and site not in stations, "Only one calibration path per independent partition")
            roster.add(partition)
            stations.add(site)
            groups[key] = identity, {}
        metadata, values = groups[key]
        _need(metadata == identity and traces.setdefault(forecast, key) == key
              and observed.setdefault(measurement, key) == key, "Reused or inconsistent block lineage")
        lead = row["lead_h"]
        _need(lead in {"1", "2", "3", "4", "5", "6"} and lead not in values, "Repeated or invalid hourly lead")
        centre, value, error = map(_quantity, (row["forecast_m3_s"], row["observed_m3_s"],
                                              row["observed_radius_m3_s"]))
        values[lead] = interval_containment_score((centre, centre), (value - error, value + error), Q(1), budget=work)
    _need(groups and all(len(items) == 6 for _, items in groups.values()),
          "Preserve all six hours of every independent block")
    return sorted(max(items.values()) for _, items in groups.values())


def cutoff_record(scores, alpha):
    """The extra order statistic is infinity. Never clamp a missing rank to the maximum."""
    n = len(scores)
    rank = block_calibration_rank(n, alpha)
    return {"method": "split_conformal_max_absolute_hourly_error", "blocks": n,
            "miscoverage": wire(alpha), "coverage_lower_bound": wire(1-alpha) if rank <= n else None, "rank": rank,
            "radius_m3_s": wire(scores[rank-1]) if rank <= n else None,
            "status": "CONDITIONAL_PATH_COVERAGE" if rank <= n else "OPEN_CALIBRATION_SIZE",
            "scope": "one_new_six_hour_path_marginally_not_all_sites_issues_or_selected_alerts",
            "premises": ["exchangeable_whole_paths", "fixed_prediction_procedure_before_calibration",
                         "complete_eligible_roster", "measurement_errors_cover", "authentic_issue_and_availability"],
            "within_path_dependence": "unrestricted", "assumptions_verified": False}


def load(node, model, props, basins, cycles, original, reserved, asset):
    policy = digest({"source": model.source_sha256,
                     "forecast": {k: semantic_tree(props[k]) for k in (
                         "reference", "setting", "step", "refinements", "alert_probability", "weather")},
                     "allowances": {m["name"]: semantic_tree(m["value"]) for m in props["flow_bounds"]["members"]
                                    if m["name"] != "calibration"}})
    if "campaign" in props:
        policy = digest({"policy": policy, "campaign": semantic_tree(props["campaign"])})
    if "warning" in props:
        policy = digest({"policy": policy, "warning": semantic_tree(props["warning"])})
    if "processes" in props:
        policy = digest({"policy": policy, "processes": semantic_tree(props["processes"]),
                         "eligibility": {s: b["origin"]["processes"] for s,b in basins.items()}})
    if "basins" in props and props["basins"].kind != "string":
        policy = digest({"policy": policy, "regional": semantic_tree(props["basins"]),
                         "designs": {site: b["origin"]["design"] for site, b in basins.items()}})
    if node.kind == "string":
        require(_text(node) == "open", "Use a calibration original or mark it open", node)
        return {"status": "OPEN_CALIBRATION", "policy": policy, "radius_m3_s": None}
    spec = fields(node, "source sha256 alpha exchangeability")
    path = _text(spec["source"])
    require(portable.valid_path(path) and path.endswith(".csv") and path.casefold() not in
            {item.casefold() for item in reserved}, "Use a distinct prior calibration CSV", spec["source"])
    require(spec["alpha"].kind in {"number", "binary"}, "Use a rational fraction", spec["alpha"])
    alpha = Q(literal(spec["alpha"]))
    require(0 < alpha < 1,
            "Specify an exact miscoverage strictly between zero and one", spec["alpha"])
    raw = asset(path, spec["source"])
    pin = raw_digest(raw)
    require(pin == _pin(_text(spec["sha256"])), "Calibration original digest changed", node)
    original[path] = pin
    excluded = {_identity(site) for site in basins}
    partitions = {_identity(basin["origin"]["partition"]) for basin in basins.values()}
    for basin in basins.values():
        for stage in ("training_sites", "calibration_sites", "selection_sites"):
            for site, partition in basin["origin"][stage].items():
                excluded.add(_identity(site))
                partitions.add(_identity(partition))
    scores = _scores(raw, cycles[0], policy, excluded, partitions)
    return {**cutoff_record(scores, alpha), "source": pin, "policy": policy,
            "exchangeability_review": _pin(_text(spec["exchangeability"])),
            "score_digest": digest([wire(q) for q in scores])}


def band(calibration, centres):
    if not calibration.get("radius_m3_s"):
        return {"status": calibration["status"], "bands_m3_s": None}
    width = Q(calibration["radius_m3_s"])
    return {"status": calibration["status"], "calibration": calibration["source"],
            "bands_m3_s": [[wire(max(Q(0), x-width)), wire(x+width)] for x in centres]}
