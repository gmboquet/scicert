"""Preregistered discrimination of a history pair and accuracy of the all-world target."""
from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import VerificationError, require
from ..evidence import affine_worlds, prospective_proxy
from ..numerics.closed_intervals import endpoint
from ..numerics.rational import rational


def check(criterion):
    require(type(criterion) is dict and criterion.keys() == {"histories", "minimum_reading_separation",
            "maximum_target_width"}, "PROXY_ACCURACY_CRITERION")
    names = criterion["histories"]
    require(type(names) is list and len(names) == 2 and all(type(s) is str and 0 < len(s) <= 160 and
            s == s.strip() for s in names) and names[0] != names[1], "PROXY_ACCURACY_PAIR")
    require(rational(criterion["minimum_reading_separation"], 256) > 0 and
            rational(criterion["maximum_target_width"], 256) >= 0, "PROXY_ACCURACY_LIMITS")


def _target_intervals(row):
    if row["result_kind"] == prospective_proxy.EXACT:
        return row["identified_target_intervals"]
    return row["target_enclosure_intervals"]


def preregister(criterion, fit):
    prediction = fit["prediction"]
    histories = criterion["histories"]
    baseline = fit["baseline_finding"]["worlds"]
    require(all(name in baseline and name in prediction["worlds"] for name in histories), "PROXY_ACCURACY_UNKNOWN_HISTORY")
    supports = {}
    for name in histories:
        row = prediction["worlds"][name]
        before = baseline[name]
        witness = None
        if not _target_intervals(before):
            original = "excluded"
        elif before["result_kind"] == prospective_proxy.EXACT:
            original, witness = "attainable", "exact-baseline-target"
        elif row["result_kind"] == prospective_proxy.EXACT and row["reading_center_support"]:
            original, witness = "attainable", "exact-predicted-reading"
        else:
            original = "permitted-by-outer-enclosure"
        supports[name] = {"dynamics": row["dynamics"], "original_fit": original, "prediction_kind": row["result_kind"],
                          "original_fit_witness": witness, "reading_center_support": row.get("reading_center_support")}
    margin, met = None, None
    if any(row["original_fit"] == "excluded" for row in supports.values()):
        comparison = "history-absent-from-original-fit"
    else:
        pair = next((p for p in prediction["discrimination"]["pairs"] if set(p["worlds"]) == set(histories)), None)
        require(pair is not None, "PROXY_ACCURACY_PAIR_PROJECTION")
        comparison = pair["status"]
        exact = all(row["prediction_kind"] == prospective_proxy.EXACT for row in supports.values())
        if comparison == "disjoint":
            margin = pair["separation_margin_lower_bound"]
            if endpoint(margin) >= rational(criterion["minimum_reading_separation"], 256):
                comparison, met = "guaranteed-minimum-separation", True
            elif exact:
                comparison, met = "attainable-separation-below-minimum", False
            else:
                comparison = "separation-lower-bound-below-minimum"
        elif comparison == "overlapping-attainable-readings":
            margin, met = "0/1", False
        elif comparison == "unresolved-overlapping-enclosures":
            margin = "0/1"
        else:
            require(comparison == "unresolved-calibration-coverage", "PROXY_ACCURACY_PAIR_PROJECTION")
    return {"criterion": criterion, "criterion_digest": digest(criterion), "histories": supports,
            "reading_units": "canonical-registered-instrument-output", "pair_scope": "adopted-history-pair",
            "separation_status": comparison, "separation_margin_lower_bound": margin, "minimum_separation_met": met}


def _compatibility(row):
    if not row or row["result_kind"] == "unresolved":
        return "unresolved"
    if row["target_compatibility"] == "excluded" or row["center_comparison"] == "outside-predicted-support":
        return "excluded"
    # An attainable reading support supplies a physical history even when the
    # target at that history still requires an outer numerical bound.
    if row["target_compatibility"] == "attainable-with-shared-witness" or row["center_comparison"] == "inside-attainable-support":
        return "compatible"
    return "permitted-by-outer-enclosure"


def _released_pair(registered, followup):
    evidence = {name: _compatibility(followup.get("worlds", {}).get(name)) for name in registered["histories"]}
    outcomes = set(evidence.values())
    distinguished, survivor = None, None
    if registered["separation_status"] == "history-absent-from-original-fit":
        status, distinguished = "history-absent-before-release", False
    elif outcomes == {"compatible", "excluded"}:
        survivor = next(name for name, outcome in evidence.items() if outcome == "compatible")
        excluded = next(name for name, outcome in evidence.items() if outcome == "excluded")
        if registered["histories"][excluded]["original_fit"] == "attainable":
            status, distinguished = "exactly-one-history-compatible", True
        else:
            status = "excluded-history-original-feasibility-unresolved"
    elif outcomes == {"excluded"}:
        status, distinguished = "both-histories-excluded", False
    elif outcomes == {"compatible"}:
        status, distinguished = "both-histories-compatible", False
    elif "unresolved" in outcomes:
        status = "unresolved-history-comparison"
    else:
        status = "outer-enclosure-inconclusive"
    return {"histories": evidence, "status": status, "distinguished": distinguished, "compatible_history": survivor}


def _target(followup, maximum):
    kind = followup["result_kind"]
    report = {"scope": "all-registered-worlds", "target_units": "canonical-registered-target-coordinate",
              "result_kind": kind, "span": None, "span_kind": None, "nonempty_established": None,
              "width_within_limit": None, "useful_nonempty_target_established": None}
    if kind == "unresolved":
        return {**report, "status": "unresolved-target", "diagnostic": followup.get("diagnostic")}
    exact = kind == prospective_proxy.EXACT
    intervals = _target_intervals(followup)
    if not intervals:
        return {**report, "status": "empty-target-set" if exact else "empty-target-enclosure",
                "nonempty_established": False, "useful_nonempty_target_established": False}
    lo, hi = intervals[0][0], intervals[-1][1]
    width = endpoint(hi) - endpoint(lo)
    within = width <= maximum
    report.update(span_endpoints=[lo, hi], span_kind="exact" if exact else "upper-bound",
                  width_within_limit=within)
    try:
        report["span"] = affine_worlds._wire_fraction(width, Budget())
    except VerificationError as error:
        if error.code != "STRING_LIMIT":
            raise
        # The exact endpoint difference still fixes the span and the threshold
        # comparison even if its reduced fraction exceeds the wire string limit.
        report["span_encoding"] = "upper-endpoint-minus-lower-endpoint"
    if exact:
        return {**report, "status": "useful-exact-target" if within else "exact-target-too-wide",
                "nonempty_established": True, "useful_nonempty_target_established": within}
    rows = followup["worlds"].values()
    witnessed = [_target_intervals(w) for w in rows if w["result_kind"] == prospective_proxy.EXACT
                 and _target_intervals(w)]
    nonempty = bool(witnessed) or any(_compatibility(w) == "compatible" for w in rows)
    report["nonempty_established"] = True if nonempty else None
    if within and nonempty:
        return {**report, "status": "useful-width-certified-by-enclosure", "useful_nonempty_target_established": True}
    if within:
        return {**report, "status": "enclosure-within-limit-nonemptiness-unresolved"}
    if witnessed and max(endpoint(v[-1][1]) for v in witnessed) - min(endpoint(v[0][0]) for v in witnessed) > maximum:
        return {**report, "status": "attained-targets-exceed-width-limit", "useful_nonempty_target_established": False}
    return {**report, "status": "enclosure-too-wide-to-certify-accuracy"}


def assess(registered, followup, issued_fit):
    criterion = registered["criterion"]
    pair = _released_pair(registered, followup)
    target = _target(followup, rational(criterion["maximum_target_width"], 256))
    checks = (registered["minimum_separation_met"], pair["distinguished"], target["useful_nonempty_target_established"])
    status = "not-met" if False in checks else "inconclusive" if None in checks else "met-model-conditional"
    return {"criterion": criterion, "criterion_digest": registered["criterion_digest"], "registered_fit": issued_fit,
            "released": followup["released"], "issued_pair": registered, "released_pair": pair, "target_accuracy": target,
            "status": status, "threshold_authority": "host-preregistered-criterion",
            "thresholds_kernel_checked": False, "causal_identification_established": False, "promotion_authorized": False}
