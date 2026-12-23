"""Issue-time state for a gauged forecast and a matching persistence comparator."""

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.numerics.dated_secant import enclosure
from scicert.numerics.rational import format_q, rational

from .scientific_support import _coordinate, budget, fields, label, need
from .types import unit_info


PROFILE = "dated_secant/1"
REVISION = "latest_ready_at_each_lag/1"


def lower(node, unit):
    row = fields(node, {"format", "revision_policy", "provider", "family", "lag_s", "max_age_s",
                        "curvature_down", "curvature_up", "curvature_basis"})
    selected = {key: label(row[key]) for key in ("format", "revision_policy", "provider",
                                                  "family", "curvature_basis")}
    need(selected["format"] == PROFILE and selected["revision_policy"] == REVISION
         and is_pin(selected["family"]) and is_pin(selected["curvature_basis"]), "SECANT",
         "bind the version rule, gauge family and curvature warrant", node)
    lag = budget(row["lag_s"], positive=True, maximum=31536000)
    age = budget(row["max_age_s"], maximum=31536000)
    need(age < lag, "SECANT", "require distinct observation windows", node)
    need(unit in {"m^3/s", "m"}, "SECANT", "require a gauge in SI stage or discharge units", node)
    for key in ("curvature_down", "curvature_up"):
        value = _coordinate(row[key], list(unit_info(f"({unit})/s^2")[0]))
        need(value >= 0, "SECANT", "curvature caps are nonnegative", row[key])
        selected[key+"_si"] = format_q(value)
    return {**selected, "lag_s": lag, "max_age_s": age}


def _pin(value):
    return raw_digest(canonical(value))


def _reading(row, origin):
    require(type(row) is dict and row.keys() == {"measured", "published", "available", "version",
                                                "original", "bounds_si", "kind"}
            and row["kind"] == "observation" and is_pin(row["original"])
            and all(type(row[x]) is int for x in ("measured", "published", "available", "version"))
            and 0 <= row["measured"] <= row["published"] <= row["available"] <= origin
            and row["version"] >= 1, "SECANT_NOT_AS_OF")
    band = row["bounds_si"]
    require(type(band) is list and len(band) == 2 and rational(band[0]) <= rational(band[1]), "SECANT_READING")
    return row["measured"], row["version"]


def snapshot_statement(policy, ordinal, records):
    """Select the full declared issue-time history, without any verification labels."""
    from .scientific_forecast_exposure import opportunity

    scope = opportunity(policy, ordinal)
    rule = policy["rule"]["secant"]
    stamp = scope["origin_utc_s"]
    require(type(records) is list and len(records) <= 256, "SECANT_ROSTER")
    keys = [_reading(row, stamp) for row in records]
    require(keys == sorted(set(keys)) and len({row["original"] for row in records}) == len(keys),
            "SECANT_DUPLICATE")
    for previous, current in zip(records, records[1:]):
        if previous["measured"] == current["measured"]:
            require((previous["version"] + 1 == current["version"])
                    and previous["published"] <= current["published"]
                    and previous["available"] <= current["available"], "SECANT_REVISION_ORDER")
        else:
            require(current["version"] == 1, "SECANT_INCOMPLETE_HISTORY")
    require(not records or records[0]["version"] == 1, "SECANT_INCOMPLETE_HISTORY")
    start = stamp-rule["lag_s"]-rule["max_age_s"]
    require(all(row["measured"] >= start for row in records), "SECANT_WINDOW")
    return {"format": "scicert-observation-origin/1", "policy_sha256": _pin(policy), **scope,
            "provider": rule["provider"], "family": rule["family"], "location": policy["location"],
            "unit": policy["unit"], "complete_ready_history_from_utc_s": start,
            "records_sha256": _pin(records)}


def availability_statement(snapshot, provider_envelope):
    """The independent observer binds the exact provider statement at the origin."""
    return {"format": "scicert-received-origin/1", "snapshot": _pin(snapshot),
            "provider_envelope": _pin(provider_envelope), "as_of_utc_s": snapshot["origin_utc_s"],
            "complete_ready_history_observed": True}


def issue_rows(policy, ordinal, records):
    """Construct the candidate and control without reading the future or any archive label."""
    snapshot = snapshot_statement(policy, ordinal, records)
    rule = policy["rule"]["secant"]
    at = snapshot["origin_utc_s"]
    target = snapshot["target_utc_s"]

    def select(query):
        return next((r for r in reversed(records) if r["available"] <= query
                     and query-r["measured"] <= rule["max_age_s"]), None)

    def measured(row):
        return row["measured"], *map(rational, row["bounds_si"])

    old, current = select(at-rule["lag_s"]), select(at)
    origin = {"format": PROFILE, "snapshot_sha256": _pin(snapshot),
              "selected": [r["original"] if r is not None else None for r in (old, current)],
              "target": target}
    band = None
    if old is not None and current is not None:
        values = enclosure(measured(old), measured(current), target,
                           down=rational(rule["curvature_down_si"]), up=rational(rule["curvature_up_si"]))
        origin.update(multiplier=format_q(values["multiplier"]),
                      curvature_weight_s2=format_q(values["curvature_weight_s2"]),
                      linear_si=list(map(format_q, values["linear"])))
        band = list(map(format_q, values["enclosed"]))
        for term in band:
            rational(term)
    else:
        origin["reason"] = "CURRENT_UNAVAILABLE" if current is None else "LAG_UNAVAILABLE"
    persistence = None if current is None else list(current["bounds_si"])

    def panel(member, bounds):
        return {"support_utc_s": target, "bounds_si": bounds,
                "producer_row_sha256": _pin({"origin": origin, "member": member, "bounds_si": bounds})}

    return {"candidate": panel(PROFILE, band), "baseline": panel("persistence/1", persistence),
            "origin": origin}


def panel_receipt(policy, member, rows):
    """Commit the ordered mathematical rows of one method before seeing any reference."""
    require(member in {"candidate", "baseline"} and len(rows) == policy["label_count"], "SECANT_PANEL")
    return _pin({"format": "scicert-dated-forecast-rows/1", "policy_sha256": _pin(policy),
                 "member": member, "rows": [_pin(row) for row in rows]})


def authenticate(policy, projection, snapshots, *, check, inputs, asset, basis):
    """Bind every retained row to its own admitted dated input and original solver result."""
    require(type(snapshots) in (list, tuple) and len(snapshots) == policy["label_count"], "SECANT_ROSTER")
    rule = policy["rule"]["secant"]
    evaluator, supplier = inputs["adopter"], rule["provider"]
    issuers = inputs["access"]["trust"].issuers
    require(supplier in issuers and evaluator in issuers, "SECANT_AUTHORITY")
    require_independent_reviewer(issuers, supplier, inputs["author"], inputs["commitment"]["signer"], evaluator)
    held = {asset["original"], asset["normalized"], asset["group"], *asset["ancestors"]}
    basis.update({rule["curvature_basis"], rule["family"]})
    require(rule["family"] not in held and rule["curvature_basis"] not in held, "SECANT_EXPOSURE")
    require(policy["label_count"] <= 25000, "SECANT_ROSTER")
    panels = {k: decode(getattr(projection, k).original) for k in ("baseline", "candidate")}
    previous = {}
    total = 0
    for ordinal, item in enumerate(snapshots):
        require(type(item) is dict and item.keys() == {"records", "provider", "observer"}, "SECANT_SNAPSHOT")
        records = item["records"]
        statement = snapshot_statement(policy, ordinal, records)
        total += len(records)
        require(total <= 500000, "SECANT_ROSTER")
        origin = statement["origin_utc_s"]
        signed, _ = check(statement, item["provider"], supplier, "origin")
        observed, _ = check(availability_statement(statement, item["provider"][0]),
                            item["observer"], evaluator, "review")
        require(signed == observed == origin, "SECANT_RETROSPECTIVE")
        window = statement["complete_ready_history_from_utc_s"]
        current = {(x["measured"], x["version"]): _pin(x) for x in records}
        require(all(current.get(key) == value for key, value in previous.items() if key[0] >= window),
                "SECANT_HISTORY_REWRITTEN")
        if ordinal:
            require(all(x["available"] > origin-policy["rule"]["cadence_s"]
                        or (x["measured"], x["version"]) in previous for x in records),
                    "SECANT_BACKFILL")
        previous = current
        roots = {x["original"] for x in records}
        require(not roots.intersection(held), "SECANT_EXPOSURE")
        basis.update(roots)
        rebuilt = issue_rows(policy, ordinal, records)
        for member, panel in panels.items():
            require(canonical(panel["rows"][ordinal]) == canonical(rebuilt[member]), "SECANT_PRODUCER_ROW")
    for member, panel in panels.items():
        require(panel["producer_receipt_sha256"] == panel_receipt(policy, member, panel["rows"]),
                "SECANT_PRODUCER_PANEL")
