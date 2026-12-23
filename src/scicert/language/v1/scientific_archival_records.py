"""Read-only provenance review for existing reports. No acquisition or prediction."""

from fractions import Fraction as Q

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.budget import Budget
from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer

from .compiler import canonical, decode_json, digest, validate_compilation
from .exact_wire import format_rational as wire, parse_rational as number
from .scientific_access import _bound_source, _closure, _signed, scientific_asset_reader
from .scientific_archive import _CUSTODY_OPEN
from .scientific_support import elements, fields, label, need


CHANNELS = ("turnover", "heredity", "adaptation", "environment")
SUPPORT = ("material", "energy", "assistance")
KINDS = ("internal", "external", "unknown")
CUSTODY = {"inventory", "slots", "access", "adopter", "adoption", "author"}


def lower(props, ref, comparison):
    node = props["records"]
    spec = fields(node, {"role", "reports", "reclassifications", "comparison_lineage"})
    source = ref.get("source_contract")
    need(comparison["phase"] == "development" and ref["data_role"] == "development"
         and source and source["kind"] == "observation" and source["event"]
         and source["event"][0] < source["event"][1] and label(spec["role"]) == "LAB"
         and not {"archive", "transform", "controls"}.intersection(props), "RECORDS",
         "use a dated development observation and the isolated LAB records review", node)
    reports = [label(x) for x in elements(spec["reports"])]
    lineage = [label(x) for x in elements(spec["comparison_lineage"])]
    need(0 < len(reports) <= 128 and len(set(reports)) == len(reports)
         and len(set(lineage)) == len(lineage) <= 1024 and all(map(is_pin, lineage)), "RECORDS",
         "register distinct archival reports and comparison ancestry", node)
    edits = {}
    for item in elements(spec["reclassifications"]):
        row = fields(item, {"report", "entry", "classification"})
        report, entry, kind = (label(row[key]) for key in ("report", "entry", "classification"))
        need(report in reports and kind in KINDS and entry not in edits.get(report, {}), "RECORDS",
             "reclassify a recorded entry only once", item)
        edits.setdefault(report, {})[entry] = kind
    return {"role": "LAB", "reports": reports, "comparison_lineage": sorted(lineage),
            "reclassifications": edits, "reference": comparison["reference"],
            "original": source["original"], "event": source["event"]}


def _tokens(values):
    require(type(values) is list and len(values) <= 512 and all(map(is_pin, values))
            and len(set(values)) == len(values), "ARCHIVE_LINEAGE")
    return set(values)


def _entry(item, event):
    require(type(item) is dict and item.keys() == {"id", "window", "document"}
            and type(item["id"]) is str and item["id"] and is_pin(item["document"]), "ARCHIVE_ENTRY")
    bounds = item["window"]
    require(type(bounds) is list and len(bounds) == 2 and all(type(x) is int for x in bounds)
            and event[0] <= bounds[0] < bounds[1] <= event[1], "ARCHIVE_WINDOW")
    return bounds


def _gaps(entries, event):
    cursor, missing = event[0], []
    for lo, hi in sorted(entries):
        if lo > cursor:
            missing.append([cursor, lo])
        cursor = max(cursor, hi)
    if cursor < event[1]:
        missing.append([cursor, event[1]])
    return missing


def _boundary(items, changes, work):
    totals = {"material": Q(0), "energy": Q(0)}
    unknown, outside = [], []
    for item in items:
        kind = changes.get(item["id"], item["classification"])
        key = item["account"]
        if kind == "unknown":
            unknown.append(item["id"])
        if kind == "external":
            outside.append(item["id"])
            if key in totals:
                totals[key] = work.fraction(totals[key] + number(item["signed_si"]))
    return {"recorded_external_kg": wire(totals["material"]), "recorded_external_J": wire(totals["energy"]),
            "external_entries": outside, "unclassified_entries": unknown}


def _support(row, edits, event, work):
    logs, items = row["coverage"], row["contributions"]
    require(type(logs) is dict and set(logs) <= set(SUPPORT)
            and type(items) is list and len(items) <= 1024, "ARCHIVE_SUPPORT")
    gaps, seen, documents = {}, set(), set()
    for key in SUPPORT:
        spans = logs.get(key, [])
        require(type(spans) is list and len(spans) <= 1024, "ARCHIVE_LOG")
        intervals = []
        for entry in spans:
            work.tick()
            intervals.append(_entry(entry, event))
            require(entry["id"] not in seen, "ARCHIVE_DUPLICATE")
            seen.add(entry["id"])
            documents.add(entry["document"])
        gaps[key] = _gaps(intervals, event)
    entries = {}
    for item in items:
        work.tick()
        require(type(item) is dict and item.keys() == {"id", "account", "document", "classification", "signed_si"}
                and type(item["id"]) is str and item["id"] and item["id"] not in seen
                and item["account"] in SUPPORT and item["classification"] in KINDS
                and is_pin(item["document"]), "ARCHIVE_CONTRIBUTION")
        if item["account"] == "assistance":
            require(item["signed_si"] is None, "ARCHIVE_UNITS")
        else:
            value = number(item["signed_si"])
            require(wire(value) == item["signed_si"], "ARCHIVE_UNITS")
        seen.add(item["id"])
        documents.add(item["document"])
        entries[item["id"]] = item
    require(edits.keys() <= entries.keys(), "ARCHIVE_UNKNOWN_ENTRY")
    before, after = _boundary(items, {}, work), _boundary(items, edits, work)
    for view in (before, after):
        view["assistance_scope"] = (
            "INCOMPLETE_LOG" if any(gaps.values()) else
            "UNRESOLVED_CLASSIFICATION" if view["unclassified_entries"] else
            "DOCUMENTED_EXTERNAL_CONTRIBUTION" if view["external_entries"] else
            "NO_EXTERNAL_ENTRY_LISTED")
    return {"coverage_gaps": gaps, "reported": before, "alternative": after,
            "edits": {k: {"from": entries[k]["classification"], "to": v} for k, v in edits.items()},
            "documented_delta": {k: wire(number(after[k]) - number(before[k]))
                                 for k in ("recorded_external_kg", "recorded_external_J")},
            "autonomy": "UNRESOLVED", "complete_boundary_balance_established": False}, documents


def _review(plan, raw, comparison_lineage, *, lineage_complete):
    require(type(raw) is bytes and raw_digest(raw) == plan["original"] and len(raw) <= 2_000_000,
            "ARCHIVE_ORIGINAL")
    data = decode_json(raw)
    require(type(data) is dict and data.keys() == {"format", "event", "reports"}
            and data["format"] == "scicert-archival-reports/1" and data["event"] == plan["event"]
            and all(type(x) is int for x in data["event"])
            and type(data["reports"]) is list and len(data["reports"]) == len(plan["reports"])
            and raw == canonical(data), "ARCHIVE_REPORTS")
    work = Budget()
    results, ancestry, documents = {}, {}, set()
    owners = set()
    report_authors = {}
    for name, row in zip(plan["reports"], data["reports"], strict=True):
        require(type(row) is dict and row.keys() == {"id", "author", "coverage", "contributions", "channels"}
                and row["id"] == name and type(row["author"]) is str and row["author"]
                and type(row["channels"]) is dict and row["channels"].keys() <= set(CHANNELS), "ARCHIVE_REPORT")
        owners.add(row["author"])
        report_authors[name] = row["author"]
        support, logs = _support(row, plan["reclassifications"].get(name, {}), plan["event"], work)
        documents.update(logs)
        channels = {}
        results[name] = {**support, "channels": channels}
        for channel in CHANNELS:
            item = row["channels"].get(channel)
            if item is None:
                channels[channel] = {"status": "MISSING_OBSERVATION"}
                continue
            require(type(item) is dict and item.keys() == {"kind", "document", "observer", "lineage"}
                    and item["kind"] in {"model", "observation"} and is_pin(item["document"])
                    and type(item["observer"]) is str and item["observer"], "ARCHIVE_CHANNEL")
            documents.add(item["document"])
            owners.add(item["observer"])
            links = _tokens(item["lineage"])
            documents.update(links)
            if item["kind"] == "model":
                channels[channel] = {"status": "MODEL_ONLY", "document": item["document"]}
                comparison_lineage = comparison_lineage | links | {item["document"]}
                continue
            ancestry[name, channel] = links | {item["document"]}
            channels[channel] = {"status": "RECORDED_ONLY", "document": item["document"],
                                 "observer": item["observer"], "shared_with": [],
                                 "limits": [] if links else ["MISSING_ANCESTRY"]}
    by_origin = {}
    for key, roots in ancestry.items():
        for root in roots:
            by_origin.setdefault(root, set()).add(key)
            work.tick()
    for (name, channel), roots in ancestry.items():
        target = results[name]["channels"][channel]
        reasons = target["limits"]
        if not lineage_complete:
            reasons.append("UNKNOWN_COMPARISON_ANCESTRY")
        if roots & comparison_lineage:
            reasons.append("SHARED_WITH_COMPARISON")
        work.tick(sum(len(by_origin[x]) for x in roots))
        peers = set().union(*(by_origin[x] for x in roots)) - {(name, channel)}
        if peers:
            reasons.append("SHARED_OBSERVATION_LINEAGE")
            target["shared_with"] = [list(pair) for pair in sorted(peers)]
        if target["observer"] == report_authors[name]:
            reasons.append("AUTHOR_OBSERVATION")
        if any(results[n]["channels"][c]["observer"] == target["observer"]
               for n, c in ancestry if (n, c) != (name, channel)):
            reasons.append("SHARED_OBSERVER")
        target["independence"] = "UNRESOLVED" if reasons else "DISJOINT_DECLARED_LINEAGE_ONLY"
    return results, owners, documents


def review_statement(report):
    """The independent reviewer addresses the same evidence across separately journaled reads."""
    return {"format": "scicert-records-disposition/1", "compilation": report["compilation"],
            "validation": report["validation"], "original": report["original"],
            "selection": report["input"]["selection"], "findings": digest(report["reports"]),
            "scope": "archival_provenance_only"}


def execute_review(source, artifact, *, validation, custody=None, dependencies=(),
                   reviewer=None, endorsement=None):
    """Only the already released development reference can be consulted."""
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    nodes = {row["identity"]: row for row in graph["nodes"]}
    study = nodes[graph["study"]]
    selected = {edge["producer"] for edge in study["reference_sites"] if edge["field"] == "validation"}
    require(is_pin(validation) and validation in selected and "record_scope" in nodes[validation],
            "ARCHIVE_NOT_DECLARED")
    target = nodes[validation]
    plan = target["record_scope"]
    key = plan["reference"]
    record = {"format": "scicert-archival-review/1", "compilation": compiled["identity"],
              "validation": validation, "role": "LAB", "phase": "development",
              "original": plan["original"], "autonomy_established": False,
              "independent_observations_established": False, "approved_for_release": False}

    def receipt(**details):
        body = {**record, **details}
        return {**body, "receipt_sha256": digest(body)}

    require((endorsement is None and reviewer is None)
            or (type(reviewer) is str and reviewer and type(endorsement) is tuple
                and len(endorsement) == 2 and custody is not None), "ARCHIVE_REVIEW_SCOPE")
    if custody is None:
        return receipt(status="OPEN_CUSTODY")
    require(type(custody) is dict and custody.keys() == CUSTODY, "ARCHIVE_READ_ONLY")
    try:
        read = scientific_asset_reader(source, compiled, dependencies=dependencies,
                                       phase="development", root=validation, **custody)
        inventory = custody["inventory"]
        slot = custody["slots"][key]
        asset = inventory.statement(slot)["asset"]
        if asset["status"] in {"unknown", "unavailable", "requested", "restricted"}:
            return receipt(status="OPEN_ORIGINAL", reason=asset["status"])
        require(asset["status"] == "released" and inventory.comparison == validation, "ARCHIVE_READ_ONLY")
        _bound_source(nodes[key], {"slot": slot}, inventory, original_error="ARCHIVE_ORIGINAL")
        raw, evidence = read(key)
    except VerificationError as exc:
        if exc.code not in _CUSTODY_OPEN:
            raise
        return receipt(status="OPEN_ORIGINAL", reason=exc.code)
    comparison = set(plan["comparison_lineage"])
    complete = bool(comparison)
    for identity in _closure(nodes, target["comparison"]["prediction"]):
        row = nodes[identity]
        if row["category"] != "dataset":
            continue
        if "source_contract" not in row:
            complete = False
        else:
            comparison.update(Source.from_wire(row["source_contract"]).lineage)
    reports, authors, documents = _review(plan, raw, comparison, lineage_complete=complete)
    context = custody["access"]
    trust = context["trust"]
    now = context["clock"]()
    require(trust.fresh(now, context["max_age"]) and now >= evidence["checked_at"]
            and not (documents | comparison | {plan["original"]}) & (trust.withdrawn | trust.advisories),
            "ARCHIVE_REVOKED")
    record.update(reports=reports, input={k: evidence[k] for k in ("selection", "access_head", "node", "phase")},
                  custodian=asset["custodian"], fixture=asset["fixture"])
    statement = review_statement(record)
    if endorsement is None:
        return receipt(status="OPEN_INDEPENDENT_REVIEW", review_subject=statement)
    parties = authors | {custody["author"], custody["adopter"], asset["producer"],
                         asset["provider"], asset["custodian"]}
    issuers = trust.issuers
    require(reviewer in issuers and parties <= issuers.keys(), "ARCHIVE_REVIEW_AUTHORITY")
    require_independent_reviewer(issuers, reviewer, *parties)
    issued = _signed(statement, endorsement, reviewer, "review", trust, now, context["max_age"])
    require(max(custody["adoption"][0]["issued_at"], asset["available_at"],
                asset["received_at"], plan["event"][1]) <= issued <= now, "ARCHIVE_REVIEW_ORDER")
    return receipt(status="REVIEWED_ARCHIVAL_SCOPE_ONLY", review_subject=statement,
                   reviewer=reviewer, reviewed_at=issued, endorsement_sha256=digest(endorsement[0]))
