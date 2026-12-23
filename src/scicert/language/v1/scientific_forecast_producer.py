"""Stable forecast procedure and issue-time witnesses for the native archive route."""

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require

from .scientific_archive_contract import FORMAT as NATIVE_ARCHIVE
from .scientific_forecast_opening import opening_datasets, opening_subject
from .scientific_forecast_roster import DatedProducers
from .scientific_forecast_vintages import POLICY as VINTAGE_POLICY, editions
from .scientific_reservoir_forecast import MODE as RESERVOIR_RUN, replay_row

MODE = "signed_native_archive_inputs/1"
WITH_OPENING = "signed_native_inputs_with_opening/1"
OPENING_MODES = frozenset({WITH_OPENING, RESERVOIR_RUN})
PRODUCER_MODES = OPENING_MODES | {MODE}
PROCEDURE = "scicert-native-forecast-procedure/1"
WITNESS = "scicert-native-issue-input-witness/1"
ARCHIVE_RECEIPT = "scicert-scientific-archive-read/1"
_DYNAMIC_ARCHIVE = {"status", "issue_utc_s", "cutoff_utc_s", "support_utc_s", "products", "dependencies",
                    "opening_state", "conservative_run"}


def _semantic(value):
    if type(value) is list:
        return [_semantic(item) for item in value]
    if type(value) is dict:
        if value.keys() == {"kind", "fields", "span"}:
            return {"kind": value["kind"], "fields": _semantic(value["fields"])}
        return {key: _semantic(item) for key, item in value.items()}
    return value


def procedure_identity(row, nodes, helper_identity):
    """Keep the authored interpretation fixed while future native editions remain unknown."""
    archive = row.get("archive", {})
    if (archive.get("format"), archive.get("revision_policy")) != (NATIVE_ARCHIVE, VINTAGE_POLICY):
        return None
    forecast_inputs = {edition[key] for edition in editions(archive) for key in ("message", "index")}
    opening = archive.get("opening_state")
    dynamic = forecast_inputs if opening is None else forecast_inputs | opening_datasets(opening)
    fixed = {edge["identity"] for edge in row["dependencies"]} - dynamic
    remaining, seen = list(fixed), set()
    while remaining:
        identity = remaining.pop()
        if identity in seen:
            continue
        if identity in dynamic:
            return None
        seen.add(identity)
        operand = nodes[identity]
        if operand["category"] == "dataset" and operand["data_role"] == "issue":
            source = operand.get("source_contract")
            if source is None or source["kind"] != "configuration":
                return None
        remaining.extend(edge["identity"] for edge in operand["dependencies"])
    sources = [Source.from_wire(nodes[key]["source_contract"]) for key in forecast_inputs]
    channels = sorted({(data.provider, data.consumer, data.role, data.kind) for data in sources})
    fields = _semantic({key: value for key, value in row["fields"].items() if key != "archive"})
    fields["availability"]["fields"]["members"] = [
        member for member in fields["availability"]["fields"]["members"] if member["fields"]["name"] != "cutoff_utc_s"]
    fixed_archive = {key: value for key, value in archive.items() if key not in _DYNAMIC_ARCHIVE}
    if opening is not None:
        fixed_archive["opening_contract_sha256"] = opening["contract_sha256"]
    if "conservative_run" in archive:
        fixed_archive["conservative_regime_sha256"] = archive["conservative_run"]["regime_sha256"]
    return raw_digest(canonical({"format": PROCEDURE, "experiment": row["name"], "helpers": helper_identity,
                                 "fields": fields, "fixed_dependencies": sorted(fixed),
                                 "native_channels": [list(channel) for channel in channels],
                                 "archive": fixed_archive}))


def _has_pins(values):
    return type(values) is list and bool(values) and all(map(is_pin, values))


def _cover(coverage, left, right):
    require(type(coverage) is dict and coverage.get("gaps_utc_s") == [] and coverage.get("unread_supports_utc_s") == [],
            "SCI_RSI_ISSUE_ARCHIVE_COVERAGE")
    scheduled, supports = coverage.get("scheduled_support_utc_s"), coverage.get("product_supports_utc_s")
    require(type(scheduled) is list and len(scheduled) == 2 and all(type(x) is int for x in scheduled)
            and scheduled[0] <= left <= right <= scheduled[1] and type(supports) is list and supports,
            "SCI_RSI_ISSUE_ARCHIVE_VALIDITY")
    cursor = scheduled[0]
    for span in supports:
        require(type(span) is list and len(span) == 2 and all(type(x) is int for x in span)
                and span[0] == cursor < span[1], "SCI_RSI_ISSUE_ARCHIVE_COVERAGE")
        cursor = span[1]
    require(cursor == scheduled[1], "SCI_RSI_ISSUE_ARCHIVE_COVERAGE")
    return supports


def producer_binding_fields(mode):
    fields = ["forecast_procedure_sha256"]
    if mode in OPENING_MODES:
        fields.append("opening_contract_sha256")
    if mode == RESERVOIR_RUN:
        fields.append("conservative_regime_sha256")
    return tuple(fields)


def producer_subject(policy, opportunity, projection_row, raw, *, roster=None):
    """Describe exact normal-path input evidence independently witnessed before issue.

    Produces a review subject, its dependency basis and earliest review instant.
    The archive receipt authenticates forcing preparation, leaving model and
    observation-operator execution open.
    """
    binding = policy["rule"].get("producer_binding")
    roster_pin = policy["rule"].get("producer_roster_sha256")
    registered = policy
    if roster_pin is not None:
        ordinal = opportunity["ordinal"]
        require(type(roster) is DatedProducers and roster.identity == roster_pin
                and type(ordinal) is int and 0 <= ordinal < len(roster.entries), "SCI_RSI_FORECAST_PRODUCER_ROSTER_ISSUE")
        entry = roster.entries[ordinal]
        require(all(entry[key] == opportunity[key] for key in ("ordinal", "origin_utc_s", "target_utc_s")),
                "SCI_RSI_FORECAST_PRODUCER_ROSTER_ISSUE")
        registered = {**policy, **{key: entry[key] for key in producer_binding_fields(binding)}}
    else:
        require(roster is None, "SCI_RSI_UNENROLLED_FORECAST_PRODUCER_ROSTER")
    report = decode(raw)
    require(type(report) is dict and canonical(report) == raw, "SCI_RSI_ISSUE_ARCHIVE_ORIGINAL")
    receipt = report.get("receipt_sha256")
    statement = {key: value for key, value in report.items() if key != "receipt_sha256"}
    require(report.get("format") == ARCHIVE_RECEIPT and report.get("status") == "ARCHIVE_VALUES_REBUILT"
            and report.get("forecast_established") is False and receipt == raw_digest(canonical(statement))
            and report.get("revision_policy") == VINTAGE_POLICY
            and is_pin(registered.get("forecast_procedure_sha256"))
            and report.get("forecast_procedure_sha256") == registered["forecast_procedure_sha256"],
            "SCI_RSI_ISSUE_ARCHIVE_PROCEDURE")
    subject, snapshot = report.get("subject"), report.get("vintage_snapshot_sha256")
    subject_keys = {"compilation_sha256", "experiment_sha256", "archive_request_sha256", "source_sha256"}
    require(type(subject) is dict and subject.keys() == subject_keys and all(map(is_pin, subject.values()))
            and is_pin(snapshot), "SCI_RSI_ISSUE_ARCHIVE_SUBJECT")
    origin = opportunity["origin_utc_s"]
    cutoff, declared_issue = report.get("cutoff_utc_s"), report.get("issue_utc_s")
    require(type(cutoff) is int and type(declared_issue) is int
            and 0 <= cutoff <= origin <= declared_issue,
            "SCI_RSI_ISSUE_ARCHIVE_CHRONOLOGY")
    coverage = report.get("coverage")
    supports = _cover(coverage, *opportunity["target_utc_s"])
    outcomes = coverage.get("product_outcomes")
    require(type(outcomes) is list and len(outcomes) == len(supports), "SCI_RSI_ISSUE_ARCHIVE_COVERAGE")
    operands, chosen = set(), set()
    for support, result in zip(supports, outcomes, strict=True):
        require(type(result) is dict and result.get("status") == "DECODED_ORIGINAL"
                and result.get("support_utc_s") == support
                and is_pin(result.get("vintage_sha256")) and result["vintage_sha256"] not in chosen
                and _has_pins(result.get("native_operands")) and len(set(result["native_operands"])) == 2
                and len(result["native_operands"]) == 2, "SCI_RSI_ISSUE_ARCHIVE_VINTAGE")
        chosen.add(result["vintage_sha256"])
        operands.update(result["native_operands"])
    reads = report.get("input_reads")
    require(type(reads) is list and reads, "SCI_RSI_ISSUE_ARCHIVE_READS")
    materials, principals, finished = set(), set(), declared_issue
    basis = {raw_digest(raw), receipt, snapshot, *chosen, *subject.values(), registered["forecast_procedure_sha256"]}
    if roster_pin is not None:
        basis.add(roster_pin)
    for row in reads:
        require(type(row) is dict and row.get("compilation") == subject["compilation_sha256"]
                and row.get("phase") == "predict" and all(is_pin(row.get(key)) for key in
                    ("node", "original", "selection", "plan", "access_head", "trust"))
                and type(row.get("at")) is int and type(row.get("checked_at")) is int
                and cutoff <= row["at"] <= row["checked_at"] and _has_pins(row.get("basis")) and snapshot in row["basis"],
                "SCI_RSI_ISSUE_ARCHIVE_READ")
        known, lineage = row.get("forecast_readiness"), row.get("source_lineage")
        require(type(known) is dict and known.get("roles") == ["issue"] and known.get("reasons") == []
                and is_pin(known.get("source")) and _has_pins(known.get("evidence")) and _has_pins(lineage)
                and row["original"] in lineage, "SCI_RSI_ISSUE_ARCHIVE_READINESS")
        ready = known.get("latest_required_availability")
        require(type(ready) is list and len(ready) == 2 and all(type(x) is int for x in ready)
                and 0 <= ready[0] <= ready[1] <= cutoff, "SCI_RSI_ISSUE_ARCHIVE_READINESS")
        authorities = row.get("source_authority")
        require(type(authorities) is dict and authorities.keys() == {"provider", "consumer"}
                and all(type(actor) is str and bool(actor) for actor in authorities.values()),
                "SCI_RSI_ISSUE_ARCHIVE_AUTHORITY")
        principals.update(authorities.values())
        materials.add(row["node"])
        finished = max(finished, row["checked_at"])
        basis.update({row["node"], row["original"], row["selection"], row["plan"], row["access_head"],
                      row["trust"], known["source"], *row["basis"], *known["evidence"], *lineage})
    require(operands <= materials, "SCI_RSI_ISSUE_ARCHIVE_READS")
    opening = {}
    if binding in OPENING_MODES:
        accepted, opening_basis = opening_subject(registered, report, reads, cutoff=cutoff,
                                                  target=opportunity["target_utc_s"])
        opening["opening_state"] = accepted
        basis.update(opening_basis)
    execution = {}
    if binding == RESERVOIR_RUN:
        execution["computed_reservoir_run"] = replay_row(registered, opportunity, projection_row, report, cutoff=cutoff)
        basis.update(execution["computed_reservoir_run"].values())
    return ({"format": WITNESS, "policy_sha256": raw_digest(canonical(policy)), **opportunity, **opening, **execution,
             "projection_row_sha256": raw_digest(canonical(projection_row)), "native_archive_original": raw_digest(raw),
             "archive_subject": subject, "vintage_snapshot_sha256": snapshot, "compiled_forcing_receipt": receipt,
             "completed_utc_s": finished, "source_authorities": sorted(principals)}, frozenset(basis), finished)
