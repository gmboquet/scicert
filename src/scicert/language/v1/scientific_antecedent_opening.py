"""Ordinary forecast archive enrollment for a reviewed antecedent opening."""

from scicert.campaign.scientific_provenance import ClockWindow, Source, is_pin
from scicert.core.budget import Budget, Limits, without_elapsed_deadline
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.numerics import antecedent_state as history
from scicert.numerics.rational import rational

from .ast import LanguageError
from .exact_wire import format_rational, parse_rational
from .modules import _expression_path
from .scientific_sensor import _contains
from .scientific_support import _coordinate, budget, elements, fields, label, need
from .studies.archive_support import open_prediction_archive


FORMAT = "reviewed_antecedent_opening/1"
ORIGINAL = "scicert-antecedent-opening-original/1"
REVIEW = "scicert-antecedent-opening-review/1"
_SCOPE = "scicert-antecedent-opening-scope/1"
_OPEN_READ = {"SCI_RSI_FORECAST_OPEN", "SCI_RSI_FORECAST_EXCLUDED_LATE", "SCI_RSI_CUTOFF_OPEN",
              "SCI_RSI_FORECAST_VINTAGE_RETROSPECTIVE_RECEIPT", "CUSTODY_UNKNOWN", "CUSTODY_UNAVAILABLE",
              "CUSTODY_REQUESTED", "CUSTODY_RESTRICTED", "CUSTODY_LATE_INPUT", "CUSTODY_TOO_EARLY",
              "CUSTODY_EXPIRED", "SCI_RSI_FORECAST_ANTECEDENT_RECEIPT_OPEN"}
_KINDS = {"initial_snapshot": {"observation", "forecast", "configuration"},
          "restart_snapshot": {"observation", "forecast", "configuration"},
          "positive_affine_operator": {"configuration"},
          "issued_rate_band": {"observation", "forecast", "configuration"},
          "reviewed_gap_rate_band": {"configuration"}}


def _pin(node):
    value = label(node)
    need(is_pin(value), "ANTECEDENT_AUTHORITY", "pin the exact construction or independent review procedure", node)
    return value


def _source(node, rows, kinds):
    path = _expression_path(node)
    row = rows.get(path[0], {}) if path and len(path) == 1 else {}
    need(row.get("category") == "dataset" and row.get("data_role") == "issue" and "source_contract" in row,
         "ANTECEDENT_SOURCE", "select a versioned original dataset from the issue role", node)
    source = Source.from_wire(row["source_contract"])
    need(source.role == "issue" and source.kind in kinds, "ANTECEDENT_SOURCE_KIND",
         "select the admitted original kind for this antecedent role", node)
    return {"node": row["identity"], "original": source.original, "source": source.identity,
            "provider": source.provider, "consumer": source.consumer, "kind": source.kind,
            "declaration": source.wire()}


def _pair(node, rows, kind):
    if node.kind == "string":
        need(label(node) == "open", "ANTECEDENT_SELECTION", "mark an unselected original explicitly open", node)
        return None, None
    spec = fields(node, {"source", "review"})
    original = _source(spec["source"], rows, _KINDS[kind])
    review = _source(spec["review"], rows, {"configuration"})
    need(review["node"] != original["node"] and review["original"] != original["original"]
         and review["provider"] not in {original["provider"], original["consumer"]}, "ANTECEDENT_REVIEW",
         "select a distinct independent review original", spec["review"])
    return {"kind": kind, "original": original["original"]}, {"original": original, "review": review}


def _states(node, rows, system, shape):
    name = next((name for name, row in rows.items() if row.get("identity") == system), None)
    seen, states = set(), []
    for item in elements(node):
        path = _expression_path(item)
        selected = shape["states"].get(path[1]) if path and len(path) == 2 and path[0] == name else None
        need(selected is not None and path[1] not in seen, "ANTECEDENT_STATE_PORT",
             "enroll each selected model state port exactly once", item)
        seen.add(path[1])
        states.append({"id": path[1], "port": selected["port_sha256"], "unit": selected["dimension"],
                       "support": digest({"frame": selected["frame"], "space": selected["space"]}),
                       "admissible_si": selected["admissible_si"]})
    need(seen == shape["states"].keys(), "ANTECEDENT_STATE_ROSTER",
         "carry every existing typed state through the antecedent model", node)
    return states


def _slabs(node, rows, channel_ids):
    slabs, pairs = [], []
    for item in elements(node):
        spec = fields(item, {"start_utc_s", "end_utc_s", "regime", "inputs", "restart"})
        operator, operator_pair = _pair(spec["regime"], rows, "positive_affine_operator")
        restart, restart_pair = _pair(spec["restart"], rows, "restart_snapshot")
        inputs, input_pairs = {}, {}
        for term in elements(spec["inputs"]):
            data = fields(term, {"id", "kind", "evidence"})
            name, kind = label(data["id"]), label(data["kind"])
            need(name in channel_ids and name not in inputs and kind in {"issued_rate_band", "reviewed_gap_rate_band"},
                 "ANTECEDENT_CHANNEL", "bind each declared additive channel exactly once under its support semantics", term)
            inputs[name], input_pairs[name] = _pair(data["evidence"], rows, kind)
        need(channel_ids == inputs.keys(), "ANTECEDENT_CHANNEL", "retain an explicit row for every channel", spec["inputs"])
        support_s = [budget(spec[key]) for key in ("start_utc_s", "end_utc_s")]
        slabs.append({"support_utc_s": support_s, "operator": operator, "restart": restart, "inputs": inputs})
        pairs.append({"operator": operator_pair, "restart": restart_pair, "inputs": input_pairs})
    return slabs, pairs


def _bind(sources, pairs, subjects):
    def insert(selection, pair):
        if selection is not None:
            sources[selection["identity"]] = pair
    insert(subjects["initial"], pairs["initial"])
    for ss, pp in zip(subjects["slabs"], pairs["slabs"], strict=True):
        insert(ss["operator"], pp["operator"])
        insert(ss["restart"], pp["restart"])
        for name, item in ss["inputs"].items():
            insert(item, pp["inputs"][name])


def lower_opening_state(node, rows, *, system, cutoff, issue):
    """Compile one alternative archive opening without reading its originals."""
    from .scientific_forecast_opening import opening_state_shape

    spec = fields(node, {"format", "mode", "construction_basis", "review_procedure", "start_utc_s", "states",
                         "channels", "initial", "slabs", "tolerance", "budget"})
    need(label(spec["format"]) == FORMAT, "ANTECEDENT_FORMAT", "select the reviewed antecedent opening format", node)
    shape = opening_state_shape(node, rows, system=system, cutoff=issue, maximum_age_s=0)
    states = _states(spec["states"], rows, system, shape)
    mode = label(spec["mode"])
    basis, procedure = _pin(spec["construction_basis"]), _pin(spec["review_procedure"])
    work = budget(spec["budget"], positive=True, maximum=Limits().steps)
    scope = digest({"format": _SCOPE, "mode": mode, "shape": shape, "construction_basis": basis})
    channels = []
    for item in elements(spec["channels"]):
        data = fields(item, {"id", "kind", "support"})
        channels.append({"id": label(data["id"]), "kind": label(data["kind"]), "support": _pin(data["support"])})
    initial, first_pair = _pair(spec["initial"], rows, "initial_snapshot")
    slabs, slab_pairs = _slabs(spec["slabs"], rows, {entry["id"] for entry in channels})
    tolerance = format_rational(_coordinate(spec["tolerance"], states[0]["unit"]))
    request = {"format": history.REQUEST, "scope": scope, "model": system, "mode": mode,
               "start_utc_s": budget(spec["start_utc_s"]), "issue_utc_s": issue, "cutoff_utc_s": cutoff,
               "states": states, "channels": channels, "initial": initial, "slabs": slabs, "tolerance_si": tolerance}
    try:
        subjects = history.subjects(request)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_" + error.code, error.message, node.span) from error
    sources = {}
    _bind(sources, {"initial": first_pair, "slabs": slab_pairs}, subjects)
    datasets = sorted({ref["node"] for pair in sources.values() for ref in pair.values()})
    physical_originals = {pair["original"]["original"] for pair in sources.values()}
    review_originals = {pair["review"]["original"] for pair in sources.values()}
    need(len(physical_originals) == len(review_originals) == len(sources)
         and physical_originals.isdisjoint(review_originals), "ANTECEDENT_REVIEW",
         "bind separate physical and review originals to each clocked antecedent subject", node)
    contract = {"format": FORMAT, **shape, "scope_sha256": scope, "mode": mode, "construction_basis": basis,
                "review_procedure": procedure, "request_sha256": digest(request), "sources_sha256": digest(sources),
                "datasets": datasets, "work": work}
    return {"format": FORMAT, "contract": contract, "contract_sha256": raw_digest(canonical(contract)),
            "request": request, "request_sha256": contract["request_sha256"], "sources": sources, "datasets": datasets}


def _assert_source(ref, nodes):
    row = nodes.get(ref["node"], {})
    require("source_contract" in row, "SCI_RSI_ANTECEDENT_CUSTODY_SOURCE")
    source = Source.from_wire(row["source_contract"])
    require((source.original, source.identity, source.provider, source.consumer, source.kind, source.role)
            == (ref["original"], ref["source"], ref["provider"], ref["consumer"], ref["kind"], "issue")
            and source.wire() == ref["declaration"],
            "SCI_RSI_ANTECEDENT_CUSTODY_SOURCE")
    return source


def _physical_scope(source, subject, payload):
    left, right = subject["support_utc_s"]
    if source.kind == "forecast":
        window = source.validity
        require(window is not None and window.earliest <= left <= right <= window.latest,
                "SCI_RSI_ANTECEDENT_FORECAST_VALIDITY")
    if source.kind == "observation":
        window = source.event
        require(window is not None and window.earliest <= left and right <= window.latest,
                "SCI_RSI_ANTECEDENT_OBSERVATION_SUPPORT")
    if subject["role"] == "opening":
        observed = payload.get("basis") == "observed_state"
        require(observed == (source.kind == "observation")
                and (not observed or source.event.latest == left == right), "SCI_RSI_ANTECEDENT_SNAPSHOT_SOURCE")


def _review(document, subject, contract):
    require(type(document) is dict
            and document.keys() == {"format", "subject", "original", "payload_sha256", "review_procedure", "mode"}
            and document["format"] == REVIEW and document["subject"] == subject["identity"]
            and document["original"] == subject["original"] and is_pin(document["payload_sha256"])
            and document["review_procedure"] == contract["review_procedure"]
            and document["mode"] in {"ungauged", "assisted"}, "SCI_RSI_ANTECEDENT_REVIEW_SUBJECT")


def _payload(source, review, subject, request, contract):
    original, signed = source["document"], review["document"]
    _review(signed, subject, contract)
    require(type(original) is dict and original.keys() == {"format", "scope_sha256", "kind", "support_utc_s", "channel", "payload"}
            and original["format"] == ORIGINAL and original["scope_sha256"] == request["scope"]
            and original["kind"] == subject["kind"] and original["support_utc_s"] == subject["support_utc_s"]
            and original["channel"] == subject.get("channel") and type(original["payload"]) is dict,
            "SCI_RSI_ANTECEDENT_ORIGINAL_SUPPORT")
    body = original["payload"]
    require(signed["payload_sha256"] == digest(body), "SCI_RSI_ANTECEDENT_REVIEW_PAYLOAD")
    return body


def _summary(ref, opened):
    return {"node": ref["node"], "original": opened.source.original, "source": opened.source.identity,
            "ready": opened.availability.wire(), "evidence": list(opened.authority)}


def _bound_report(enrollment, retained, cutoff):
    request, contract, sources = (enrollment[key] for key in ("request", "contract", "sources"))
    require(request["cutoff_utc_s"] == cutoff and contract["request_sha256"] == digest(request)
            and enrollment["request_sha256"] == contract["request_sha256"]
            and contract["sources_sha256"] == digest(sources) and contract["datasets"] == enrollment["datasets"]
            and enrollment["contract_sha256"] == raw_digest(canonical(contract)), "SCI_RSI_ANTECEDENT_CONTRACT")
    proofs = {identity: pair["review"]["original"] for identity, pair in sources.items()}

    def reopen(pin, subject):
        pair = sources[subject["identity"]]
        original, review = retained.get(pair["original"]["node"]), retained.get(pair["review"]["node"])
        if original is None or review is None:
            return None
        body = _payload(original, review, subject, request, contract)
        _physical_scope(Source.from_wire(pair["original"]["declaration"]), subject, body)
        a, b = original["read"]["ready"], review["read"]["ready"]
        return {"format": history.REPLAY, "subject": subject["identity"], "proof": pin,
                "original": subject["original"], "checker": contract["review_procedure"],
                "readiness_evidence": sorted(set(original["read"]["evidence"] + review["read"]["evidence"])),
                "mode": review["document"]["mode"], "role": "issue", "usable_utc_s": [max(a[0], b[0]), max(a[1], b[1])],
                "payload": body}

    with without_elapsed_deadline():
        result = history.advance(request, proofs=proofs, reopen=reopen, budget=Budget(Limits(steps=contract["work"])))
    return result


def _opening(enrollment, retained, unavailable, result):
    contract = enrollment["contract"]
    opening = result["opening_state_si"]
    states = contract["states"]
    admissible = opening is not None and opening.keys() == states.keys() and all(
        parse_rational(states[name]["planned_si"][0]) <= rational(band[0])
        <= rational(band[1]) <= parse_rational(states[name]["planned_si"][1]) for name, band in opening.items()
    )
    from .scientific_forecast_opening import ADMITTED

    receipts = [retained[key]["read"] for key in sorted(retained)]
    ready = [max(row["ready"][i] for row in receipts) for i in (0, 1)] if receipts else None
    status = ADMITTED if admissible else (result["status"] if opening is None else "OPEN_ANTECEDENT_MODEL_OPENING_CONFLICT")
    body = {"format": FORMAT, "status": status, "contract_sha256": enrollment["contract_sha256"],
            "model_sha256": contract["model_sha256"], "model_clock": contract["model_clock"],
            "construction_basis": contract["construction_basis"], "opening_utc_s": contract["opening_utc_s"],
            "forecast_ready_utc_s": ready, "bounds_si": opening if admissible else None,
            "missing_states": [] if admissible else sorted(states), "solver_initialization": "OPEN",
            "supporting_reads": receipts, "retained_originals": retained, "unavailable": unavailable,
            "antecedent": result, "enrollment": enrollment}
    return {**body, "receipt_sha256": raw_digest(canonical(body))}


def open_issue_state(reader, enrollment, nodes, *, cutoff, trust, author):
    """Open adopted, forecast-ready originals and their independent reviews."""
    retained, unavailable = {}, {}
    for pair in enrollment["sources"].values():
        source, review = (_assert_source(pair[key], nodes) for key in ("original", "review"))
        require(review.provider in trust.issuers and "review" in trust.issuers[review.provider]["purposes"],
                "SCI_RSI_ANTECEDENT_REVIEWER")
        require_independent_reviewer(trust.issuers, review.provider, source.provider, source.consumer, author)
    subject_rows = history.subjects(enrollment["request"])
    flattened = [subject_rows["initial"], *(item for slab in subject_rows["slabs"]
                 for item in (slab["operator"], slab["restart"], *slab["inputs"].values()))]
    require(enrollment["sources"].keys() == {item["identity"] for item in flattened if item is not None},
            "SCI_RSI_ANTECEDENT_SUBJECT_ROSTER")

    def read(ref):
        key = ref["node"]
        if key in retained:
            return retained[key]
        if key in unavailable:
            return None
        source = _assert_source(ref, nodes)
        try:
            selected = open_prediction_archive(reader, key, source, cutoff=cutoff)
        except VerificationError as error:
            if error.code not in _OPEN_READ:
                raise
            unavailable[key] = error.code
            return None
        document = decode(selected.raw)
        require(canonical(document) == selected.raw, "SCI_RSI_ANTECEDENT_CANONICAL_ORIGINAL")
        record = {"document": document, "read": _summary(ref, selected)}
        retained[key] = record
        return record

    for subject in flattened:
        if subject is None:
            continue
        pair = enrollment["sources"][subject["identity"]]
        review = read(pair["review"])
        if review is None:
            continue
        review_body = review["document"]
        _review(review_body, subject, enrollment["contract"])
        if enrollment["request"]["mode"] == "ungauged" and review_body["mode"] == "assisted":
            unavailable[pair["original"]["node"]] = "SCI_RSI_ANTECEDENT_ASSISTED_ORIGINAL"
            continue
        original = read(pair["original"])
        if original is not None:
            payload = _payload(original, review, subject, enrollment["request"], enrollment["contract"])
            _physical_scope(_assert_source(pair["original"], nodes), subject, payload)
    result = _bound_report(enrollment, retained, cutoff)
    return _opening(enrollment, retained, unavailable, result)


def opening_subject(policy, report, reads, *, cutoff, target):
    """Rebind the antecedent construction to exact archived reads and rerun its arithmetic."""
    from .scientific_forecast_opening import ADMITTED

    opening = report.get("opening_state")
    require(type(opening) is dict and opening.get("format") == FORMAT and opening.get("status") == ADMITTED
            and opening.get("contract_sha256") == policy.get("opening_contract_sha256")
            and opening.get("solver_initialization") == "OPEN"
            and opening.get("receipt_sha256") == raw_digest(canonical({k: v for k, v in opening.items() if k != "receipt_sha256"})),
            "SCI_RSI_ANTECEDENT_OPENING_RECEIPT")
    enrollment = opening["enrollment"]
    require(enrollment["contract_sha256"] == opening["contract_sha256"]
            and enrollment["request"]["issue_utc_s"] == opening["opening_utc_s"] == report["issue_utc_s"]
            and cutoff <= opening["opening_utc_s"] and _contains(opening["model_clock"], *target, (True, True)),
            "SCI_RSI_ANTECEDENT_OPENING_TARGET")
    originals = opening["retained_originals"]
    refs = {ref["node"]: ref for pair in enrollment["sources"].values() for ref in pair.values()}
    require(type(originals) is dict and originals.keys() <= refs.keys()
            and originals.keys().isdisjoint(opening["unavailable"])
            and originals.keys() == {row["node"] for row in reads if row["node"] in refs},
            "SCI_RSI_ANTECEDENT_ORIGINAL_ROSTER")
    pins = {opening["receipt_sha256"], opening["contract_sha256"], opening["model_sha256"],
            opening["construction_basis"], enrollment["request_sha256"], opening["antecedent"]["identity"]}
    for node, item in originals.items():
        exact = item["read"]
        ref = refs[node]
        match = [row for row in reads if row["node"] == node]
        require(len(match) == 1 and exact["node"] == node and match[0]["phase"] == "predict"
                and ref["original"] == exact["original"] == match[0]["original"] == raw_digest(canonical(item["document"])),
                "SCI_RSI_ANTECEDENT_READ_ORIGINAL")
        readiness = match[0]["forecast_readiness"]
        require(readiness["roles"] == ["issue"] and readiness["reasons"] == []
                and Source.from_wire(ref["declaration"]).identity == ref["source"] == exact["source"] == readiness["source"]
                and match[0]["source_authority"] == {"provider": ref["provider"], "consumer": ref["consumer"]}
                and exact["ready"] == readiness["latest_required_availability"]
                and ClockWindow.from_wire(exact["ready"]).latest <= cutoff
                and exact["evidence"] == readiness["evidence"], "SCI_RSI_ANTECEDENT_READ_CLOCK")
        pins.update({node, exact["original"], exact["source"], *exact["evidence"]})
    result = _bound_report(enrollment, originals, cutoff)
    require(_opening(enrollment, originals, opening["unavailable"], result) == opening,
            "SCI_RSI_ANTECEDENT_OPENING_REPLAY")
    accepted = {key: opening[key] for key in ("format", "receipt_sha256", "contract_sha256", "model_sha256",
                "construction_basis", "opening_utc_s", "forecast_ready_utc_s")}
    return accepted, frozenset(pins)
