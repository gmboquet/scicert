"""Admit dated ungauged antecedent evidence into a prepared forecast."""

from scicert.campaign.scientific_provenance import ClockWindow, Source, is_pin
from scicert.core.budget import Budget, Limits, without_elapsed_deadline
from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import RESOURCE_CODES, VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.numerics import antecedent_state as history
from scicert.policy.trust_snapshot import TrustSnapshot

from .scientific_antecedent_opening import _KINDS, _payload, _physical_scope

FORMAT = "scicert-prepared-antecedent/1"
RESOURCE_OPEN = "scicert-prepared-antecedent-resource-open/1"
_FIELDS = {"format", "target_support", "request", "review_procedure", "reviews", "work"}
_CODE = "SCI_RSI_PREPARED_ANTECEDENT"


def _selection(selection):
    require(type(selection) is dict and selection.keys() == _FIELDS and selection["format"] == FORMAT
            and all(is_pin(selection[key]) for key in ("target_support", "review_procedure"))
            and type(selection["work"]) is int and 0 < selection["work"] <= Limits().steps,
            _CODE + "_SELECTION")
    request = selection["request"]
    rows = history.subjects(request)
    require(request["mode"] == "ungauged", _CODE + "_MODE")
    selected = [rows["initial"], *(item for slab in rows["slabs"]
                for item in (slab["operator"], slab["restart"], *slab["inputs"].values()))]
    subjects = {row["identity"]: row for row in selected if row is not None}
    reviews = selection["reviews"]
    require(type(reviews) is dict and reviews.keys() == subjects.keys() and all(map(is_pin, reviews.values())),
            _CODE + "_REVIEW_ROSTER")
    physical = {row["original"] for row in subjects.values()}
    reviewed = set(reviews.values())
    require(len(physical) == len(reviewed) == len(subjects)
            and physical.isdisjoint(reviewed), _CODE + "_DISTINCT_ORIGINALS")
    return request, subjects, reviews, frozenset(physical | reviewed)


def selected_antecedent_originals(selection):
    """Return selected physical and review roots without opening any bytes."""
    _, _, _, originals = _selection(selection)
    return originals


def _source(sources, pin):
    source = sources.get(pin)
    require(type(source) is Source and source.original == pin and not source.missing(),
            _CODE + "_SOURCE", pin)
    return source


def _pair_sources(original, review, kind):
    require(original.role == review.role == "issue"
            and original.kind in _KINDS[kind] - {"observation"} and review.kind == "configuration",
            _CODE + "_SOURCE_ROLE")


def _lineage(sources, roots):
    """Check only the custody ancestry used by the antecedent construction."""
    require(type(sources) is dict, _CODE + "_SOURCE_ROSTER")
    pending, lineage = sorted(roots, reverse=True), {}
    while pending:
        pin = pending.pop()
        if pin in lineage:
            continue
        source = _source(sources, pin)
        require(source.role in {"training", "calibration", "selection", "issue"}
                and (source.kind != "observation" or source.role in {"training", "calibration"}),
                _CODE + "_UNGAUGED_LINEAGE", pin)
        lineage[pin] = source
        pending.extend(reversed(source.ancestors))
    return lineage


def check_antecedent(selection, *, originals, sources, target_support, issue_utc_s, cutoff_utc_s):
    """Check the frozen model support, issue clocks and original roles before contact."""
    request, subjects, reviews, roots = _selection(selection)
    require(is_pin(target_support) and selection["target_support"] == target_support
            and type(issue_utc_s) is int and request["issue_utc_s"] == issue_utc_s
            and type(cutoff_utc_s) is int and request["cutoff_utc_s"] == cutoff_utc_s,
            _CODE + "_TARGET_CLOCK")
    lineage = _lineage(sources, roots)
    require(type(originals) is dict and lineage.keys() <= originals.keys(), _CODE + "_ORIGINAL_ROSTER")
    for pin, source in lineage.items():
        row = originals[pin]
        require(type(row) is dict and row.get("source") == source.wire(), _CODE + "_SOURCE_DESCRIPTOR", pin)
    for identity, subject in subjects.items():
        original = subject["original"]
        _pair_sources(lineage[original], lineage[reviews[identity]], subject["kind"])
        support = ClockWindow.from_wire(originals[original].get("support_utc_s"))
        left, right = subject["support_utc_s"]
        require(support.earliest <= left <= right <= support.latest, _CODE + "_PHYSICAL_SUPPORT", original)


def check_antecedent_authority(selection, *, sources, trust, author, producer):
    """Authorize independent review issuers and return the pre-read revocation basis."""
    request, subjects, reviews, roots = _selection(selection)
    lineage = _lineage(sources, roots)
    require(type(trust) is TrustSnapshot and all(type(item) is str and item for item in (author, producer)),
            _CODE + "_TRUST")
    issuers = trust.issuers
    parties = {author, producer, *(role for source in lineage.values() for role in (source.provider, source.consumer))}
    require(parties <= issuers.keys(), _CODE + "_SIGNER")
    basis = {digest(selection), digest(request), request["scope"], request["model"],
             selection["target_support"], selection["review_procedure"], *subjects,
             *(state["port"] for state in request["states"]),
             *(row["support"] for row in (*request["states"], *request["channels"]))}
    for identity, subject in subjects.items():
        original, review = lineage[subject["original"]], lineage[reviews[identity]]
        _pair_sources(original, review, subject["kind"])
        require("review" in issuers[review.provider]["purposes"], _CODE + "_REVIEW_PURPOSE", review.provider)
        require_independent_reviewer(issuers, review.provider, author, producer, original.provider, original.consumer)
    for source in lineage.values():
        basis.update({source.identity, *source.lineage})
    for party in parties:
        key = issuers[party]["public_key"]
        basis.update({party, f"issuer:{party}", key, f"issuer-key:{key}"})
    require(basis.isdisjoint(trust.withdrawn | trust.advisories), _CODE + "_WITHDRAWN")
    return frozenset(basis)


def _document(documents, pin):
    record = documents[pin]
    require(type(record) is dict and record.keys() == {"document", "source"}, _CODE + "_ORIGINAL_DOCUMENT", pin)
    source, body = record["source"], record["document"]
    require(type(source) is Source and source.original == pin and type(body) is dict
            and raw_digest(canonical(body)) == pin, _CODE + "_ORIGINAL_DOCUMENT", pin)
    return record


def _ready(availability, pin, cutoff):
    value = availability[pin]
    require(type(value) is tuple and len(value) == 4, _CODE + "_READY_PROOF", pin)
    window, chronology, origin, receipt = value
    require(type(window) is ClockWindow and type(chronology) is tuple and bool(chronology) and all(map(is_pin, chronology))
            and type(origin) is type(receipt) is int and 0 <= origin <= window.earliest <= window.latest <= receipt <= cutoff,
            _CODE + "_READY_PROOF", pin)
    return window, chronology


def _resource_open(selection, request, diagnostic):
    body = {"format": RESOURCE_OPEN, "status": "OPEN_PREPARED_ANTECEDENT_RESOURCE_LIMIT", "diagnostic": diagnostic,
            "selection": digest(selection), "request": digest(request), "model": request["model"], "scope": request["scope"],
            "issue_utc_s": request["issue_utc_s"], "cutoff_utc_s": request["cutoff_utc_s"], "mode": request["mode"],
            "opening_state_si": None, "physical_qualification_established": False, "forecast_issued": False}
    return {**body, "identity": digest(body)}


def antecedent_report(selection, documents, availability):
    """Run the existing history reconstruction on opened JSON and verified clock tuples."""
    request, _, reviews, _ = _selection(selection)
    require(type(documents) is dict and type(availability) is dict, _CODE + "_OPENED_ORIGINALS")
    cutoff = request["cutoff_utc_s"]

    def reopen(review_pin, subject):
        original_pin = subject["original"]
        if any(pin not in documents or pin not in availability for pin in (original_pin, review_pin)):
            return None
        original, review = (_document(documents, pin) for pin in (original_pin, review_pin))
        _pair_sources(original["source"], review["source"], subject["kind"])
        payload = _payload(original, review, subject, request, selection)
        _physical_scope(original["source"], subject, payload)
        a, original_proofs = _ready(availability, original_pin, cutoff)
        b, review_proofs = _ready(availability, review_pin, cutoff)
        return {"format": history.REPLAY, "subject": subject["identity"], "proof": review_pin,
                "original": original_pin, "checker": selection["review_procedure"], "mode": review["document"]["mode"],
                "role": "issue",
                "usable_utc_s": [max(a.earliest, b.earliest), max(a.latest, b.latest)],
                "readiness_evidence": sorted(set(original_proofs) | set(review_proofs)), "payload": payload}

    try:
        with without_elapsed_deadline():
            return history.advance(request, proofs=reviews, reopen=reopen, budget=Budget(Limits(steps=selection["work"])))
    except VerificationError as error:
        if error.code not in RESOURCE_CODES | {"RATIONAL_LIMIT"}:
            raise
        return _resource_open(selection, request, error.code)
