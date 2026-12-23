"""Reconstruct a source synthesis under a host-selected review protocol."""

from collections.abc import Mapping
import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require

from ..evidence import original_bytes


NAME = "source_synthesis"
VERSION = "1.0"
OPERATOR = "assess"
_PINS = ("protocol_sha256", "corpus_sha256", "appraisal_sha256")
CONSTRUCTORS = {OPERATOR: _PINS}
INFERENCE = set()
VALIDATION = {OPERATOR}

REQUEST = "scicert-source-synthesis-selection/1"
PROTOCOL = "scicert-source-synthesis-protocol/1"
CORPUS = "scicert-source-synthesis-corpus/1"
APPRAISAL = "scicert-source-synthesis-appraisal/1"
DOCUMENT = "scicert-source-synthesis-document/1"
_LIMITS = Limits(bytes=262_144, depth=16, nodes=8192, string_chars=4096)
_MAX_SOURCES = 32
_MAX_REVIEWERS = 8
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_DIRECTIONS = frozenset({"supports", "contrary", "unclear"})


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _label(value):
    return type(value) is str and 0 < len(value) <= 96 and bool(value.strip())


def _labels(value, limit, *, minimum=0, validator=_label):
    return (type(value) is list and minimum <= len(value) <= limit
            and all(map(validator, value)) and len(value) == len(set(value)))


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)
    return value


def check_arguments(profile, value):
    require(profile == OPERATOR and isinstance(value, Mapping) and set(value) - {"format"} == set(_PINS)
            and ("format" not in value or value["format"] == "scicert-language-assess/1")
            and all(_pin(value[key]) for key in _PINS), "SYNTHESIS_ARGUMENTS")


def _protocol(value):
    code = "SYNTHESIS_PROTOCOL"
    choices = _fields(value, (
        "format", "target", "search_scope", "included_topics", "reviewers", "coding", "reporting_limits",
    ), code)
    require(choices["format"] == PROTOCOL and _label(choices["target"]) and _label(choices["search_scope"])
            and _labels(choices["included_topics"], _MAX_SOURCES, minimum=1)
            and type(choices["reviewers"]) is list
            and 2 <= len(choices["reviewers"]) <= _MAX_REVIEWERS
            and _labels(choices["reporting_limits"], _MAX_SOURCES, minimum=1), code)
    reviewers = []
    for reviewer in choices["reviewers"]:
        row = _fields(reviewer, ("identity", "role", "target"), code)
        require(_label(row["identity"]) and row["identity"] not in reviewers
                and row["role"] == "attributed-interpretation" and row["target"] == choices["target"], code)
        reviewers.append(row["identity"])
    coding = choices["coding"]
    require(type(coding) is dict and 0 < len(coding) <= _MAX_SOURCES
            and all(_label(key) and type(direction) is str and direction in _DIRECTIONS
                    for key, direction in coding.items()), code)
    return choices


def _sources(value):
    code = "SYNTHESIS_CORPUS"
    corpus = _fields(value, ("format", "sources"), code)
    rows = corpus["sources"]
    require(corpus["format"] == CORPUS and type(rows) is list and 0 < len(rows) <= _MAX_SOURCES, code)
    sources = {}
    original_ids = set()
    for item in rows:
        row = _fields(item, ("id", "topic", "document_sha256", "lineage", "citations", "state"), code)
        key, pin = row["id"], row["document_sha256"]
        require(_label(key) and key not in sources and _label(row["topic"]) and _pin(pin)
                and pin not in original_ids and _labels(row["lineage"], _MAX_SOURCES, validator=_pin)
                and _labels(row["citations"], _MAX_SOURCES) and key not in row["citations"]
                and row["state"] in ("current", "retracted", "superseded"), code)
        original_ids.add(pin)
        sources[key] = row
    require(all(set(row["citations"]) <= sources.keys() for row in sources.values()), code)
    return sources


def _dependence_groups(sources, included):
    # Keep even excluded nodes in the graph so filtering cannot break a
    # recorded link between two of the remaining reports.
    links = {key: set(row["citations"]) for key, row in sources.items()}
    owners = {}
    for key, row in sources.items():
        for cited in row["citations"]:
            links[cited].add(key)
        for lineage in row["lineage"]:
            other = owners.setdefault(lineage, key)
            links[key].add(other)
            links[other].add(key)

    known, groups = set(), []
    for key in sources:
        if key in known:
            continue
        queue, connected = [key], {key}
        while queue:
            for neighbor in links[queue.pop()] - connected:
                connected.add(neighbor)
                queue.append(neighbor)
        known.update(connected)
        selected = [member for member in included if member in connected]
        if selected:
            groups.append(selected)
    return groups


def _appraisals(value, protocol, included, originals):
    code = "SYNTHESIS_APPRAISAL"
    assessment = _fields(value, ("format", "entries"), code)
    rows = assessment["entries"]
    expected = [(key, reviewer["identity"]) for key in included for reviewer in protocol["reviewers"]]
    require(assessment["format"] == APPRAISAL and type(rows) is list and len(rows) == len(expected), code)
    appraisals = {key: [] for key in included}
    for item, pair in zip(rows, expected, strict=True):
        row = _fields(item, ("source", "reviewer", "excerpt", "code", "reason"), code)
        key, _ = pair
        require((row["source"], row["reviewer"]) == pair and _label(row["reason"])
                and _label(row["code"]) and row["code"] in protocol["coding"], code)
        index = row["excerpt"]
        require(type(index) is int and 0 <= index < len(originals[key]), "SYNTHESIS_EXCERPT")
        appraisals[key].append({
            **row, "quote": originals[key][index], "direction": protocol["coding"][row["code"]],
        })
    return appraisals


def read_adopted_request(request):
    """Read the selected protocol, corpus and appraisal identities without reading the corpus."""
    code = "SYNTHESIS_REQUEST_BINDING"
    require(type(request) is bytes, code)
    selection = _fields(decode(request, _LIMITS), ("format", *_PINS), code)
    selected = {key: selection[key] for key in _PINS}
    require(selection["format"] == REQUEST and all(_pin(value) for value in selected.values())
            and len(set(selected.values())) == len(selected), code)
    return selected


def verify(profile, value, store, request):
    check_arguments(profile, value)
    selected = read_adopted_request(request)
    require(all(value[key] == selected[key] for key in _PINS), "SYNTHESIS_REQUEST_BINDING")

    def document(pin):
        raw = original_bytes(store, pin, error_code="SYNTHESIS_ORIGINAL", nonempty=True)
        return decode(raw, _LIMITS)

    protocol = _protocol(document(selected["protocol_sha256"]))
    sources = _sources(document(selected["corpus_sha256"]))
    included = [key for key, row in sources.items()
                if row["state"] == "current" and row["topic"] in protocol["included_topics"]]
    originals = {}
    for key in included:
        original = _fields(document(sources[key]["document_sha256"]), ("format", "source", "excerpts"),
                           "SYNTHESIS_DOCUMENT")
        require(original["format"] == DOCUMENT and original["source"] == key
                and _labels(original["excerpts"], _MAX_SOURCES, minimum=1), "SYNTHESIS_DOCUMENT")
        originals[key] = original["excerpts"]
    appraisals = _appraisals(document(selected["appraisal_sha256"]), protocol, included, originals)
    groups = _dependence_groups(sources, included)
    summaries = [{"sources": group, "directions": sorted({
        row["direction"] for key in group for row in appraisals[key]
    })} for group in groups]
    return {
        "status": "OPEN",
        "synthesis": {
            "format": "scicert-source-synthesis-finding/1",
            **selected,
            "request_sha256": raw_digest(request),
            "target": protocol["target"],
            "search_scope": protocol["search_scope"],
            "included_topics": protocol["included_topics"],
            "selected_reviewers": protocol["reviewers"],
            "coding": protocol["coding"],
            "reporting_limits": protocol["reporting_limits"],
            "source_roster": list(sources.values()),
            "exclusions": [{"source": key, "reason": row["state"] if row["state"] != "current" else "outside-topic"}
                           for key, row in sources.items() if key not in included],
            "appraisals": appraisals,
            "dependence_groups": summaries,
            "disagreement_sources": [key for key, rows in appraisals.items()
                                     if len({row["direction"] for row in rows}) > 1],
            "complete_search_established": False,
            "reviewer_independence_established": False,
            "source_statement_truth_established": False,
            "mathematical_proof_established": False,
            "calibrated_probability_established": False,
            "scientific_qualification_established": False,
        },
    }
