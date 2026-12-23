"""Reconstruct the registered finite decision frame from the custodian's original SciCert module."""
from copy import deepcopy
import re

from ..core.codec import canonical, raw_digest
from ..core.errors import require

FORMAT = "scicert-prospective-decision-study/2"
_DESIGN = {"cases", "decision_transfer", "paired_skill_test"}
_CHUNK = 4096


def _encode(raw):
    from ..language.v1.modules import MAX_SOURCE_BYTES
    require(type(raw) is bytes and 0 < len(raw) <= MAX_SOURCE_BYTES, "SOURCE_DECISION_ORIGINAL")
    return [raw[i:i + _CHUNK].hex() for i in range(0, len(raw), _CHUNK)]


def _original(pin, chunks):
    from ..language.v1.modules import MAX_SOURCE_BYTES
    require(type(chunks) is list and 0 < len(chunks) <= (MAX_SOURCE_BYTES + _CHUNK - 1) // _CHUNK
            and all(type(s) is str and 0 < len(s) <= 2 * _CHUNK and len(s) % 2 == 0
                    and (i == len(chunks) - 1 or len(s) == 2 * _CHUNK)
                    and re.fullmatch("[0-9a-f]+", s)
                    for i, s in enumerate(chunks)), "SOURCE_DECISION_CHUNKS")
    raw = bytes.fromhex("".join(chunks))
    require(len(raw) <= MAX_SOURCE_BYTES and raw_digest(raw) == pin, "SOURCE_DECISION_ORIGINAL")
    return raw


def _design(source, binding, dependencies):
    from ..language.v1.decision_frame import source_design
    require(type(binding) is str and bool(binding), "SOURCE_DECISION_BINDING")
    return source_design(source, binding, dependencies=dependencies)


def _materialize(design, case_conditions, campaign_risk):
    out = deepcopy(design)
    if case_conditions is not None:
        out["decision_transfer"]["case_conditions"] = deepcopy(case_conditions)
    if campaign_risk is not None:
        out["paired_skill_test"]["campaign_risk"] = deepcopy(campaign_risk)
    return out


def verify(doc):
    from ..language.v1.modules import MAX_MODULES, MAX_TOTAL_BYTES
    frame, p = doc["source_frame"], doc["evaluation"]
    require(type(frame) is dict and set(frame) == {"sha256", "chunks", "modules", "binding"}
            and type(frame["sha256"]) is str and type(frame["modules"]) is dict and len(frame["modules"]) < MAX_MODULES
            and frame["sha256"] not in frame["modules"], "SOURCE_DECISION_FRAME")
    source = _original(frame["sha256"], frame["chunks"])
    dependencies = tuple(_original(k, chunks) for k, chunks in frame["modules"].items())
    require(len(source) + sum(map(len, dependencies)) <= MAX_TOTAL_BYTES, "SOURCE_DECISION_ORIGINALS_SIZE")
    require(type(p) is dict and p.get("decision_frame_source") == binding_receipt(doc)["source_frame"],
            "SOURCE_DECISION_PROTOCOL_BINDING")
    design = _design(source, frame["binding"], dependencies)
    require(type(p) is dict and _DESIGN <= p.keys() and type(p["decision_transfer"]) is dict
            and type(p["paired_skill_test"]) is dict, "SOURCE_DECISION_FRAME_MEANING")
    expected = _materialize(design, p["decision_transfer"].get("case_conditions"), p["paired_skill_test"].get("campaign_risk"))
    require(canonical(expected) == canonical({k: p[k] for k in _DESIGN}), "SOURCE_DECISION_FRAME_MEANING")


def prepare(source, binding, *, fit, evaluation, dependencies=(), case_conditions=None, campaign_risk=None,
            case_originals=None):
    """Prepare the unsigned study from independent host fields and exact original module bytes."""
    from ..language.v1.modules import MAX_MODULES, MAX_TOTAL_BYTES
    from . import decision_campaign, decision_study

    require(type(evaluation) is dict and (_DESIGN | {"decision_frame_source"}).isdisjoint(evaluation), "SOURCE_DECISION_SHELL")
    require(case_originals is None or case_conditions is None, "SOURCE_DECISION_CONDITION_INPUT")
    chunks = _encode(source)
    pin = raw_digest(source)
    modules = {}
    total = len(source)
    require(not isinstance(dependencies, (str, bytes, dict)) and hasattr(dependencies, "__iter__"), "SOURCE_DECISION_MODULES")
    raws = []
    for raw in dependencies:
        require(type(raw) is bytes and len(raws) + 1 < MAX_MODULES, "SOURCE_DECISION_MODULES")
        total += len(raw)
        require(total <= MAX_TOTAL_BYTES, "SOURCE_DECISION_ORIGINALS_SIZE")
        key = raw_digest(raw)
        require(key != pin and key not in modules, "SOURCE_DECISION_MODULES")
        modules[key] = _encode(raw)
        raws.append(raw)
    design = _materialize(_design(source, binding, raws), case_conditions, campaign_risk)
    p = {**deepcopy(evaluation), **design}
    for section in ("decision_scoring", "confirmation"):
        inventory = p.get(section)
        require(type(inventory) is dict and type(inventory.get("cases")) is list, "SOURCE_DECISION_CUSTODY_ROSTER")
        rows = inventory["cases"]
        require(all(type(r) is dict and type(r.get("case")) is str for r in rows), "SOURCE_DECISION_CUSTODY_ROSTER")
        indexed = {r["case"]: r for r in rows}
        require(len(indexed) == len(rows) and indexed.keys() == set(p["cases"]), "SOURCE_DECISION_CUSTODY_ROSTER")
        inventory["cases"] = [indexed[c] for c in p["cases"]]
    doc = {"format": FORMAT, "fit": deepcopy(fit), "evaluation": p,
           "source_frame": {"binding": binding, "sha256": pin, "chunks": chunks, "modules": modules}}
    p["decision_frame_source"] = binding_receipt(doc)["source_frame"]
    if case_originals is not None:
        p["decision_transfer"]["case_conditions"] = decision_campaign.frame_conditions(canonical(p), case_originals)
    decision_study._fit_evaluation(doc)
    return doc


def pins(doc):
    """Root and module identities already checked against the signed originals."""
    if doc["format"] != FORMAT:
        return set()
    frame = doc["source_frame"]
    return {frame["sha256"], *frame["modules"]}


def current_pins(con, doc):
    sources = pins(doc)
    if sources:
        withheld = con.execute("SELECT 1 FROM training_withdrawals WHERE kind='source' AND identity "
                               "IN (SELECT value FROM json_each(?)) LIMIT 1",
                               (canonical(sorted(sources)).decode("ascii"),)).fetchone()
        require(withheld is None, "SOURCE_DECISION_ORIGINAL_WITHDRAWN")
    return sources


def binding_receipt(doc):
    if doc["format"] != FORMAT:
        return {}
    frame = doc["source_frame"]
    return {"source_frame": {"sha256": frame["sha256"], "binding": frame["binding"], "modules": sorted(frame["modules"])}}
