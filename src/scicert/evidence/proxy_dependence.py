"""Dependence-safe proxy/archive exposure and shared-event risk accounting."""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.errors import require
from ..numerics.rational import probability, rational
from .statistical_procedures import _digest, _fields


PROXY_DEPENDENCE_FORMAT = "scicert-proxy-dependence/0.1"
_MAX_RECORDS = 256


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _provenance(value: Any) -> tuple[tuple[tuple[str, str], ...], int, int]:
    """Return bounded record ancestry without treating its digest as evidence."""
    value = _fields(value, {"derived_from", "adaptive_reuse_of", "witness"},
                    "PROXY_PROVENANCE_FIELDS")
    _digest(value["witness"], "PROXY_PROVENANCE_EVIDENCE")
    links = []
    counts = []
    for kind in ("derived_from", "adaptive_reuse_of"):
        references = value[kind]
        require(type(references) is list and len(references) <= _MAX_RECORDS,
                "PROXY_PROVENANCE_REFERENCES")
        for reference in references:
            _text(reference, "PROXY_PROVENANCE_REFERENCES")
        require(references == sorted(set(references)), "PROXY_PROVENANCE_REFERENCES")
        links.extend((reference, kind) for reference in references)
        counts.append(len(references))
    require(bool(links), "PROXY_PROVENANCE_REFERENCES")
    return tuple(links), counts[0], counts[1]


def verify_proxy_dependence(value: Any) -> dict[str, Any]:
    """Deduplicate declared inference units and sum each bad event only once.

    Declared derivation and adaptive-reuse ancestry also collapse inference
    units transitively. This is an exposure/accounting contract on one declared
    law. Digests retain empirical premises; they prove neither those premises
    nor native replay, provenance authenticity, or adaptive procedure coverage.
    """
    value = _fields(value, {"format", "law", "records", "claim"}, "PROXY_DEPENDENCE_FIELDS")
    require(value["format"] == PROXY_DEPENDENCE_FORMAT, "PROXY_DEPENDENCE_FORMAT")
    law = _fields(value["law"], {"identity", "probability_witness", "study_sampling"},
                  "PROXY_LAW_FIELDS")
    law_identity = _text(law["identity"], "PROXY_LAW_IDENTITY")
    _digest(law["probability_witness"], "PROXY_PROBABILITY_LAW")
    require(law["study_sampling"] in {"actual", "hypothetical", "synthetic"},
            "STUDY_SAMPLING")
    records = value["records"]
    require(type(records) is list and 0 < len(records) <= _MAX_RECORDS,
            "RESOURCE_LIMIT" if type(records) is list and len(records) > _MAX_RECORDS
            else "PROXY_RECORDS")
    claim = _fields(value["claim"], {
        "independence", "claimed_risk_upper", "claimed_coverage_lower_bound",
        "claimed_effective_units",
    }, "PROXY_CLAIM_FIELDS")
    require(claim["independence"] == "not-assumed", "PROXY_INDEPENDENCE_NOT_ESTABLISHED")

    record_fields = {
        "record_id", "archive_identity", "specimen_identity", "encoding_digest",
        "source_family", "proxy_type", "chronology_group", "calibration_group",
        "inference_unit", "bad_event", "bad_risk", "bad_risk_witness",
        "measurable_event_witness",
    }
    record_ids = set()
    record_bindings = {}
    provenance_links = {}
    derived_record_count = 0
    adaptive_reuse_record_count = 0
    units = {}
    archive_units = {}
    specimen_units = {}
    events = {}
    for raw_record in records:
        require(type(raw_record) is dict and
                set(raw_record) in (record_fields, record_fields | {"provenance"}),
                "PROXY_RECORD_FIELDS")
        record = raw_record
        record_id = _text(record["record_id"], "PROXY_RECORD_IDENTITY")
        require(record_id not in record_ids, "PROXY_RECORD_IDENTITY")
        record_ids.add(record_id)
        archive = _text(record["archive_identity"], "PROXY_ARCHIVE_IDENTITY")
        specimen = _text(record["specimen_identity"], "PROXY_SPECIMEN_IDENTITY")
        _digest(record["encoding_digest"], "PROXY_ARCHIVE_ENCODING")
        unit_id = _text(record["inference_unit"], "PROXY_INFERENCE_UNIT")
        event_id = _text(record["bad_event"], "PROXY_EVENT_IDENTITY")
        risk = probability(record["bad_risk"])
        _digest(record["bad_risk_witness"], "PROXY_RISK_EVIDENCE")
        _digest(record["measurable_event_witness"], "PROXY_EVENT_MEASURABILITY")
        signature = (
            archive, specimen,
            _text(record["source_family"], "PROXY_SOURCE_FAMILY"),
            _text(record["chronology_group"], "PROXY_CHRONOLOGY_GROUP"),
            _text(record["calibration_group"], "PROXY_CALIBRATION_GROUP"),
            event_id, record["bad_risk"], record["bad_risk_witness"],
            record["measurable_event_witness"],
        )
        if unit_id in units:
            require(units[unit_id]["signature"] == signature, "PROXY_SHARED_INFERENCE_UNIT")
        else:
            units[unit_id] = {
                "signature": signature, "record_ids": [], "proxy_types": set(),
                "encoding_digests": set(),
            }
        require(archive_units.setdefault(archive, unit_id) == unit_id,
                "PROXY_ARCHIVE_INFERENCE_UNIT")
        require(specimen_units.setdefault(specimen, unit_id) == unit_id,
                "PROXY_SPECIMEN_INFERENCE_UNIT")
        if event_id in events:
            require(events[event_id] == signature[5:], "PROXY_EVENT_PREMISE_MISMATCH")
        else:
            events[event_id] = signature[5:]
        units[unit_id]["record_ids"].append(record_id)
        units[unit_id]["proxy_types"].add(_text(record["proxy_type"], "PROXY_TYPE"))
        units[unit_id]["encoding_digests"].add(record["encoding_digest"])
        record_bindings[record_id] = (unit_id, *signature[2:5])
        if "provenance" in record:
            links, derived_count, adaptive_count = _provenance(record["provenance"])
            provenance_links[record_id] = links
            derived_record_count += bool(derived_count)
            adaptive_reuse_record_count += bool(adaptive_count)

    # References are resolved only after every record is parsed, so input order
    # cannot hide an unknown parent. This bounded slice permits ancestry only
    # within one declared source/chronology/calibration context.
    for record_id, links in provenance_links.items():
        for parent_id, _ in links:
            require(parent_id in record_bindings and parent_id != record_id,
                    "PROXY_PROVENANCE_REFERENCE")
            require(record_bindings[record_id][1:] == record_bindings[parent_id][1:],
                    "PROXY_PROVENANCE_PREMISE_MISMATCH")

    visit_state = {}

    def visit(record_id):
        require(visit_state.get(record_id) != 1, "PROXY_PROVENANCE_CYCLE")
        if visit_state.get(record_id) == 2:
            return
        visit_state[record_id] = 1
        for parent_id, _ in provenance_links.get(record_id, ()):
            visit(parent_id)
        visit_state[record_id] = 2

    for record_id in provenance_links:
        visit(record_id)

    # Collapse only the declared ancestry graph. Distinct bad events remain
    # distinct in the union bound even when their inference units are linked.
    unit_parents = {unit_id: unit_id for unit_id in units}

    def find(unit_id):
        while unit_parents[unit_id] != unit_id:
            unit_parents[unit_id] = unit_parents[unit_parents[unit_id]]
            unit_id = unit_parents[unit_id]
        return unit_id

    for record_id, links in provenance_links.items():
        for parent_id, _ in links:
            child = find(record_bindings[record_id][0])
            parent = find(record_bindings[parent_id][0])
            if child != parent:
                root, other = sorted((child, parent))
                unit_parents[other] = root

    effective_groups = {}
    for unit_id in units:
        effective_groups.setdefault(find(unit_id), []).append(unit_id)
    effective_units = len(effective_groups)

    risk_upper = min(Fraction(1), sum((probability(entry[1]) for entry in events.values()),
                                     Fraction(0)))
    coverage_lower = 1 - risk_upper
    require(probability(claim["claimed_risk_upper"]) == risk_upper,
            "PROXY_RISK_BUDGET")
    require(rational(claim["claimed_coverage_lower_bound"]) == coverage_lower,
            "PROXY_COVERAGE_BOUND")
    require(type(claim["claimed_effective_units"]) is int and
            claim["claimed_effective_units"] == effective_units,
            "PROXY_EFFECTIVE_UNITS")

    unit_results = []
    for unit_id, unit in sorted(units.items()):
        archive, specimen, source_family, chronology, calibration, event_id, risk, _, _ = \
            unit["signature"]
        unit_results.append({
            "inference_unit": unit_id, "archive_identity": archive,
            "specimen_identity": specimen,
            "source_family": source_family, "chronology_group": chronology,
            "calibration_group": calibration, "bad_event": event_id, "bad_risk": risk,
            "record_ids": sorted(unit["record_ids"]),
            "proxy_types": sorted(unit["proxy_types"]),
            "encoding_digests": sorted(unit["encoding_digests"]),
            "collapsed_record_count": len(unit["record_ids"]) - 1,
            "reencoded_identity_count": len(unit["encoding_digests"]),
        })
    effective_unit_results = [
        {
            "effective_inference_unit": root,
            "declared_inference_units": sorted(members),
            "record_ids": sorted(record_id for member in members
                                 for record_id in units[member]["record_ids"]),
        }
        for root, members in sorted(effective_groups.items())
    ]
    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED",
        "scheme": "shared-proxy-archive-specimen-exposure-and-identical-event-union/v1",
        "provenance_scheme": "declared-record-ancestry-effective-unit-collapse/v1",
        "theorem": "SciCert.EventBounds.finite_union",
        "law_identity": law_identity,
        "study_sampling": law["study_sampling"],
        "record_count": len(records),
        "archive_count": len(archive_units),
        "specimen_count": len(specimen_units),
        "declared_inference_units": len(units),
        "effective_inference_units": effective_units,
        "provenance_collapsed_inference_units": len(units) - effective_units,
        "provenance_record_count": len(provenance_links),
        "provenance_link_count": sum(map(len, provenance_links.values())),
        "derived_record_count": derived_record_count,
        "adaptive_reuse_record_count": adaptive_reuse_record_count,
        "unique_bad_event_count": len(events),
        "risk_upper": risk_upper,
        "coverage_lower_bound": coverage_lower,
        "independence_assumed": False,
        "product_of_marginals_used": False,
        "duplicate_or_reencoded_records_add_no_weight": True,
        "derived_or_adaptively_reused_records_add_no_independent_weight": True,
        "inference_unit_results": unit_results,
        "effective_inference_unit_results": effective_unit_results,
        "event_premises_retained": True,
        "provenance_premises_retained": True,
        "declared_provenance_authenticated": False,
        "adaptive_procedure_coverage_established": False,
        "native_profile_replay_established": False,
        "empirical_joint_law_established": False,
        "actual_study_sampling_established": False,
        "realized_target_membership": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        "not_established": [
            "empirical_premise_validity", "independence_or_product_risk",
            "additional_scientific_evidence_from_duplicates",
            "additional_scientific_evidence_from_derived_or_adaptively_reused_records",
            "declared_provenance_authenticity", "adaptive_procedure_coverage",
            "native_profile_replay", "physical_or_production_qualification",
        ],
        "resource_profile": {
            "maximum_records": _MAX_RECORDS,
            "maximum_provenance_references_per_kind_per_record": _MAX_RECORDS,
            "maximum_provenance_references": 2 * _MAX_RECORDS * _MAX_RECORDS,
            "rational_input_max_bits": 4096,
        },
    }
