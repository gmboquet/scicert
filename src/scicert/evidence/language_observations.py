"""Check a selected adopted interval validation in an original language workflow receipt."""
from collections.abc import Mapping
import re

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..policy.trust_snapshot import TrustSnapshot
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index


REQUEST_FORMAT = "scicert-selected-interval-workflow-request/1"
RESULT_FORMAT = "scicert-selected-interval-workflow-result/1"
PROVENANCE_REQUEST = "scicert-selected-interval-workflow-provenance-request/1"
PROVENANCE_RESULT = "scicert-selected-interval-workflow-provenance-result/1"
FROZEN_PREDICTION_REQUEST = "scicert-selected-interval-workflow-provenance-request/2"
FROZEN_PREDICTION_RESULT = "scicert-selected-interval-workflow-provenance-result/2"
OBSERVED_PREDICTION_REQUEST = "scicert-selected-interval-workflow-provenance-request/3"
OBSERVED_PREDICTION_RESULT = "scicert-selected-interval-workflow-provenance-result/3"
PREDICTION_CHECKPOINT = "scicert-interval-workflow-prediction-checkpoint/1"
_PREFIX = "LANGUAGE_INTERVAL_WORKFLOW"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_DECISIONS = ("LOCAL_DECISION_VERIFIED", "OPEN", "REJECTED")
_IDENTIFICATION = ("point", "set-valued", "unresolved")
_FINDING_FLAGS = (
    "native_proof_established",
    "physical_qualification_established",
    "empirical_qualification_established",
    "request_adoption_chronology_authenticated",
    "probabilistic_coverage_established",
)


def _object(value, code):
    require(type(value) is dict, code)
    return value


def _find_interval_result(receipt, *, source_pin, binding, request_pin, checker_pin, context_pin, attachment_pins):
    code = _PREFIX + "_LINEAGE"
    source, request = (_object(receipt.get(key), code) for key in ("source", "request"))
    require(source.get("sha256") == source_pin and request.get("attachments") == attachment_pins, code)
    requests = _object(request.get("verification_requests_sha256"), code)
    require(requests == {binding: request_pin}, code)
    evidence = _object(receipt.get("evidence"), code)
    admission = _object(evidence.get("admission"), code)
    verification = _object(evidence.get("verification"), code)
    require(admission.get("format") == "scicert-language-scientific-admission/1"
            and verification.get("format") == "scicert-language-scientific-verification/1", code)
    for record in (admission, verification):
        require(record.get("source_sha256") == source_pin and record.get("context_identity") == context_pin, code)
    require(verification.get("checker_build") == checker_pin and type(admission.get("bindings")) is list, code)
    admitted = [row for row in admission["bindings"] if _object(row, code).get("name") == binding]
    require(len(admitted) == 1 and (admitted[0].get("category"), admitted[0].get("profile")) ==
            ("validation", "interval_validation"), code)
    replay = _object(_object(receipt.get("layers"), code).get("replay"), code)
    require((replay.get("status"), replay.get("verdict")) == ("REPLAYED", "ESTABLISHED")
            and replay.get("fresh_evaluation") is True and replay.get("source_sha256") == source_pin
            and replay.get("context_identity") == context_pin, code)
    finding = _object(_object(verification.get("results"), code).get(binding), code)
    require(finding.get("format") == "scicert-interval-quantitative-validation-witness/0.1"
            and finding.get("checker_build") == checker_pin and finding.get("adopted_request_sha256") == request_pin, code)
    lineage = _object(finding.get("language_binding"), code)
    require((lineage.get("format"), lineage.get("name"), lineage.get("category"), lineage.get("profile"),
             lineage.get("source_sha256")) ==
            ("scicert-language-scientific-binding/1", binding, "validation", "interval_validation", source_pin)
            and lineage.get("verification_separate_from_admission") is True, code)
    return finding


def _decision(finding):
    code = _PREFIX + "_FINDING"
    status, empirical = (finding.get(key) for key in ("status", "empirical_decision"))
    identification = finding.get("identified_mode")
    require(status in _DECISIONS and empirical in _DECISIONS and identification in _IDENTIFICATION, code)
    coverage = _object(finding.get("pirt_coverage"), code).get("status")
    require(coverage in ("OPEN", "LOCAL_PIRT_COVERAGE_VERIFIED"), code)
    expected = "OPEN" if coverage == "OPEN" and empirical == "LOCAL_DECISION_VERIFIED" else empirical
    require(status == expected, code)
    return {"status": status, "empirical_decision": empirical, "identified_mode": identification,
            "phenomenon_coverage_open": coverage == "OPEN"}


def _replayed_interval_workflow(workflow, selection, attachments, restricted=(), *, verify_provenance=None,
                                protected_originals=()):
    from ..language.v1 import api

    code = _PREFIX + "_REQUEST"
    require(type(workflow) is bytes and type(selection) is bytes and isinstance(attachments, Mapping), code)
    require(0 < len(workflow) <= LIMITS.bytes, _PREFIX + "_RECEIPT")
    selected = fields(decode(selection, LIMITS), (
        "format", "workflow_sha256", "source", "dependencies", "binding",
        "checker_sha256", "context_sha256", "allowance_request", "attachments",
    ), code)
    require(selected["format"] == REQUEST_FORMAT and selected["workflow_sha256"] == raw_digest(workflow), code)
    require(type(selected["binding"]) is str and selected["binding"], code)
    require(all(type(selected[key]) is str and _DIGEST.fullmatch(selected[key])
                for key in ("checker_sha256", "context_sha256")), code)
    require(type(selected["dependencies"]) is list and type(selected["attachments"]) is list
            and selected["attachments"], code)
    selection_pin = raw_digest(selection)
    roots = {selection_pin, selected["workflow_sha256"]}
    require((roots | {selected["checker_sha256"], selected["context_sha256"]}).isdisjoint(restricted),
            _PREFIX + "_RESTRICTED")
    read = original_reader(attachments.__getitem__, roots | set(restricted), prefix=_PREFIX)
    budget = Budget(LIMITS)

    def original(reference):
        return read(verify_source_index(reference, read, budget, prefix=_PREFIX), LIMITS.bytes)

    binding = selected["binding"]
    if verify_provenance is not None:
        early_inputs = (selected["source"], selected["allowance_request"], *selected["dependencies"])
        early_pins = [fields(ref, ("sha256", "bytes"), code)["sha256"] for ref in early_inputs]
        attachment_pins = [fields(ref, ("sha256", "bytes"), code)["sha256"] for ref in selected["attachments"]]
        require(all(type(pin) is str and _DIGEST.fullmatch(pin) for pin in (*early_pins, *attachment_pins)), code)
        require(set(early_pins).isdisjoint(set(attachment_pins) | set(protected_originals)),
                _PREFIX + "_PROVENANCE_ALIAS")
    source = original(selected["source"])
    dependencies = tuple(map(original, selected["dependencies"]))
    adopted_request = original(selected["allowance_request"])
    checked = None
    if verify_provenance is not None:
        checked = verify_provenance(source, dependencies, adopted_request, binding)
    materials = {}
    for ref in selected["attachments"]:
        raw = original(ref)
        require(ref["sha256"] not in materials, code)
        materials[ref["sha256"]] = raw

    receipt = _object(decode(workflow, LIMITS), _PREFIX + "_RECEIPT")
    require(receipt.get("format") == api.FORMAT and receipt.get("profile") == "owned-scientific-denotations/v1",
            _PREFIX + "_RECEIPT")
    finding = _find_interval_result(
        receipt, source_pin=selected["source"]["sha256"], binding=binding,
        request_pin=selected["allowance_request"]["sha256"], checker_pin=selected["checker_sha256"],
        context_pin=selected["context_sha256"], attachment_pins=list(materials),
    )
    authority = fields(receipt.get("authority"), api.AUTHORITY, _PREFIX + "_AUTHORITY")
    require(all(flag is False for flag in authority.values())
            and all(finding.get(name) is False for name in _FINDING_FLAGS)
            and finding.get("physical_qualification") == "NOT_ESTABLISHED"
            and finding.get("intended_use_qualification") == "NOT_ESTABLISHED", _PREFIX + "_AUTHORITY")
    decision = _decision(finding)
    fresh = api.replay_workflow(source, receipt, dependencies=dependencies,
                                requests={binding: adopted_request}, attachments=materials)
    require(fresh["layers"]["replay"].get("verdict") == "ESTABLISHED"
            and canonical(fresh, LIMITS) == canonical(receipt, LIMITS), _PREFIX + "_REPLAY")
    result = {
        "format": RESULT_FORMAT, **decision,
        "selection_sha256": selection_pin, "workflow_sha256": selected["workflow_sha256"],
        "source_sha256": selected["source"]["sha256"], "checker_sha256": selected["checker_sha256"],
        "context_sha256": selected["context_sha256"], "binding": binding,
        "request_sha256": selected["allowance_request"]["sha256"], "attachments": list(materials),
        "source_workflow_recomputed": True, "native_proof_established": False,
        "independent_acquisition_established": False, "request_adoption_chronology_authenticated": False,
        "physical_qualification_established": False, "empirical_qualification_established": False,
        "intended_use_qualification": "NOT_ESTABLISHED",
    }
    return result, finding, checked


def verify_selected_interval_workflow(workflow, *, selection, attachments):
    """Recompute a selected result with its exact source, request and sorted attachment roster."""
    result, *_ = _replayed_interval_workflow(workflow, selection, attachments)
    return result


def _frozen_predictions(original, checkpoint, signed_checkpoint, records, occupied, *, station_fit=False):
    code = _PREFIX + "_CHECKPOINT"
    checkpoint_pin, raw = original(checkpoint)
    require(checkpoint_pin == signed_checkpoint, code)
    declared = fields(decode(raw, LIMITS), ("format", "model", "predictions"), code)
    require(declared["format"] == PREDICTION_CHECKPOINT, code)
    model, _ = original(declared["model"])
    require(model not in occupied | {checkpoint_pin}, code)

    expected = {
        row["id"]: {"partition": row["partition"], "study": row["study"], "series": row["series"],
                    "regime": row["regime"], "unit": row["unit"], "model_output": row["model_output"],
                    "operator_sha256": row["operator_digest"], "calibration_sha256": row["calibration_digest"]}
        for row in records if row["partition"] in ("validation", "replication")
    }
    predictions = declared["predictions"]
    if station_fit:
        from .station_calibration_lineage import kelvin_dimension

        require(type(predictions) is dict and all(type(row) is dict and row.get("unit") == "K"
                                                 for row in predictions.values()), code)
        predictions = {name: {**row, "unit": kelvin_dimension()} for name, row in predictions.items()}
    require(expected and canonical(predictions, LIMITS) == canonical(expected, LIMITS),
            _PREFIX + "_PREDICTION_BINDING")
    return {"checkpoint_sha256": checkpoint_pin, "model_sha256": model, "predictions": expected,
            "signed_checkpoint_outputs_match": True, "checkpoint_execution_established": False}


def verify_selected_interval_workflow_provenance(workflow, *, selection, adopted_selection_sha256,
                                                attachments, trust, now, max_age, protected_originals=None):
    """Verify the signed acquisition releases for the same source-bound interval finding."""
    from ..language.v1 import scientific
    from .validation_provenance import verify_validation_provenance

    code = _PREFIX + "_PROVENANCE"
    require(type(workflow) is bytes and type(selection) is bytes and isinstance(attachments, Mapping), code)
    require(0 < len(workflow) <= LIMITS.bytes, _PREFIX + "_RECEIPT")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _PREFIX + "_TRUST")
    selected = decode(selection, LIMITS)
    require(type(selected) is dict and selected.get("format") in (
        PROVENANCE_REQUEST, FROZEN_PREDICTION_REQUEST, OBSERVED_PREDICTION_REQUEST,
    ), code)
    observed = selected["format"] == OBSERVED_PREDICTION_REQUEST
    frozen = observed or selected["format"] == FROZEN_PREDICTION_REQUEST
    extra = ("prediction_checkpoint", "checkpoint_execution") if observed else (("prediction_checkpoint",) if frozen else ())
    fields(selected, ("format", "workflow_selection", "provenance_selection", *extra), code)
    selection_pin = raw_digest(selection)
    require(selection_pin == adopted_selection_sha256, code)
    blocked = trust.withdrawn | trust.advisories
    roots = {selection_pin, raw_digest(workflow), trust.identity()}
    require(roots.isdisjoint(blocked), _PREFIX + "_RESTRICTED")
    host_protected = frozenset() if protected_originals is None else protected_originals
    require(type(host_protected) is frozenset and all(type(pin) is str and _DIGEST.fullmatch(pin)
                                                     for pin in host_protected), code)
    require(roots.isdisjoint(host_protected), _PREFIX + "_PROVENANCE_ALIAS")
    read = original_reader(attachments.__getitem__, roots | blocked, prefix=_PREFIX)
    budget = Budget(LIMITS)
    def original(ref):
        pin = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return pin, read(pin, ref["bytes"])

    selection_roles = ("workflow_selection", "provenance_selection")
    selection_pins = [fields(selected[role], ("sha256", "bytes"), code)["sha256"] for role in selection_roles]
    require(all(type(pin) is str and _DIGEST.fullmatch(pin) for pin in selection_pins), code)
    require(host_protected.isdisjoint(selection_pins), _PREFIX + "_PROVENANCE_ALIAS")
    originals = {role: original(selected[role])[1] for role in selection_roles}
    require(selected["workflow_selection"]["sha256"] != selected["provenance_selection"]["sha256"], code)
    checkpoint = fields(selected["prediction_checkpoint"], ("sha256", "bytes"), code) if frozen else None

    def checkpoint_gate(*, checkpoint_raw, **scope):
        from .interval_checkpoint_execution import verify_checkpoint_execution

        declaration = fields(decode(checkpoint_raw, LIMITS), ("format", "model", "predictions"), _PREFIX + "_CHECKPOINT")
        require(declaration["format"] == PREDICTION_CHECKPOINT, _PREFIX + "_CHECKPOINT")
        workflow_selection = decode(originals["workflow_selection"], LIMITS)
        return verify_checkpoint_execution(
            selected["checkpoint_execution"], model=declaration["model"], checker=workflow_selection["checker_sha256"],
            trust=trust, predictions=declaration["predictions"], **scope,
        )

    def verify_provenance(source, dependencies, request, binding):
        admitted = scientific.bind_source(source, dependencies=dependencies).binding(binding)
        require(admitted.category == "validation" and admitted.profile == "interval_validation"
                and admitted.language_source_sha256 == raw_digest(source), code)
        packet = canonical({key: value for key, value in admitted.value.items() if key != "pirt_coverage"}, LIMITS)
        return verify_validation_provenance(
            packet, request=request, selection=originals["provenance_selection"],
            adopted_selection_sha256=selected["provenance_selection"]["sha256"],
            attachments=attachments, trust=trust, now=now, max_age=max_age, expected_checkpoint=checkpoint,
            protected_originals=protected_originals, checkpoint_gate=checkpoint_gate if observed else None,
        )

    result, finding, checked = _replayed_interval_workflow(
        workflow, originals["workflow_selection"], attachments, blocked, verify_provenance=verify_provenance,
        protected_originals=host_protected,
    )
    empirical = checked["measurement_validation"]
    keys = ("empirical_decision", "identified_mode", "observation_records", "held_out_excess_interval")
    require(canonical({key: empirical[key] for key in keys}, LIMITS) ==
            canonical({key: finding[key] for key in keys}, LIMITS), code)
    provenance = {key: value for key, value in checked.items() if key != "measurement_validation"}
    combined = {
        "format": PROVENANCE_RESULT, "selection_sha256": selection_pin,
        "workflow": result, "measurement_provenance": provenance,
        "status": result["status"], "physical_qualification": "NOT_ESTABLISHED",
    }
    if frozen:
        records = empirical["observation_records"]
        occupied = {result["source_sha256"], result["request_sha256"],
                    selected["workflow_selection"]["sha256"], selected["provenance_selection"]["sha256"]}
        occupied.update(row[key] for row in records
                        for key in ("source_digest", "operator_digest", "calibration_digest", "calibration_source_digest"))
        occupied.update(checked[key] for key in ("design_sha256", "packet_sha256"))
        occupied.update(release["release_sha256"] for release in checked["measurement_releases"])
        checkpoint_result = checked.get("observed_checkpoint_execution")
        combined["prediction_checkpoint"] = _frozen_predictions(
            original, selected["prediction_checkpoint"], checked["checkpoint_sha256"], records, occupied,
            station_fit=bool(checkpoint_result and checkpoint_result.get("station_fit_raw_sources_bound")),
        )
        combined["format"] = OBSERVED_PREDICTION_RESULT if observed else FROZEN_PREDICTION_RESULT
    return combined
