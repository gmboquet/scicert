"""Bind measurement and mean report roots to original dimension and datum rows."""

from ..core.codec import canonical, raw_digest
from ..core.dimensions import display_exponents
from ..core.errors import require
from ..core.measures import check_unit_mean
from ..core.proof_program import outcome, root_obligations
from ..core.proof_program_kernel import original_root_proof, replay, require_original_evidence
from .closed_context_originals import original_consumer_row
from .geolean_handoff_common import fields
from .original_measure_calculation import open_calculation, open_measure_program, replay_calculation
from .workload_measurement import _digest


_CODE = "W38_CONSTRUCTOR_MEASURE"
_MEAN = "W38_CONSTRUCTOR_UNIT_MEAN"
_REPORT_FIELDS = ("model_family_identity", "output_type", "uniform_bounds", "display_unit", "display_radius",
                  "radius_type", "mean_target_scope")
_REPORT_AUDITS = ("SciCert.ProofInput.reported_binding", "SciCert.ProofInput.reported_bounds",
                  "SciCert.ProofInput.reported_display")


def _bind_unit(selection, unit_type, context, rows, budget, *, code):
    selected = fields(selection, ("dimension", "datum"), code + "_READING")
    dimension, value = original_consumer_row(context, rows, selected["dimension"], "dimension", budget,
                                             code=code + "_DECLARATION")
    require(value["dimension"] == display_exponents(unit_type["dimension"], budget), code + "_DIMENSION")
    datum = None
    if unit_type["kind"] == "point":
        datum, value = original_consumer_row(context, rows, selected["datum"], "affine-unit", budget,
                                             code=code + "_DECLARATION")
        require(value["point"]["type"] == unit_type, code + "_DATUM")
    else:
        require(selected["datum"] is None, code + "_DATUM")
    return {"dimension": dimension, "datum": datum}


def _bind_reading(selection, reading, context, rows, budget):
    return {**_bind_unit(selection, reading["unit"]["type"], context, rows, budget, code=_CODE), "reading": reading}


def bind_measure_consumers(selections, *, contexts, rows, read, installation, budget, blocked):
    """Check exact scalar readings against one closed declaration context per proof."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    groups = {pin: {} for pin in contexts}
    for row in rows:
        groups[row["context"]][row["identifier"]] = row
    bound = {}
    for selected in selections:
        budget.tick()
        fields(selected, ("context", "calculation", "readings"), _CODE + "_SELECTION")
        context = selected["context"]
        require(_digest(context) and context in groups, _CODE + "_CONTEXT")
        originals, claim, calculation = open_calculation(selected["calculation"], read, budget, code=_CODE)
        pins = calculation["originals"]
        key = (context, pins["program"], pins["request"])
        require(key not in bound, _CODE + "_DUPLICATE")
        roles = ("left", "result") if claim["right"] is None else ("left", "right", "result")
        readings = fields(selected["readings"], roles, _CODE + "_READINGS")
        bound[key] = {
            "context": context,
            "operation": claim["operation"],
            "readings": {role: _bind_reading(readings[role], claim[role], contexts[context], groups[context], budget)
                         for role in roles},
            **calculation,
        }
        if installation is not None:
            bound[key]["native"] = replay_calculation(originals, calculation, installation, budget, blocked,
                                                      code=_CODE + "_NATIVE")
    return [value for _, value in sorted(bound.items())]


def bind_unit_mean_consumers(selections, *, contexts, rows, read, installation, budget, blocked):
    """Bind a model-defined mean and its audited reporting units to original rows."""
    require(type(selections) is list and selections, _MEAN + "_SELECTION")
    groups = {pin: {} for pin in contexts}
    for row in rows:
        groups[row["context"]][row["identifier"]] = row
    bound = {}
    for entry in selections:
        budget.tick()
        selected = fields(entry, ("context", "procedure", "reading"), _MEAN + "_SELECTION")
        context = selected["context"]
        require(_digest(context) and context in groups, _MEAN + "_CONTEXT")
        pins = selected["procedure"]
        program, attachments = open_measure_program(pins, read, budget, code=_MEAN + "_PROCEDURE")
        key = (context, pins["program"], pins["request"])
        require(key not in bound, _MEAN + "_DUPLICATE")
        goal = program.goal()
        claim = goal["claim"]
        require(claim["tag"] == "atom" and claim["profile"] == "unit-mean/v1", _MEAN + "_ROOT")
        claim_pin = raw_digest(canonical(claim, budget.limits))
        require(blocked.isdisjoint((goal["expected"]["digest"], claim_pin,
                                    *program.effects, *program.validation_assumptions)), _MEAN + "_RESTRICTED")
        measure = claim["claim"]
        check_unit_mean(measure, measure["base"], budget)
        report = outcome(program, budget)
        reading = _bind_unit(selected["reading"], report["display_unit"]["type"], contexts[context], groups[context],
                             budget, code=_MEAN)
        result = {
            "context": context, "originals": dict(pins), "claim_sha256": claim_pin, "root": goal["expected"],
            **reading, **{field: report[field] for field in _REPORT_FIELDS},
            "risk_upper": measure["risk"], "conditions": root_obligations(report),
            "actual_study_sampling_established": False, "physical_qualification_established": False,
        }
        if "validation_checks" in report:
            result["validation_checks"] = report["validation_checks"]
        if installation is not None:
            native = replay(program.packet, program.request, attachments, installation, budget=budget)
            require_original_evidence(native, installation=installation, extra_audits=_REPORT_AUDITS,
                                      code=_MEAN + "_NATIVE")
            proof = original_root_proof(native)
            require(proof["source_sha256"] == pins["program"] and proof["request_sha256"] == pins["request"]
                    and proof["claim_sha256"] == claim_pin and proof["root"] == goal["expected"]
                    and all(native[field] == report[field] for field in _REPORT_FIELDS)
                    and blocked.isdisjoint((proof["proof_source_sha256"], proof["proof_object_sha256"])),
                    _MEAN + "_NATIVE")
            conditions = root_obligations(native)
            require(conditions == {**result["conditions"], "native_proof_pending": False}
                    and native.get("validation_checks") == report.get("validation_checks"), _MEAN + "_CONDITIONS")
            result["conditions"] = conditions
            result["native"] = {"binding": proof, "input_audits": native["input_audits"]}
        bound[key] = result
    return [value for _, value in sorted(bound.items())]
