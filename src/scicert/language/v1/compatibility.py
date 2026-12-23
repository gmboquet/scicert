"""Inspect a pinned original. No compilation, host selection or replay."""
from __future__ import annotations

import re

from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError
from . import compiler, execution_refusal, modules
from .ast import LanguageError


FORMAT = "scicert-record-compatibility/1"
_PIN = re.compile("sha256:[0-9a-f]{64}")
_PROGRAM = {"format", "profile", "source_sha256", "module", "version", "lock", "typed_ir",
            "bindings", "inputs", "execution_plan", "implementation", "authority", "identity"}
_OPTIONS = {"input_addresses", "typed_ir_types", "scientific", "foreign_bindings", "questions", "investigation"}
_RECEIPT = {"format", "source_sha256", "compiled_identity", "lock", "binding", "inputs", "limits",
            "outcome", "value", "diagnostic", "trace", "steps", "authority", "identity"}


def _require(ok, code, detail):
    if not ok:
        raise LanguageError(code, detail)


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _authority(record, required):
    _require(compiler.canonical(record.get("authority")) == compiler.canonical(required),
             "MIGRATION_AUTHORITY", "The recorded authority differs from this format. Recover its original checker.")


def _body(record, fields, options=()):
    _require(fields <= record.keys() and not set(record).difference(fields, options),
             "MIGRATION_FIELDS", "Unexpected or missing fields. Use the full original from its producing version.")
    body = {key: value for key, value in record.items() if key != "identity"}
    _require(compiler.digest(body) == record["identity"] and _pin(record["source_sha256"]),
             "MIGRATION_IDENTITY", "The content identity or source pin is invalid. Recover the unmodified record.")


def _lock(value, source=None):
    _require(type(value) is dict and value.get("format") == modules.LOCK_FORMAT
             and set(value) == {"format", "root", "modules", "symbols", "linked_ast_sha256",
                                "semantic_preservation_proved", "scientific_qualification_established"}
             and type(value["symbols"]) is list and _pin(value["linked_ast_sha256"])
             and value.get("semantic_preservation_proved") is False
             and value.get("scientific_qualification_established") is False
             and type(value.get("modules")) is list and value["modules"]
             and type(value.get("root")) is dict and _pin(value["root"].get("source_sha256"))
             and (source is None or value["root"]["source_sha256"] == source),
             "MIGRATION_LOCK", "Restore the original module selection and validate it against every original source.")
    return compiler.digest(value)


def _program(doc):
    _body(doc, _PROGRAM, _OPTIONS)
    _authority(doc, {"static_checking": True, "verified_compilation": False,
                     "general_semantic_preservation": False, "scientific_qualification": False})
    lock = _lock(doc["lock"], doc["source_sha256"])
    plan = doc["execution_plan"]
    _require(doc["profile"] == "exact-computation/1" and type(plan) is dict
             and plan.get("format") == compiler.PLAN_FORMAT
             and plan.get("backend") == "host-reference-interpreter/1"
             and plan.get("native_execution_established") is False
             and plan.get("typed_ir_sha256") == compiler.digest(doc["typed_ir"])
             and plan.get("module_lock_sha256") == lock
             and plan.get("source_sha256") == doc["source_sha256"],
             "MIGRATION_PLAN", "The plan no longer describes this source, lock and representation. Recompile separately.")
    for table, key in (("typed_ir_types", "typed_ir_type_table_sha256"),
                       ("scientific", "scientific_evidence_sha256"),
                       ("foreign_bindings", "foreign_bindings_sha256")):
        _require((table in doc) == (key in plan)
                 and (table not in doc or compiler.digest(doc[table]) == plan[key]),
                 "MIGRATION_PLAN", "Do not drop optional evidence or indexed types. Restore the complete artifact.")
    implementation = doc["implementation"]
    _require(type(implementation) is dict and implementation
             and all(_pin(x) for x in implementation.values()), "MIGRATION_IMPLEMENTATION",
             "Recover the complete original implementation identities.")
    if implementation != compiler._unchanged_implementation():
        return "ORIGINAL_ENVIRONMENT_REQUIRED", "Restore the producing frontend or recompile as a new result."
    return "RECONSTRUCTION_REQUIRED", "Call validate_compilation with original source, imports and bindings."


def _execution(doc):
    _body(doc, _RECEIPT)
    _lock(doc["lock"], doc["source_sha256"])
    _require(_pin(doc["compiled_identity"]) and doc["outcome"] in ("SUCCESS", "RESOURCE_LIMIT", "FAILED")
             and type(doc["inputs"]) is dict and type(doc["limits"]) is dict and type(doc["binding"]) is str
             and type(doc["trace"]) is list and type(doc["steps"]) is int and doc["steps"] >= 0,
             "MIGRATION_EXECUTION", "Recover the original execution record including its inputs, trace and limits.")
    _authority(doc, {"execution_completed": doc["outcome"] == "SUCCESS", "verified_compilation": False,
                     "scientific_qualification": False, "rsi_eligibility": False})
    compiler._limits(doc["limits"])
    return "REPLAY_REQUIRED", "Call replay_source with the original module closure, binding environment and inputs."


def _read(raw, kind):
    from . import answers, api, certificates, scientific, source_package, studies, workflow_native


    if kind == source_package.FORMAT:
        doc = source_package._document(raw, raw_digest(raw))
        return doc, "SOURCES_REQUIRED", "Resolve the selected package from the original, explicit source roots."
    if kind in ("scicert-df01-published-study-certificate/1", "scicert-df01-mathematical-certificate/1"):
        raise LanguageError("MIGRATION_PROOF_INPUTS",
                            "Reopen the selected preparation, original compiler and proof environment for this certificate.")
    if kind == "scicert-language-supplied-solver-review/1":
        raise LanguageError("MIGRATION_SOLVER_INPUTS",
                            "Use the supplied-result reader with its independent selection, solver packet and request.")
    if kind == certificates.FORMAT:
        # Only certificate diagnostics may use finite JSON floating point numbers.
        return certificates.decode_artifact(raw), "REVIEW_REQUIRED", "Reconstruct the claim and verify its proof scope."
    doc = compiler.decode_json(raw)
    _require(type(doc) is dict and type(doc.get("format")) is str, "MIGRATION_FORMAT",
             "Select a complete record with a versioned format field.")
    _require(doc["format"] == kind, "MIGRATION_FORMAT",
             "The selected type or version differs from the original. Do not relabel the record.")

    if kind == "scicert-source-package-host/1":
        _require(doc.keys() == {"format", "scicert_build"} and _pin(doc["scicert_build"]),
                 "MIGRATION_FIELDS", "Recover the exact host descriptor and build identity.")
        return doc, "REVIEW_REQUIRED", "Compare the original build with a newly measured, independently selected host."
    if kind in (studies.REVIEW, studies.PREDICTION):
        _require(all(_pin(doc.get(field)) for field in ("source_sha256", "checker", "registry"))
                 and doc.get("kernel_proof_established") is False
                 and doc.get("empirical_qualification_established") is False, "MIGRATION_AUTHORITY",
                 "Recover the original study scope, source, checker and registry.")
        if kind == studies.REVIEW and (
                doc.get("profile") == "evidence-study/1" or
                doc.get("profile") == "scicert-author-study-plan/1" and doc.get("target") == "evidence-study/1"):
            from .studies.evidence_contract import read_retained_study
            read_retained_study(raw, original_sha256=raw_digest(raw))
            return doc, "REPLAY_REQUIRED", "Reconstruct the same study phase, charter, locks and available observations."
        _require(type(doc.get("profile")) is str and type(doc.get("status")) is str,
                 "MIGRATION_FIELDS", "Select the original study record with its declared profile and outcome.")
        if kind == studies.PREDICTION:
            _require(doc["profile"] == studies.PROFILE and type(doc.get("plan")) is dict
                     and not {"data_sha256", "claims", "assessment", "disposition"}.intersection(doc),
                     "MIGRATION_PHASE", "A forecast must be reconstructed before opening assessment data.")
            return doc, "REPLAY_REQUIRED", "Replay the prediction from its original source without assessment rows."
        if doc["profile"] == studies.PROFILE:
            forecast = doc.get("forecast")
            _require(type(forecast) is dict and forecast.get("format") == studies.PREDICTION
                     and raw_digest(studies.encoded(forecast)) == doc.get("forecast_sha256")
                     and all(doc.get(k) == forecast.get(k) for k in ("source_sha256", "checker", "registry"))
                     and _pin(doc.get("data_sha256")), "MIGRATION_CHAIN",
                     "Recover the matching original forecast and the independent confirmation table.")
            return doc, "REPLAY_REQUIRED", "Replay the original study with its selected forecast and data bytes."
        raise LanguageError("MIGRATION_STUDY_PROFILE",
                            "Use replay_study or the source-study reader with the original profile and stage.")
    if kind == compiler.PROGRAM_FORMAT:
        return (doc, *_program(doc))
    if kind == compiler.RECEIPT_FORMAT:
        return (doc, *_execution(doc))
    if kind == execution_refusal.FORMAT:
        execution_refusal.validate(doc)
        return doc, "REFUSAL_RETAINED", "Replay the refusal under the original budget. A larger budget starts a new run."
    if kind == modules.LOCK_FORMAT:
        _lock(doc)
        return doc, "SOURCES_REQUIRED", "Use validate_lock against the selected source and exact dependency bytes."
    if kind == api.FORMAT:
        api.inspect_workflow(doc)
        _require(doc.get("profile") is None or doc.get("profile") in api.PROFILES,
                 "MIGRATION_PROFILE", "Restore the original workflow profile and checker.")
        compilation = doc["evidence"]["compilation"]
        receipt = doc["evidence"]["execution"]
        stale = False
        for key, check in (("compilation", _program), ("execution", _execution)):
            part = doc["evidence"][key]
            if part is not None:
                if key == "execution" and type(part) is dict and part.get("format") == execution_refusal.FORMAT:
                    execution_refusal.validate(part)
                else:
                    expected = compiler.PROGRAM_FORMAT if key == "compilation" else compiler.RECEIPT_FORMAT
                    _require(type(part) is dict and part.get("format") == expected, "MIGRATION_FORMAT",
                             "The workflow contains an unexpected record type. Restore its original evidence.")
                    if check(part)[0] == "ORIGINAL_ENVIRONMENT_REQUIRED":
                        stale = True
        if compilation is not None and receipt is not None:
            _require(compilation["identity"] == receipt["compiled_identity"]
                     and compilation["source_sha256"] == receipt["source_sha256"],
                     "MIGRATION_CHAIN", "The execution belongs to a different compilation. Restore the original pair.")
        if stale:
            return doc, "ORIGINAL_ENVIRONMENT_REQUIRED", "Recover the original frontend before replaying the workflow."
        return doc, "REPLAY_REQUIRED", "Use replay_workflow with the original request, lock, backend and evidence."
    if kind == workflow_native.FORMAT:
        workflow_native.inspect_composed_native_review(doc)
        return doc, "REVIEW_REQUIRED", "Reopen the original assumptions and replay each selected proof."
    if kind in (answers.ASSESSMENT, answers.NATIVE_ASSESSMENT):
        answers.inspect_answers(doc)
        return doc, "REPLAY_REQUIRED", "Replay both answers against the same independently selected task."
    if kind in ("scicert-language-scientific-inspection/1", scientific.VERIFICATION_FORMAT):
        _authority(doc, scientific.AUTHORITY)
        _require(_pin(doc.get("source_sha256")) and type(doc.get("obligations")) is list
                 and type(doc.get("module")) is str and type(doc.get("version")) is str,
                 "MIGRATION_FIELDS", "Restore the complete original scientific declaration context.")
        if kind == scientific.VERIFICATION_FORMAT:
            _require(type(doc.get("results")) is dict and _pin(doc.get("checker_build")),
                     "MIGRATION_FIELDS", "Recover the checker identity and original scientific findings.")
            return doc, "REVIEW_REQUIRED", "Rebuild the binding and verify against the same independent originals."
        _require(doc.get("host_verification_status") == "NOT_PERFORMED", "MIGRATION_AUTHORITY",
                 "Inspection cannot establish a scientific result.")
        return doc, "RECONSTRUCTION_REQUIRED", "Rebind the source before requesting scientific verification."
    comparisons = {
        "scicert-investigation-simulation/1": ("simulate", ("held_data_read", "scientific_qualification",
                                                            "production_delivery", "rsi_eligibility",
                                                            "proof_established", "execution_authorized")),
        "scicert-investigation-inference/1": ("estimate", ("held_read", "prediction_authorized", "model_selected",
                                                          "scientific_qualification", "rsi_eligibility")),
        "scicert-graph-cycle/1": ("cycle", ("observations_visible", "prediction_authorized",
                                           "risk_established", "improvement", "promotion")),
    }
    if kind in comparisons:
        method, flags = comparisons[kind]
        _authority(doc, dict.fromkeys(flags, False))
        _require(doc.get("identity") == compiler.digest({k: v for k, v in doc.items() if k != "identity"})
                 and _pin(doc.get("source" if method == "cycle" else "source_sha256"))
                 and _pin(doc.get("graph")) and type(doc.get("binding")) is str,
                 "MIGRATION_IDENTITY", "Restore the complete original source and its matching investigation record.")
        return doc, "REPLAY_REQUIRED", f"Use {method} with the original binding, dependencies and receipt."
    if kind in (compiler.PLAN_FORMAT, scientific.COMPILATION_FORMAT, certificates.COMPILATION_FORMAT):
        raise LanguageError("MIGRATION_FRAGMENT", "Select the complete typed-source artifact containing this fragment.")
    raise LanguageError("MIGRATION_UNSUPPORTED",
                        "Use the format-specific reader or the original installation. No automatic conversion is safe.")


def inspect_compatibility(raw: bytes, *, expected_sha256: str, expected_format: str) -> dict:
    """Classify one retained envelope against a separately recorded type and exact byte pin."""
    _require(type(raw) is bytes and len(raw) <= compiler.MAX_WIRE_BYTES, "MIGRATION_INPUT",
             "Supply one bounded, original UTF-8 JSON file as bytes.")
    _require(_pin(expected_sha256) and raw_digest(raw) == expected_sha256, "MIGRATION_SELECTION",
             "The original differs from the selected bytes. Retrieve the selected original without reformatting it.")
    _require(type(expected_format) is str and 0 < len(expected_format) <= 160, "MIGRATION_FORMAT",
             "Supply the exact format and version from the original inventory.")
    try:
        doc, status, action = _read(raw, expected_format)
    except LanguageError:
        raise
    except (VerificationError, AttributeError, KeyError, IndexError, TypeError, ValueError, OverflowError) as error:
        raise LanguageError("MIGRATION_FIELDS", "Malformed envelope. Recover the full original with its producing checker.") from error
    return {"format": FORMAT, "original_format": expected_format, "original_sha256": expected_sha256,
            "record_identity": doc.get("identity") if _pin(doc.get("identity")) else None,
            "status": status, "next_action": action, "record_only": True,
            "replay_performed": False, "verification_performed": False, "authority_granted": False}
