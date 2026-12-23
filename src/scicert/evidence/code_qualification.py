"""Retained producer code evidence, independent of per-instance certificates."""
from __future__ import annotations

import ast
from collections.abc import Mapping
import math
import re
from decimal import Context, Decimal, localcontext
from fractions import Fraction
from typing import Any

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.method_governance import EffectiveAdmission, UnifiedAdmissionRegistry
from ..core.profile_witness import validate_witness_payload
from ..numerics.rational import format_q, rational
from ..policy.trust_snapshot import TrustSnapshot


SOURCE_SELECTION = "scicert-code-qualification-source-selection/1"
SOURCE_SCOPE = "scicert-code-study-scope/1"
SOURCE_REFERENCE = "scicert-code-study-reference/1"
SOURCE_RUN = "scicert-code-study-run/1"
SOURCE_RESULT = "scicert-code-qualification-source-result/1"
SAMPLED_SELECTION = "scicert-code-qualification-source-selection/2"
SAMPLED_REFERENCE = "scicert-code-study-sampled-reference/1"
SAMPLED_OUTPUT = "scicert-code-study-sampled-output/1"
SAMPLED_RESULT = "scicert-code-qualification-source-result/2"
RECOMPUTED_SELECTION = "scicert-code-qualification-source-selection/3"
RECOMPUTED_REFERENCE = "scicert-code-study-reference-cases/1"
RECOMPUTED_RUN = "scicert-code-study-run/2"
RECOMPUTED_OUTPUT = "scicert-code-study-case-output/1"
RECOMPUTED_RESULT = "scicert-code-qualification-source-result/3"
DEPENDENCY_AXIOM_REVIEW = "scicert-code-dependency-axiom-review/1"
DEPENDENCY_LICENSE_REVIEW = "scicert-code-dependency-license-review/1"


def _declared_python_symbols(tree, prefix=""):
    for item in tree.body:
        if isinstance(item, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            name = prefix + item.name
            yield name
            if isinstance(item, ast.ClassDef):
                yield from _declared_python_symbols(item, name + ".")


def verify_reviewed_python_source(raw, item):
    """Check the exact retained source and its declared names without importing it."""
    path = item["path"]
    require(raw_digest(raw) == item["sha256"], "MIXLE_UPSTREAM_BLOB", path)
    declared = set(_declared_python_symbols(ast.parse(raw, filename=path)))
    require(set(item["symbols"]) <= declared, "MIXLE_UPSTREAM_SYMBOL", path)


def _fields(value: Any, names: set[str]) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, "CODE_QUALIFICATION_FIELDS")
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None, code)
    return value


def _log_ratio(old: Fraction, new: Fraction) -> Decimal:
    increment = (old - new) / new
    delta = Decimal(increment.numerator) / Decimal(increment.denominator)
    # For tiny increments log(1+delta)/delta differs from one by at most delta/2.
    return delta if delta.adjusted() <= -24 else (1 + delta).ln()


def evaluate_code_qualification(value: Any) -> dict[str, Any]:
    value = _fields(value, {"format", "producer", "studies", "implementations", "dependencies", "review"})
    require(value["format"] == "scicert-code-qualification/0.1", "CODE_QUALIFICATION_FORMAT")
    producer = _fields(value["producer"], {"name", "source_digest", "build_digest", "witness_schema"})
    require(type(producer["name"]) is str and producer["name"], "PRODUCER_IDENTITY")
    _digest(producer["source_digest"], "PRODUCER_SOURCE")
    _digest(producer["build_digest"], "PRODUCER_BUILD")
    require(type(producer["witness_schema"]) is str and producer["witness_schema"], "WITNESS_SCHEMA")
    studies = value["studies"]
    require(type(studies) is list and studies, "RETAINED_CODE_STUDIES")
    observed_orders = []
    retained_run_records = set()
    for study in studies:
        study = _fields(study, {"kind", "analytical_reference", "runs"})
        require(study["kind"] in ("manufactured-or-exact-reference", "observed-order", "conservation", "numerical-comparison"), "CODE_STUDY_KIND")
        _digest(study["analytical_reference"], "ANALYTICAL_REFERENCE")
        require(type(study["runs"]) is list and len(study["runs"]) >= 2, "RETAINED_RUNS")
        previous = None
        for run in study["runs"]:
            run = _fields(run, {"source_digest", "build_digest", "record_digest", "origin", "mesh", "error"})
            require(run["source_digest"] == producer["source_digest"] and run["build_digest"] == producer["build_digest"], "STALE_BUILD_QUALIFICATION")
            _digest(run["record_digest"], "RETAINED_RUN_RECORD")
            require(run["record_digest"] not in retained_run_records, "DUPLICATE_RETAINED_RUN")
            retained_run_records.add(run["record_digest"])
            require(run["origin"] == "real-retained-run", "PRODUCER_PASS_FLAG")
            mesh, error = rational(run["mesh"]), rational(run["error"])
            require(mesh > 0 and error >= 0, "CONVERGENCE_DATA")
            if previous is not None and study["kind"] == "observed-order":
                old_mesh, old_error = previous
                require(mesh < old_mesh and 0 < error < old_error, "CONVERGENCE_DATA")
                with localcontext(Context(prec=56)):
                    order = float(_log_ratio(old_error, error) / _log_ratio(old_mesh, mesh))
                require(math.isfinite(order) and order > 0, "CONVERGENCE_ORDER_RANGE")
                observed_orders.append(order)
            previous = (mesh, error)
    implementations = value["implementations"]
    require(type(implementations) is list and len(implementations) >= 2, "PRODUCER_REPLACEABILITY")
    identities = set()
    for implementation in implementations:
        implementation = _fields(implementation, {"source_digest", "build_digest", "witness_schema", "verifier_authority"})
        _digest(implementation["source_digest"], "IMPLEMENTATION_SOURCE")
        _digest(implementation["build_digest"], "IMPLEMENTATION_BUILD")
        require(implementation["witness_schema"] == producer["witness_schema"], "WITNESS_CONTRACT_MISMATCH")
        require(implementation["verifier_authority"] is False, "PRODUCER_AUTHORITY_OVERCLAIM")
        identities.add((implementation["source_digest"], implementation["build_digest"]))
    require(
        len({source for source, _ in identities}) == len(implementations)
        and len({build for _, build in identities}) == len(implementations),
        "PRODUCER_INDEPENDENCE",
    )
    require((producer["source_digest"], producer["build_digest"]) in identities, "PRODUCER_IMPLEMENTATION_MISSING")
    dependencies = value["dependencies"]
    require(type(dependencies) is list, "DEPENDENCY_REVIEW")
    modules = set()
    for dependency in dependencies:
        dependency = _fields(dependency, {"module", "status", "source_digest", "axiom_review", "license_review"})
        module = dependency["module"]
        require(type(module) is str and module, "DEPENDENCY_MODULE")
        require(module not in modules, "DEPENDENCY_DUPLICATE_MODULE", module)
        modules.add(module)
        require(dependency["status"] in ("reviewed", "omitted"), "DEPENDENCY_STATUS")
        if dependency["status"] == "reviewed":
            _digest(dependency["source_digest"], "DEPENDENCY_PIN")
            _digest(dependency["axiom_review"], "DEPENDENCY_AXIOM_REVIEW")
            _digest(dependency["license_review"], "DEPENDENCY_LICENSE_REVIEW")
        else:
            require(dependency["source_digest"] is None and dependency["axiom_review"] is None and dependency["license_review"] is None, "DEPENDENCY_OMISSION")
    review = _fields(value["review"], {"independent", "attestation", "source_digest", "build_digest"})
    require(review["independent"] is True, "CODE_REVIEW_INDEPENDENCE")
    _digest(review["attestation"], "CODE_REVIEW")
    require(review["source_digest"] == producer["source_digest"] and review["build_digest"] == producer["build_digest"], "STALE_BUILD_QUALIFICATION")
    return {
        "status": "CODE_EVIDENCE_VERIFIED",
        "producer": producer["name"],
        "observed_orders": observed_orders,
        "posteriori_instance_bound_established": False,
        "producer_verifier_authority": False,
        "method_qualification": "NOT_ESTABLISHED",
    }


def _sampled_error(grid: Any, output: Any, mesh: str, budget: Budget) -> dict[str, Any]:
    grid = _fields(grid, {"mesh", "points", "values"})
    output = _fields(output, {"format", "mesh", "points", "values"})
    points, reference, observed = grid["points"], grid["values"], output["values"]
    require(output["format"] == SAMPLED_OUTPUT, "CODE_STUDY_SAMPLED_OUTPUT_FORMAT")
    require(grid["mesh"] == output["mesh"] == mesh and output["points"] == points,
            "CODE_STUDY_SAMPLE_SUPPORT")
    require(type(points) is list and type(reference) is list and type(observed) is list
            and 0 < len(points) == len(reference) == len(observed), "CODE_STUDY_SAMPLE_SUPPORT")
    error = Fraction(0)
    previous = None
    bits = budget.limits.input_integer_bits
    for point, exact, actual in zip(points, reference, observed, strict=True):
        budget.tick()
        coordinate = rational(point, bits)
        require(previous is None or previous < coordinate, "CODE_STUDY_SAMPLE_SUPPORT")
        previous = coordinate
        difference = budget.fraction(rational(actual, bits) - rational(exact, bits))
        error = max(error, abs(difference))
    return {"maximum_absolute_sample_error": format_q(error), "sample_count": len(points)}


def _named_values(expected, actual, code):
    require(type(expected) is dict and expected and type(actual) is dict and actual.keys() == expected.keys()
            and all(type(name) is str and 0 < len(name) <= 256 and name.strip() == name for name in expected), code)


def _case_error(kind, case, output, mesh, input_pin, unit, budget):
    case = _fields(case, {"mesh", "input_sha256", "expected"})
    output = _fields(output, {"format", "mesh", "input_sha256", "unit", "data"})
    require(output["format"] == RECOMPUTED_OUTPUT
            and case["mesh"] == output["mesh"] == mesh
            and case["input_sha256"] == output["input_sha256"] == input_pin and output["unit"] == unit,
            "CODE_STUDY_CASE_BINDING")
    expected, actual = case["expected"], output["data"]
    bits = budget.limits.input_integer_bits
    if kind in ("manufactured-or-exact-reference", "observed-order"):
        expected = _fields(expected, {"points", "values"})
        actual = _fields(actual, {"points", "values"})
        measured = _sampled_error({"mesh": mesh, **expected}, {"mesh": mesh, "format": SAMPLED_OUTPUT, **actual},
                                  mesh, budget)
        return measured["maximum_absolute_sample_error"], measured
    if kind == "conservation":
        expected = _fields(expected, {"coefficients", "target"})
        coefficients, terms = expected["coefficients"], _fields(actual, {"terms"})["terms"]
        _named_values(coefficients, terms, "CODE_STUDY_BALANCE_TERMS")
        total = Fraction(0)
        nonzero = False
        for name, value in coefficients.items():
            weight = rational(value, bits)
            nonzero = nonzero or bool(weight)
            contribution = budget.fraction(weight * rational(terms[name], bits))
            total = budget.fraction(total + contribution)
        require(nonzero, "CODE_STUDY_BALANCE_TERMS")
        target = rational(expected["target"], bits)
        residual = budget.fraction(total - target)
        return format_q(abs(residual)), {
            "invariant_value": format_q(total), "invariant_target": format_q(target),
            "signed_residual": format_q(residual), "term_count": len(terms),
        }
    expected = _fields(expected, {"values"})["values"]
    actual = _fields(actual, {"values"})["values"]
    _named_values(expected, actual, "CODE_STUDY_COMPARISON_COMPONENTS")
    differences = {
        name: budget.fraction(rational(actual[name], bits) - rational(value, bits))
        for name, value in expected.items()
    }
    maximum = max(map(abs, differences.values()))
    return format_q(maximum), {
        "maximum_absolute_component_error": format_q(maximum),
        "signed_component_errors": {name: format_q(value) for name, value in differences.items()},
    }


def _optional_module_reviews(dependencies, original, limits: Limits) -> list[dict[str, Any]]:
    """Bind the declared reviews to their scope and read the original audit."""
    from .geolean_handoff_common import named_axiom_audits

    proof_roles = ("import_inventory_sha256", "axiom_log_sha256", "formal_request_sha256", "formal_intake_sha256")
    reviewed = []
    for dependency in dependencies:
        module, source = dependency["module"], dependency["source_digest"]
        if dependency["status"] == "omitted":
            reviewed.append({"module": module, "status": "OMITTED"})
            continue
        axiom = _fields(decode(original(dependency["axiom_review"]), limits), {
            "format", "module", "source_digest", "declaration", "axioms", *proof_roles,
        })
        license_review = _fields(decode(original(dependency["license_review"]), limits), {
            "format", "module", "source_digest", "spdx", "notice_sha256",
        })
        require(axiom["format"] == DEPENDENCY_AXIOM_REVIEW and axiom["module"] == module
                and axiom["source_digest"] == source, "DEPENDENCY_AXIOM_SCOPE", module)
        require(license_review["format"] == DEPENDENCY_LICENSE_REVIEW and license_review["module"] == module
                and license_review["source_digest"] == source, "DEPENDENCY_LICENSE_SCOPE", module)
        declaration, spdx = axiom["declaration"], license_review["spdx"]
        require(type(declaration) is str and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*", declaration),
                "DEPENDENCY_AXIOM_SCOPE", module)
        require(type(spdx) is str and spdx and spdx.strip() == spdx, "DEPENDENCY_LICENSE_SCOPE", module)
        originals = [source, dependency["axiom_review"], dependency["license_review"],
                     *(axiom[role] for role in proof_roles), license_review["notice_sha256"]]
        require(len({_digest(pin, "DEPENDENCY_REVIEW_ORIGINAL") for pin in originals}) == len(originals),
                "DEPENDENCY_REVIEW_ALIAS", module)
        for pin in originals:
            original(pin)
        audits = named_axiom_audits(
            axiom["axiom_log_sha256"], {module: {"printed": True, "passed": True, "axioms": axiom["axioms"]}},
            {module: {"declaration": declaration}}, original, prefix="DEPENDENCY_REVIEW",
        )
        reviewed.append({
            "module": module, "status": "REVIEW_ORIGINALS_BOUND", "source_digest": source,
            "axiom_review_sha256": dependency["axiom_review"], "axiom_audit": audits[module],
            **{role: axiom[role] for role in proof_roles},
            "license_review_sha256": dependency["license_review"],
            "spdx": spdx, "license_notice_sha256": license_review["notice_sha256"],
        })
    return reviewed


def evaluate_code_qualification_source(raw: bytes, *, adopted_digest: str, attachments: Mapping[str, bytes],
                                       verify_dependency_reviews: bool = False,
                                       blocked_originals: frozenset[str] = frozenset(),
                                       limits: Limits | None = None) -> dict[str, Any]:
    """Bind a selected study and recompute the errors of its retained cases when requested."""
    limits = limits or Limits()
    require(type(raw) is bytes and isinstance(attachments, Mapping), "CODE_STUDY_SOURCE_INPUT")
    require(type(verify_dependency_reviews) is bool, "DEPENDENCY_REVIEW_MODE")
    require(raw_digest(raw) == adopted_digest, "CODE_STUDY_SELECTION_PIN")
    selection = _fields(decode(raw, limits), {"format", "qualification_sha256", "scope_sha256", "model_sha256"})
    require(selection["format"] in (SOURCE_SELECTION, SAMPLED_SELECTION, RECOMPUTED_SELECTION),
            "CODE_STUDY_SELECTION_FORMAT")
    sampled = selection["format"] == SAMPLED_SELECTION
    recomputed = selection["format"] == RECOMPUTED_SELECTION
    budget = Budget(limits) if sampled or recomputed else None
    remaining = limits.bytes - len(raw)
    originals: dict[str, bytes] = {}

    def original(pin, max_bytes=limits.bytes):
        nonlocal remaining
        _digest(pin, "CODE_STUDY_ORIGINAL_DIGEST")
        require(pin not in blocked_originals, "CODE_STUDY_ORIGINAL_RESTRICTED", pin)
        if pin not in originals:
            blob = attachments.get(pin)
            require(type(blob) is bytes and len(blob) > 0, "CODE_STUDY_ORIGINAL_MISSING", pin)
            remaining -= len(blob)
            require(remaining >= 0, "BYTE_LIMIT")
            require(raw_digest(blob) == pin, "CODE_STUDY_ORIGINAL_PIN", pin)
            originals[pin] = blob
        require(len(originals[pin]) <= max_bytes, "BYTE_LIMIT")
        return originals[pin]

    model_pin, scope_pin = selection["model_sha256"], selection["scope_sha256"]
    original(model_pin)
    scope = _fields(decode(original(scope_pin), limits), {"format", "model_sha256", "admissible_paths", "limitations"})
    require(scope["format"] == SOURCE_SCOPE and scope["model_sha256"] == model_pin, "CODE_STUDY_MODEL_SCOPE")
    for key in ("admissible_paths", "limitations"):
        roster = scope[key]
        require(type(roster) is list and roster and all(
            type(item) is str and bool(item) and item.strip() == item for item in roster
        ) and len(set(roster)) == len(roster), "CODE_STUDY_SCOPE_ROSTER", key)
    paths = set(scope["admissible_paths"])

    qualification = decode(original(selection["qualification_sha256"]), limits)
    basic = evaluate_code_qualification(qualification)
    for producer in qualification["implementations"]:
        for role in ("source_digest", "build_digest"):
            original(producer[role])
    original(qualification["review"]["attestation"])
    dependencies = qualification["dependencies"]
    dependency_evidence = {}
    if verify_dependency_reviews:
        dependency_evidence["optional_module_reviews"] = _optional_module_reviews(dependencies, original, limits)
    else:
        for dependency in dependencies:
            if dependency["status"] == "reviewed":
                for role in ("source_digest", "axiom_review", "license_review"):
                    original(dependency[role])

    studied = []
    for study in qualification["studies"]:
        kind = study["kind"]
        reference_pin = study["analytical_reference"]
        reference = _fields(decode(original(reference_pin), limits),
                            {"format", "model_sha256", "kind", "artifact_sha256"})
        require(reference["format"] == SOURCE_REFERENCE and reference["model_sha256"] == model_pin
                and reference["kind"] == kind, "CODE_STUDY_REFERENCE_SCOPE")
        reference_bytes = original(reference["artifact_sha256"])
        sampled_reference = None
        if sampled:
            require(kind in ("manufactured-or-exact-reference", "observed-order"),
                    "CODE_STUDY_SAMPLED_KIND")
            sampled_reference = _fields(decode(reference_bytes, limits), {"format", "method_path", "grids"})
            require(sampled_reference["format"] == SAMPLED_REFERENCE, "CODE_STUDY_SAMPLED_REFERENCE_FORMAT")
            grids = sampled_reference["grids"]
            require(type(grids) is list and len(grids) == len(study["runs"])
                    and len({run["mesh"] for run in study["runs"]}) == len(grids), "CODE_STUDY_REFERENCE_GRIDS")
        if recomputed:
            cases_reference = _fields(decode(reference_bytes, limits), {
                "format", "method_path", "unit", "reference_source_sha256", "cases",
            })
            cases, unit = cases_reference["cases"], cases_reference["unit"]
            reference_source = cases_reference["reference_source_sha256"]
            original(reference_source)
            require(cases_reference["format"] == RECOMPUTED_REFERENCE and type(cases) is list
                    and len(cases) == len(study["runs"]) and type(unit) is str and 0 < len(unit) <= 128
                    and unit.isprintable() and unit.strip() == unit, "CODE_STUDY_REFERENCE_CASES")
            require(reference_source not in {qualification["producer"]["source_digest"],
                                             qualification["producer"]["build_digest"]},
                    "CODE_STUDY_REFERENCE_SOURCE")
        rows = []
        for index, run in enumerate(study["runs"]):
            pin = run["record_digest"]
            record_fields = {
                "format", "source_digest", "build_digest", "scope_sha256", "reference_sha256",
                "method_path", "mesh", "error", "status", "output_sha256",
            }
            if recomputed:
                record_fields.add("input_sha256")
            record = _fields(decode(original(pin), limits), record_fields)
            require(record["format"] == (RECOMPUTED_RUN if recomputed else SOURCE_RUN) and record["status"] == "COMPLETED"
                    and record["scope_sha256"] == scope_pin and record["reference_sha256"] == reference_pin,
                    "CODE_STUDY_RUN_SCOPE")
            require(all(record[field] == run[field] for field in ("source_digest", "build_digest", "mesh", "error")),
                    "CODE_STUDY_RUN_BINDING")
            path = record["method_path"]
            require(type(path) is str and path in paths, "CODE_STUDY_METHOD_PATH")
            output_bytes = original(record["output_sha256"])
            row = {"run_sha256": pin, "path": path, "output_sha256": record["output_sha256"]}
            if recomputed:
                input_pin = record["input_sha256"]
                original(input_pin)
                require(path == cases_reference["method_path"], "CODE_STUDY_CASE_METHOD_PATH")
                error, measured = _case_error(kind, cases[index], decode(output_bytes, limits),
                                              run["mesh"], input_pin, unit, budget)
                require(error == run["error"], "CODE_STUDY_CASE_ERROR")
                row.update(input_sha256=input_pin, unit=unit, recomputed_absolute_error=error, **measured)
            elif sampled_reference is not None:
                require(path == sampled_reference["method_path"], "CODE_STUDY_SAMPLED_METHOD_PATH")
                measured = _sampled_error(grids[index], decode(output_bytes, limits), run["mesh"], budget)
                require(measured["maximum_absolute_sample_error"] == run["error"], "CODE_STUDY_SAMPLE_ERROR")
                row.update(measured)
            rows.append(row)
        study_result = {"kind": kind, "reference_sha256": reference_pin, "runs": rows}
        if recomputed:
            study_result["reference_source_sha256"] = cases_reference["reference_source_sha256"]
        studied.append(study_result)
    return {
        **basic, "format": RECOMPUTED_RESULT if recomputed else SAMPLED_RESULT if sampled else SOURCE_RESULT,
        "status": "CODE_EVIDENCE_ERRORS_RECOMPUTED" if sampled or recomputed else "CODE_EVIDENCE_BYTES_BOUND",
        "selection_sha256": adopted_digest, "qualification_sha256": selection["qualification_sha256"],
        "model_sha256": model_pin, "scope_sha256": scope_pin, "limitations": scope["limitations"],
        "studies": studied, "originals": {pin: len(blob) for pin, blob in sorted(originals.items())},
        "execution_reproduced": False, "source_to_binary_correspondence_established": False,
        "independent_review_authenticated": False, **dependency_evidence,
    }


def evaluate_producer_run(
    value: Any, registry: UnifiedAdmissionRegistry, binding: str,
    trust: TrustSnapshot, *, expected_model: str, expected_law: str,
    now: int, max_age: int,
) -> dict[str, Any]:
    """Bind an actual producer output to an active signed admission pair.

    Governed manifests also check the witness shape through the owned codec.
    Mathematical meaning and numerical or physical validity are separate checks.
    """
    admission = UnifiedAdmissionRegistry.require_active(
        registry, binding, trust, now=now, max_age=max_age,
    )
    return _evaluate_admitted_producer_run(value, admission, expected_model, expected_law)


def _evaluate_admitted_producer_run(
    value: Any, admission: EffectiveAdmission, expected_model: str, expected_law: str,
) -> dict[str, Any]:
    fields = {
        "format", "record_digest", "binding", "method", "profile", "theorem",
        "producer", "source", "build", "witness_schema", "model", "law",
        "execution_complete", "outcome", "witness",
    }
    require(type(value) is dict and set(value) == fields, "PRODUCER_RUN_FIELDS")
    record = dict(value)
    require(record["format"] == "scicert-producer-run/0.1", "PRODUCER_RUN_FORMAT")
    record_digest = record.pop("record_digest")
    original = canonical(record)
    require(record_digest == raw_digest(original), "PRODUCER_RUN_IDENTITY")
    value = decode(original)
    profile = admission.profile
    manifest = profile.manifest
    require(value["binding"] == admission.binding.identity and
            value["method"] == admission.method.identity and
            value["profile"] == profile.identity and
            value["theorem"] == admission.binding.declaration["theorem"] and
            value["producer"] == manifest["producer"] and
            value["source"] == manifest["source"] and
            value["build"] == manifest["build"] and
            value["witness_schema"] == manifest["witness_schema"],
            "PRODUCER_RUN_ADMISSION_MISMATCH")
    _digest(expected_model, "PRODUCER_RUN_MODEL")
    _digest(expected_law, "PRODUCER_RUN_LAW")
    require(value["model"] == expected_model, "PRODUCER_RUN_MODEL")
    require(value["law"] == expected_law, "PRODUCER_RUN_LAW")
    require(value["execution_complete"] is True and value["outcome"] == "COMPLETED",
            "PRODUCER_RUN_INCOMPLETE")
    witness = value["witness"]
    require(type(witness) is dict and set(witness) == {"schema", "payload"} and
            witness["schema"] == manifest["witness_schema"] and
            type(witness["payload"]) is dict,
            "PRODUCER_RUN_WITNESS")
    codec_evidence = {}
    if profile.witness_schema_raw is not None:
        validate_witness_payload(
            profile.witness_schema_raw, witness["payload"], max_bytes=manifest["limits"]["max_bytes"],
        )
        codec_evidence = {"witness_codec": manifest["witness_codec"], "witness_structure_verified": True}
    return {
        "status": "PRODUCER_RUN_BINDING_VERIFIED",
        **codec_evidence,
        "record_digest": record_digest,
        "binding": admission.binding.identity,
        "method": admission.method.identity,
        "profile": profile.identity,
        "model": expected_model,
        "law": expected_law,
        "witness_digest": raw_digest(canonical(witness)),
        "scope": "producer-output-witness-contract-only",
        "witness_semantics_verified": False,
        "code_verification_established": False,
        "solution_error_bound_established": False,
        "physical_validation_established": False,
        "method_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
    }


def evaluate_producer_replacement(
    runs: tuple[dict[str, Any], dict[str, Any]] | list[dict[str, Any]],
    registry: UnifiedAdmissionRegistry, bindings: tuple[str, str] | list[str],
    trust: TrustSnapshot, *, expected_model: str, expected_law: str,
    now: int, max_age: int,
) -> dict[str, Any]:
    """Compare two host-selected current admissions and their retained run records."""
    require(type(runs) in (tuple, list) and len(runs) == 2, "PRODUCER_REPLACEMENT_RUNS")
    require(type(bindings) in (tuple, list) and len(bindings) == 2, "PRODUCER_REPLACEMENT_BINDINGS")
    first_binding, second_binding = (_digest(pin, "PRODUCER_REPLACEMENT_BINDINGS") for pin in bindings)
    require(first_binding != second_binding, "PRODUCER_REPLACEMENT_BINDINGS")
    admissions = []
    rebinding = None
    for pin in (first_binding, second_binding):
        try:
            admissions.append(UnifiedAdmissionRegistry.require_active(registry, pin, trust, now=now, max_age=max_age))
        except VerificationError as error:
            if error.code != "TRUST_SNAPSHOT_REBINDING":
                raise
            # A withdrawal changes the snapshot for both producers. Check the
            # other admission for the actual restriction before reporting rebinding.
            rebinding = error
    if rebinding is not None:
        raise rebinding
    first, second = admissions
    left, right = first.profile.manifest, second.profile.manifest
    require(first.method.identity == second.method.identity and left["theorem"] == right["theorem"],
            "PRODUCER_REPLACEMENT_METHOD")
    require(left["source"] != right["source"] and left["build"] != right["build"],
            "PRODUCER_INDEPENDENCE")
    require(
        first.profile.witness_schema_raw is not None
        and first.profile.witness_schema_raw == second.profile.witness_schema_raw
        and left["witness_schema"] == right["witness_schema"]
        and left.get("witness_codec") == right.get("witness_codec"),
        "PRODUCER_REPLACEMENT_WITNESS_CONTRACT",
    )
    receipts = []
    for run, admission in zip(runs, (first, second), strict=True):
        manifest = admission.profile.manifest
        receipt = _evaluate_admitted_producer_run(run, admission, expected_model, expected_law)
        receipts.append({
            **receipt, "producer": manifest["producer"],
            "source": manifest["source"], "build": manifest["build"],
        })
    return {
        "format": "scicert-producer-replacement-result/1",
        "status": "PRODUCER_WITNESS_CONTRACT_MATCHED",
        "trust_snapshot": first.lifecycle["trust_snapshot"],
        "method": first.method.identity,
        "theorem": left["theorem"]["artifact"],
        "method_scope": first.binding.declaration["scope"],
        "model": expected_model,
        "law": expected_law,
        "witness_schema": left["witness_schema"],
        "witness_codec": left["witness_codec"],
        "runs": receipts,
        "shared_witness_contract": True,
        "implementation_independence_established": False,
        "producer_verifier_authority": False,
        "qualification_status": "NOT_QUALIFIED",
    }
