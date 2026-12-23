"""Signed, source-bound, finite-case producer/reference comparisons.

A host-selected reviewer commits the requested observable, units, test
points, tolerance, supplier identities and ancestry. The two suppliers
separately sign their own case materials. Replay and local numeric agreement
do not establish independence outside the disclosed ancestry.
"""
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..language.v1.compiler import replay_source
from ..numerics.rational import format_q, rational
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import verify_attestation
from .observations import verify_real_observation

FORMAT = "scicert-producer-conformance/0.1"
CHECKPOINT_FORMAT = "scicert-checkpoint-producer-conformance/1"
CHECKPOINT_PILOT_FORMAT = "scicert-checkpoint-producer-conformance/2"
CHECKPOINT_MANIFEST = "scicert-checkpoint-producer-ancestry/1"
AXES = ("code", "mesh", "solver", "simulator", "assumptions", "calibration", "dataset", "source_family")
_MAX_BYTES = 8_000_000
_MAX_CASES = 64


def _fields(value, fields, code):
    require(type(value) is dict and set(value) == set(fields), code)
    return value


def _digest(value):
    require(type(value) is str and re.fullmatch(r"sha256:[a-f0-9]{64}", value),
            "CONFORMANCE_IDENTITY")
    return value


def _material(identity, attachments, trust):
    identity = _digest(identity)
    raw = attachments.get(identity)
    require(type(raw) is bytes and raw_digest(raw) == identity, "CONFORMANCE_MATERIAL_BINDING")
    require(identity not in trust.withdrawn | trust.advisories, "WITHDRAWN_CONFORMANCE_MATERIAL")
    return raw


def _sign(role, subject, issuer, attestations, attachments, trust, now, max_age):
    require(type(issuer) is str and issuer in trust.issuers, "CONFORMANCE_SUPPLIER")
    attestation = attestations[role]
    purpose = "review" if role == "criteria" else "origin"
    body = verify_attestation(attestation, attachments, trust.issuers, subject=subject,
                              purpose=purpose, evaluation_time=now, max_age=max_age,
                              withdrawn=trust.withdrawn | trust.advisories)
    require(attestation["signer_id"] == issuer and
            body == {"format": "scicert-producer-conformance-attestation/0.1", "role": role, "subject": subject},
            "CONFORMANCE_ATTESTATION")
    return trust.issuers[issuer]["public_key"]


def _ancestry(value, attachments, trust):
    _fields(value, AXES, "CONFORMANCE_ANCESTRY_FIELDS")
    ancestry = {}
    for key, entries in value.items():
        if entries is None:
            ancestry[key] = None
            continue
        require(type(entries) is list and len(entries) <= 128, "CONFORMANCE_ANCESTRY")
        for item in entries:
            _material(item, attachments, trust)
        require(entries == sorted(set(entries)), "CONFORMANCE_ANCESTRY")
        ancestry[key] = set(entries)
    provenance = ancestry["source_family"]
    require(provenance is None or bool(provenance), "CONFORMANCE_SOURCE_FAMILY_REQUIRED")
    return ancestry


def _add(ancestry, axis, identities):
    # Additional computed identities cannot turn an unknown inventory into a complete inventory.
    if ancestry[axis] is not None:
        ancestry[axis].update(identities)


def _code(row, attachments, trust):
    _fields(row, ("id", "source", "output", "conditions", "binding"), "CONFORMANCE_CODE_CASE")
    source = _material(row["source"], attachments, trust)
    output = _material(row["output"], attachments, trust)
    conditions = decode(_material(row["conditions"], attachments, trust))
    try:
        run = replay_source(source, output)
    except LanguageError as error:
        raise VerificationError("CONFORMANCE_PRODUCER_REPLAY", error.code) from error
    require(run["outcome"] == "SUCCESS" and run["binding"] == row["binding"] and
            run["inputs"] == conditions, "CONFORMANCE_PRODUCER_CORRESPONDENCE")
    value = run["value"]
    require(type(value) is dict and value.get("kind") in ("number", "quantity"), "CONFORMANCE_SCALAR")
    return rational(value["value"]), value.get("dimension", [0] * 7)


def _request_identity(request, attachments, attestations, trust, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    require(type(request) is bytes and type(attachments) is dict and len(attachments) <= 1024 and
            all(type(raw) is bytes for raw in attachments.values()) and
            sum(map(len, attachments.values())) + len(request) <= _MAX_BYTES, "CONFORMANCE_INPUT_LIMIT")
    _fields(attestations, ("criteria", "candidate", "reference"), "CONFORMANCE_SIGNATURES")
    return raw_digest(request)


def _disclose_ancestry(roots, keys):
    reasons = ["SHARED_SUPPLIER_KEY"] if keys["candidate"] == keys["reference"] else []
    shared = {}
    for axis in AXES:
        candidate, reference = roots["candidate"][axis], roots["reference"][axis]
        if candidate is None or reference is None:
            shared[axis] = None
            reasons.append("UNKNOWN_" + axis.upper())
        else:
            shared[axis] = sorted(candidate & reference)
            if shared[axis]:
                reasons.append("SHARED_" + axis.upper())
    # Compare across categories as well as within each category.
    all_roots = {role: set().union(*(pins for pins in inventory.values() if pins is not None))
                 for role, inventory in roots.items()}
    overlap = sorted(all_roots["candidate"] & all_roots["reference"])
    if overlap and not any(pins for pins in shared.values()):
        reasons.append("SHARED_CROSS_CATEGORY_ANCESTRY")
    return {
        "independence_blockers": reasons, "shared_by_category": shared, "shared_roots": overlap,
        "source_ancestry": {
            role: {axis: sorted(pins) if pins is not None else None for axis, pins in inventory.items()}
            for role, inventory in roots.items()
        },
        "suppliers_disclose_complete_disjoint_ancestry": not overlap and all(pins is not None for pins in shared.values()),
    }, all_roots["candidate"] | all_roots["reference"]


def _dependencies(used, attestations, trust):
    for attestation in attestations.values():
        used.update((attestation["signer_id"], attestation["signature"]["sha256"],
                     attestation["payload"]["sha256"], raw_digest(canonical(attestation))))
    require(used.isdisjoint(trust.withdrawn | trust.advisories), "WITHDRAWN_CONFORMANCE_MATERIAL")
    return sorted(used)


def assess(request, *, attachments, attestations, reviewer, trust, now, max_age):
    """Assess supplied scalar code or held-out observations under independently signed criteria."""
    request_id = _request_identity(request, attachments, attestations, trust, now, max_age)
    reviewer_key = _sign("criteria", request_id, reviewer, attestations, attachments, trust, now, max_age)
    criteria = _fields(decode(request), ("format", "observable", "unit", "max_abs_error", "cases", "candidate",
                                         "reference", "candidate_supplier", "reference_supplier", "reference_kind"),
                       "CONFORMANCE_CRITERIA")
    require(criteria["format"] == FORMAT and type(criteria["observable"]) is str and criteria["observable"],
            "CONFORMANCE_CRITERIA")
    unit = criteria["unit"]
    require(type(unit) is list and len(unit) == 7 and all(type(e) is int for e in unit), "CONFORMANCE_UNIT")
    threshold = rational(criteria["max_abs_error"])
    require(threshold >= 0, "CONFORMANCE_THRESHOLD")
    kind = criteria["reference_kind"]
    require(kind in ("independent-code", "measured-observation", "synthetic"), "CONFORMANCE_REFERENCE_KIND")
    cases = criteria["cases"]
    require(type(cases) is list and 0 < len(cases) <= _MAX_CASES, "CONFORMANCE_CASES")
    for case in cases:
        _fields(case, ("id", "conditions", "candidate_binding", "reference_binding"), "CONFORMANCE_CASES")
        require(type(case["id"]) is str and bool(case["id"]), "CONFORMANCE_CASE_ID")
        _material(case["conditions"], attachments, trust)
        require(type(case["candidate_binding"]) is str and
                (type(case["reference_binding"]) is str if kind != "measured-observation"
                 else case["reference_binding"] is None), "CONFORMANCE_BINDING")
    ids = [case["id"] for case in cases]
    require(len(ids) == len(set(ids)), "CONFORMANCE_CASE_ID")
    rosters, roots, keys = {}, {}, {}
    for role, expected in (("candidate", "executable"), ("reference", kind)):
        material = _material(criteria[role], attachments, trust)
        keys[role] = _sign(role, criteria[role], criteria[role + "_supplier"], attestations,
                           attachments, trust, now, max_age)
        manifest = _fields(decode(material), ("format", "kind", "observable", "unit", "cases", "ancestry"),
                           "CONFORMANCE_MANIFEST")
        require(type(manifest["unit"]) is list and all(type(e) is int for e in manifest["unit"]),
                "CONFORMANCE_UNIT")
        require(manifest["format"] == "scicert-supplied-producer-evidence/0.1" and
                manifest["kind"] == expected and manifest["observable"] == criteria["observable"] and
                manifest["unit"] == unit, "CONFORMANCE_MANIFEST_BINDING")
        rows = manifest["cases"]
        require(type(rows) is list and [row.get("id") if type(row) is dict else None for row in rows] == ids,
                "CONFORMANCE_CASE_BINDING")
        rosters[role], roots[role] = rows, _ancestry(manifest["ancestry"], attachments, trust)
    require(reviewer_key not in keys.values(), "CONFORMANCE_CRITERIA_INDEPENDENCE")
    metrics, measurement_cells = [], set()
    used_materials = {request_id, criteria["candidate"], criteria["reference"]}
    for case, candidate, reference in zip(cases, rosters["candidate"], rosters["reference"]):
        require(candidate.get("conditions") == case["conditions"] and
                candidate.get("binding") == case["candidate_binding"], "CONFORMANCE_REQUESTED_CASE")
        estimate, candidate_unit = _code(candidate, attachments, trust)
        used_materials.update((candidate["source"], candidate["output"], case["conditions"]))
        case_evidence = {"conditions": case["conditions"], "candidate_source": candidate["source"],
                         "candidate_output": candidate["output"]}
        require(candidate_unit == unit, "CONFORMANCE_UNIT")
        _add(roots["candidate"], "code", {candidate["source"]})
        if kind == "measured-observation":
            _fields(reference, ("id", "conditions", "observation"), "CONFORMANCE_MEASUREMENT_CASE")
            require(reference["conditions"] == case["conditions"], "CONFORMANCE_REQUESTED_CASE")
            observed = decode(_material(reference["observation"], attachments, trust))
            require(type(observed) is dict and observed.get("format") in
                    ("scicert-real-observation/0.1", "scicert-public-observation/0.1"),
                    "CONFORMANCE_MEASUREMENT_PROFILE")
            result = verify_real_observation(observed, attachments=attachments)
            require(result["partition"] in ("validation", "replication") and result["id"] == case["id"]
                    and result["unit"] == unit and rational(result["model_output"]) == estimate,
                    "CONFORMANCE_MEASUREMENT_BINDING")
            cell = (result["source_digest"], result["source_locator"]["row_key_column"],
                    result["source_row_key"], result["source_locator"]["column"])
            require(cell not in measurement_cells, "CONFORMANCE_REUSED_MEASUREMENT_CELL")
            measurement_cells.add(cell)
            if result["calibration_source_digest"] == result["source_digest"]:
                require(result["calibration_row_key_column"] == result["source_locator"]["row_key_column"]
                        and result["source_row_key"] not in result["calibration_row_keys"],
                        "CONFORMANCE_CALIBRATION_LEAKAGE")
            dataset = {result["source_digest"]}
            calibration = {result["calibration_digest"]}
            if result["calibration_source_digest"]:
                calibration.add(result["calibration_source_digest"])
            used_materials.update(dataset | calibration | {reference["observation"], result["operator_digest"]})
            case_evidence.update(observation=reference["observation"], measurement_source=result["source_digest"],
                                 operator=result["operator_digest"], calibration=result["calibration_digest"],
                                 calibration_source=result["calibration_source_digest"],
                                 row=result["source_locator"], model_output=result["model_output"],
                                 measurement_uncertainty=result["measurement_uncertainty"],
                                 structural_discrepancy=result["structural_discrepancy"])
            for material in dataset | calibration | {result["operator_digest"]}:
                _material(material, attachments, trust)
            _add(roots["reference"], "dataset", dataset)
            _add(roots["reference"], "calibration", calibration)
            _add(roots["reference"], "code", {result["operator_digest"]})
            estimate = rational(result["predicted_value"])
            truth = rational(result["observed_value"])
        else:
            require(reference.get("conditions") == case["conditions"] and
                    reference.get("binding") == case["reference_binding"], "CONFORMANCE_REQUESTED_CASE")
            truth, ref_unit = _code(reference, attachments, trust)
            used_materials.update((reference["source"], reference["output"]))
            case_evidence.update(reference_source=reference["source"], reference_output=reference["output"])
            require(ref_unit == unit, "CONFORMANCE_UNIT")
            _add(roots["reference"], "code", {reference["source"]})
        error = estimate - truth
        metrics.append({"case": case["id"], "candidate": format_q(estimate), "reference": format_q(truth),
                        "signed_error": format_q(error), "absolute_error": format_q(abs(error)),
                        "evidence": case_evidence})
    disclosure, ancestry_pins = _disclose_ancestry(roots, keys)
    reasons = disclosure["independence_blockers"]
    if kind == "synthetic":
        reasons.append("SYNTHETIC_REFERENCE")
    dependencies = _dependencies(used_materials | ancestry_pins, attestations, trust)
    maximum = max(rational(row["absolute_error"]) for row in metrics)
    supported = maximum <= threshold and not reasons
    return {"format": "scicert-producer-conformance-result/0.1", "request": request_id,
            "candidate_manifest": criteria["candidate"], "reference_manifest": criteria["reference"],
            "authority_dependencies": dependencies, "reviewer": reviewer,
            "candidate_supplier": criteria["candidate_supplier"], "reference_supplier": criteria["reference_supplier"],
            "reference_kind": kind, "observable": criteria["observable"], "unit": unit, "cases": metrics,
            "max_abs_error": format_q(maximum), "tolerance": format_q(threshold),
            "status": "DISAGREES" if maximum > threshold else "ABSTAIN" if reasons else "AGREES",
            **disclosure,
            "shared_execution_runtime": "scicert-language-v1" if kind != "measured-observation" else None,
            "measured_agreement_on_requested_cases": supported and kind == "measured-observation",
            "physical_independence_proved": False, "uncertainty_coverage_established": False,
            "scientific_transfer_established": False, "production_qualified": False}


def assess_checkpoint(request, *, scope, governing, assessment, trainer_key, attachments, attestations, reviewer,
                      trust, now, max_age, pilot_execution=None):
    """Authenticate ancestry for a host-recomputed protected checkpoint comparison."""
    identity = _request_identity(request, attachments, attestations, trust, now, max_age)
    scope_body = {"format": CHECKPOINT_FORMAT, "scope": scope}
    if pilot_execution is not None:
        scope_body = {"format": CHECKPOINT_PILOT_FORMAT, "scope": scope, "pilot_execution": pilot_execution}
    criteria = _fields(decode(request), (*scope_body, "candidate", "reference",
                                         "candidate_supplier", "reference_supplier"), "CONFORMANCE_CRITERIA")
    require(all(criteria[role] == value for role, value in scope_body.items()), "CONFORMANCE_CHECKPOINT_SCOPE")
    scope_id = raw_digest(canonical(scope_body))
    reviewer_key = _sign("criteria", identity, reviewer, attestations, attachments, trust, now, max_age)
    roots, keys = {}, {}
    for role in ("candidate", "reference"):
        pin = criteria[role]
        manifest = _fields(decode(_material(pin, attachments, trust)), ("format", "scope_sha256", "role", "ancestry"),
                           "CONFORMANCE_MANIFEST")
        require((manifest["format"], manifest["scope_sha256"], manifest["role"]) ==
                (CHECKPOINT_MANIFEST, scope_id, role), "CONFORMANCE_MANIFEST_BINDING")
        keys[role] = _sign(role, pin, criteria[role + "_supplier"], attestations, attachments, trust, now, max_age)
        roots[role] = _ancestry(manifest["ancestry"], attachments, trust)
    require(keys["candidate"] == trainer_key and reviewer_key not in keys.values(),
            "CONFORMANCE_CHECKPOINT_AUTHORITY")
    accuracy = assessment["owner_absolute_accuracy"]
    comparison = assessment["promotion_scores"].get("observed_comparison", {})
    require(comparison.get("checkpoint_inference_independently_executed") is True and
            comparison["target"] == accuracy.get("target") == governing["target"] and
            accuracy.get("criteria_digest") == governing["criteria_digest"] and
            type(accuracy["candidate_meets_threshold"]) is bool, "CONFORMANCE_CHECKPOINT_EVALUATION")
    roster = {row["case_id"]: row for row in governing["promotion_roster"]}
    cases = comparison["cases"]
    require(cases and len(cases) == len(roster) and {row["case"] for row in cases} == roster.keys() and
            all(row["observation"] == roster[row["case"]]["source"] for row in cases),
            "CONFORMANCE_CHECKPOINT_CASES")
    calibration = comparison.get("calibrated_comparison", {}).get("corrections", {})
    standards = {group[role] for group in calibration.values() for role in ("readings", "references")}
    measurements = {row["observation"] for row in cases}
    families = {row["family"] for row in roster.values()}
    predictions = {row["candidate_prediction"] for row in cases}
    predictors = {row["predictor_source"] for row in cases}
    _add(roots["candidate"], "dataset", predictors)
    _add(roots["reference"], "dataset", measurements)
    _add(roots["reference"], "source_family", families)
    _add(roots["reference"], "calibration", standards)
    disclosure, ancestry_pins = _disclose_ancestry(roots, keys)
    used = ({identity, scope_id, criteria["candidate"], criteria["reference"], governing["criteria_digest"],
             governing["producer_conformance_scope"]["observation_model_sha256"], *scope.values()}
            | measurements | families | standards | predictions | predictors | ancestry_pins)
    if pilot_execution is not None:
        used.update(pilot_execution[role] for role in ("selection_sha256", "target_sha256"))
        used.update(pilot_execution["candidate"].values())
    dependencies = _dependencies(used, attestations, trust)
    met = accuracy["candidate_meets_threshold"]
    reasons = disclosure["independence_blockers"]
    return {
        "format": ("scicert-checkpoint-producer-conformance-result/1" if pilot_execution is None
                   else "scicert-checkpoint-producer-conformance-result/2"),
        "request": identity, "scope": scope, "reference_kind": "measured-observation", "reviewer": reviewer,
        "candidate_manifest": criteria["candidate"], "reference_manifest": criteria["reference"],
        "candidate_supplier": criteria["candidate_supplier"], "reference_supplier": criteria["reference_supplier"],
        "observable": governing["producer_conformance_scope"]["observable"], "unit": governing["criteria"]["unit"],
        "cases": cases, "replayed_accuracy": accuracy, "authority_dependencies": dependencies,
        "estimated_from_original_checkpoint": True,
        "status": "DISAGREES" if not met else "ABSTAIN" if reasons else "AGREES",
        **disclosure,
        "measured_agreement_on_requested_cases": met and not reasons,
        "physical_independence_proved": False, "scientific_transfer_established": False,
        "production_qualified": False,
    }
