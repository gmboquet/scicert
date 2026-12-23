"""Re-evaluate an imported training row against independently supplied originals.

The adapters admit model-conditional tasks, kernel-checked scalar programs
and reported observations replayed from publisher-signed originals. The resolver
is installed by the consumer and obtains its current authority and observations
outside the producer's batch. These local receipts are reproducible evidence
under that trust boundary. They grant neither model updates nor credit.
"""
from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace
from threading import Lock
from weakref import WeakKeyDictionary

from scicert import _INITIAL_SCIENTIFIC_BUILD, api
from scicert.campaign.generation_manifest import FIT_PARTITIONS, verify_generation
from scicert.campaign.lineage import TrainingLineage
from .trust_snapshot import TrustSnapshot
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import build_identity
from scicert.core.store import StoredAttachments
from scicert.core.lean_bridge import LeanInstallation
from scicert.numerics.rational import interval, rational
from .training import EXPORT_FORMAT
from .training_import import export_training_record, validate_training_record
from . import native_scalar_training as scalar
from . import observed_training as measured
from . import routed_interval_training as routed


FORMAT = "scicert-training-import-admission/1"
OBSERVATION_FORMAT = "scicert-training-observation/1"
PROFILE = "scientific-chain/v1"


@dataclass(frozen=True)
class AdmissionCustody:
    """Host-selected authenticated local exposure ledger and current trust inputs."""
    ledger: TrainingLineage
    trust: TrustSnapshot
    now: int
    max_age: int


@dataclass(frozen=True)
class AdmissionInputs:
    """Host-selected byte sources. Resolve again when the generation changes."""
    source: bytes
    request: bytes
    contract: bytes
    authority: bytes
    observation: bytes
    execution: bytes
    checker_build: str
    custody: AdmissionCustody | None = None
    generation_manifest: bytes | None = None
    native_backend: LeanInstallation | None = None
    measurement_origin: bytes | None = None
    numerical_review: routed.NumericalReviewOriginals | None = None
    acquisition_attachments: Mapping[str, bytes] | StoredAttachments | None = None


class VerifiedAdmission:
    """Opaque in-process capability. Only independently verified rows are registered."""
    __slots__ = ("__weakref__",)

    def __init__(self):
        raise TypeError("use TrainingAdmission.admit to verify a row")


_issued = WeakKeyDictionary()
_issued_lock = Lock()


def _seal(receipt):
    value = object.__new__(VerifiedAdmission)
    encoded = canonical(receipt)
    with _issued_lock:
        _issued[value] = encoded
    return value


def validated_admission(value, record_digest):
    require(type(value) is VerifiedAdmission, "TRAINING_ADMISSION_CAPABILITY")
    with _issued_lock:
        original = _issued.get(value)
    require(original is not None, "TRAINING_ADMISSION_CAPABILITY")
    receipt = decode(original)
    require(receipt["record_digest"] == record_digest, "TRAINING_ADMISSION_RECORD_BINDING")
    return receipt


def _hash(value):
    return raw_digest(canonical(value))


def _object(raw):
    result = decode(raw)
    require(type(result) is dict, "TRAINING_ADMISSION_OBJECT")
    return result


def _source_dependencies(document):
    """Original source bindings may occur inside nested observation or remap records."""
    if type(document) is dict:
        for item in document.values():
            yield from _source_dependencies(item)
    elif type(document) is list:
        for item in document:
            yield from _source_dependencies(item)
    elif type(document) is str and len(document) == 71 and document.startswith("sha256:"):
        yield document


def _checker(expected):
    require(expected == _INITIAL_SCIENTIFIC_BUILD == build_identity(), "TRAINING_ADMISSION_CHECKER")


def _fit_custody(exposure, inputs, authority, root):
    partition = exposure.get("partition")
    require(type(partition) is str and partition in FIT_PARTITIONS
            and not any(exposure.get(k) for k in
                        ("holdout", "holdout_id", "confirmation", "confirmation_eligible")),
            "TRAINING_ADMISSION_FIT_PARTITION_REQUIRED")
    scope = {"purpose": "training-fit", "partition": partition,
             "mode": "host-selected-fit-observation", "authenticated_training_exposure": False,
             "global_holdout_isolation_established": False}
    custody = inputs.custody
    if custody is None:
        return scope, {}
    require(type(custody) is AdmissionCustody and type(custody.ledger) is TrainingLineage
            and type(custody.trust) is TrustSnapshot, "TRAINING_ADMISSION_CUSTODY")
    current = TrainingLineage.eligibility(custody.ledger, exposure.get("exposure_id"),
                                           custody.trust, now=custody.now, max_age=custody.max_age)
    require(current.get("eligible") is True and current.get("training_fit_eligible") is True
            and not current.get("confirmation_eligible")
            and current.get("confirmation") is None and current.get("source") == root
            and current.get("generation") == authority["generation_id"],
            "TRAINING_ADMISSION_CUSTODY")
    authority_deps = current.get("authority_dependencies")
    require(type(authority_deps) is list and bool(authority_deps)
            and all(type(item) is str and item for item in authority_deps),
            "TRAINING_ADMISSION_CUSTODY_AUTHORITY")
    scope.update(mode="authenticated-local-training-exposure", authenticated_training_exposure=True)
    return scope, {"custody": _hash(current), "trust_snapshot": custody.trust.identity(),
                   "custody_source": current["source_closure"], "custody_authority": authority_deps}


def _reconstruct(record, inputs):
    _checker(inputs.checker_build)
    request, contract, authority, observation, execution = (
        _object(raw) for raw in (inputs.request, inputs.contract, inputs.authority,
                                 inputs.observation, inputs.execution)
    )
    require(set(observation) == {"format", "record_id", "proof_source_digest", "request_digest",
                                 "source", "target_id", "features", "value", "value_status",
                                 "exposure", "origin", "claim_scope"}
            and observation["format"] == OBSERVATION_FORMAT
            and observation["record_id"] == record["record_id"], "TRAINING_ADMISSION_OBSERVATION")
    proof_source_digest = raw_digest(inputs.source)
    profile = contract.get("required_profile")
    native = profile == scalar.PROFILE
    reported = profile == measured.PROFILE
    profiles = {PROFILE: ("host-python/exact-rational", "HOST_COMPOSITION_ONLY", "mathematical-task/v1"),
                scalar.PROFILE: (scalar.BACKEND, scalar.KERNEL_SCOPE, "mathematical-task/v1"),
                measured.PROFILE: (measured.BACKEND, measured.KERNEL_SCOPE, measured.CREDIT_SCOPE)}
    require(type(profile) is str and profile in profiles and profiles[profile] ==
            (contract.get("required_backend"), contract.get("required_kernel_scope"), contract.get("credit_scope")),
            "TRAINING_ADMISSION_PROFILE")
    require(profile == PROFILE or inputs.acquisition_attachments is None, "TRAINING_ADMISSION_UNEXPECTED_ACQUISITIONS")
    require(reported or inputs.measurement_origin is None, "TRAINING_ADMISSION_UNEXPECTED_ORIGIN")
    require(authority.get("current") is True, "TRAINING_ADMISSION_GENERATION_NOT_CURRENT")
    require(proof_source_digest == observation["proof_source_digest"] == contract.get("source_digest")
            and _hash(request) == observation["request_digest"] == contract.get("request_digest"),
            "TRAINING_ADMISSION_SOURCE_REQUEST")

    if native:
        require(inputs.custody is not None and type(inputs.generation_manifest) is bytes,
                "NATIVE_SCALAR_SIGNED_GENERATION_REQUIRED")
    if reported:
        require(type(inputs.custody) is AdmissionCustody and type(inputs.generation_manifest) is bytes,
                "TRAINING_ADMISSION_AUTHORITY_REQUIRED")

    custody_scope, custody_deps = _fit_custody(observation["exposure"], inputs, authority, proof_source_digest)
    if inputs.custody is not None and inputs.custody.ledger._evaluator_registry is not None:
        require(type(inputs.generation_manifest) is bytes, "GENERATION_EVALUATOR_ADMISSION_REQUIRED")
    lock = {"authenticated_reward_policy": False, "eligible_profiles": []}
    lock_dependencies = {}
    if inputs.generation_manifest is not None:
        require(type(inputs.generation_manifest) is bytes, "GENERATION_MANIFEST_FORMAT")
        if inputs.custody is not None:
            custody = inputs.custody
            lock = verify_generation(inputs.generation_manifest, ledger=custody.ledger,
                                     generation=authority["generation_id"], trust=custody.trust,
                                     now=custody.now, max_age=custody.max_age,
                                     request=inputs.request, contract=inputs.contract,
                                     partition=custody_scope["partition"])
            lock_dependencies = lock["dependencies"]

    if native:
        scalar.validate_request(request)
        require(observation["claim_scope"] == scalar.claim_scope_for_request(request) and observation["value_status"] == scalar.VALUE_STATUS
                and type(observation["origin"]) is dict and observation["origin"].get("synthetic") is True and
                observation["origin"].get("evidence_scope") == scalar.ORIGIN_SCOPE, "NATIVE_SCALAR_MATHEMATICAL_SCOPE")
        fresh = scalar.verify_native_scalar(inputs.source, inputs.request, proof_backend=inputs.native_backend)
    elif reported:
        scope = measured.CHART_CLAIM_SCOPE if request.get("format") == measured.CHART_REQUEST else measured.CLAIM_SCOPE
        require(observation["claim_scope"] == scope and observation["value_status"] == measured.VALUE_STATUS
                and observation["origin"] == {"synthetic": False, "evidence_scope": measured.ORIGIN_SCOPE,
                                              "qualification_status": "NOT_QUALIFIED"}, "OBSERVED_TRAINING_SCOPE")
        require(type(observation["exposure"]) is dict and observation["exposure"].get("partition") == "fit",
                "TRAINING_ADMISSION_FIT_PARTITION_REQUIRED")
        custody = inputs.custody
        fresh = measured.verify_observed_scalar(inputs.source, inputs.request, origin=inputs.measurement_origin,
                                                trust=custody.trust, now=custody.now, max_age=custody.max_age)
    else:
        fresh = api.verify(inputs.source, backend="exact-rational", attachments=inputs.acquisition_attachments)
    outcome = fresh.get("outcome")
    require(fresh.get("profile") == profile and type(outcome) is dict
            and fresh.get("source_digest") == proof_source_digest
            and outcome.get("request_digest") == _hash(request)
            and outcome.get("request_id") == request.get("request_id"),
            "TRAINING_ADMISSION_FRESH_PROOF")
    target = outcome.get("target")
    horizon = request.get("target_horizon")
    if native:
        require(canonical(target) == canonical(scalar.target_for_request(request)),
                "TRAINING_ADMISSION_TARGET")
    elif reported:
        require(canonical(target) == canonical(measured.target_for_request(request)) and
                outcome["recorded_features"] == observation["features"], "OBSERVED_TRAINING_COORDINATES")
    else:
        require(type(horizon) is dict and type(target) is dict
                and target == {"target_id": request.get("target_id"), "horizon_id": horizon.get("horizon_id"),
                               "start": horizon.get("start"), "end": horizon.get("end")}, "TRAINING_ADMISSION_TARGET")
    require(observation["target_id"] == target["target_id"], "TRAINING_ADMISSION_TARGET")
    feedback = api.export_training(fresh, contract, authority, execution=execution)
    require(feedback.get("format") == EXPORT_FORMAT, "TRAINING_ADMISSION_FEEDBACK")
    decision = feedback["reward_eligibility"]
    require(decision["eligible"] is True, "TRAINING_ADMISSION_INELIGIBLE",
            ", ".join(decision["reasons"]))
    enclosure = outcome.get("identified_target_enclosure")
    require(type(enclosure) is dict and set(enclosure) == {"lower", "upper"},
            "TRAINING_ADMISSION_TARGET_ENCLOSURE")
    lower, upper = interval(enclosure)
    require(lower <= rational(observation["value"]) <= upper, "TRAINING_ADMISSION_TARGET_VALUE")
    support = outcome.get("identified_target_values")
    require(type(support) is list and support, "TRAINING_ADMISSION_TARGET_SUPPORT")
    values = [rational(member) for member in support]
    require(sorted(set(values)) == values and values[0] == lower and values[-1] == upper
            and rational(observation["value"]) in values, "TRAINING_ADMISSION_TARGET_SUPPORT")
    require(type(observation["source"]) is dict and type(observation["exposure"]) is dict
            and type(observation["origin"]) is dict, "TRAINING_ADMISSION_PROVENANCE")
    require(type(observation["origin"].get("synthetic")) is bool
            and (outcome.get("study_sampling") != "synthetic" or observation["origin"]["synthetic"]),
            "TRAINING_ADMISSION_SYNTHETIC_ORIGIN")

    row_target = {key: observation[key] for key in ("target_id", "features", "value", "value_status")}
    row_target["identified_target_enclosure"] = enclosure
    uncertainty = {key: outcome.get(key) for key in ("numerical_error_upper", "identified_target_width", "risk_upper")}
    for channel, value in uncertainty.items():
        if value is not None:
            magnitude = rational(value)
            require(magnitude >= 0 and (channel != "risk_upper" or magnitude <= 1),
                    "TRAINING_ADMISSION_UNCERTAINTY")
    require(rational(uncertainty["identified_target_width"]) == upper - lower,
            "TRAINING_ADMISSION_UNCERTAINTY")
    uncertainty.update(status="OBSERVED", contract_ceilings=contract["ceilings"])
    rebuilt = export_training_record(
        feedback, contract, authority, record_id=observation["record_id"],
        source=observation["source"], target=row_target, uncertainty=uncertainty,
        exposure=observation["exposure"], origin=observation["origin"], execution=execution,
        claim_scope=observation["claim_scope"],
    )
    require(canonical(rebuilt) == canonical(record), "TRAINING_ADMISSION_ROW_MISMATCH")
    _checker(inputs.checker_build)
    roots = outcome.get("supporting_document_digests")
    require(type(roots) is dict and bool(roots), "TRAINING_ADMISSION_SOURCE_ROOTS")
    sources = {proof_source_digest, decision["root_digest"], *roots.values(), *_source_dependencies(observation["source"])}
    if profile == PROFILE:
        sources.update(_source_dependencies(_object(inputs.source)))
        for acquisition in outcome.get("verified_acquisition_records", []):
            sources.update(acquisition["content_digests"])
    if inputs.custody is not None:
        custody = inputs.custody
        sources.update(custody.ledger.register_fit_inputs(observation["exposure"]["exposure_id"], sources, custody.trust,
                                                         now=custody.now, max_age=custody.max_age))
    dependencies = {
        "proof": _hash(fresh), "checker": inputs.checker_build,
        "exposure": [_hash(observation["exposure"]), observation["exposure"]["exposure_id"]],
        "generation": [raw_digest(inputs.authority), authority["generation_id"]],
        "contract": sorted({raw_digest(inputs.contract), _hash(contract)}),
        "request": sorted({raw_digest(inputs.request), _hash(request)}),
        "source": sorted(sources),
        "observation": raw_digest(inputs.observation), "execution": raw_digest(inputs.execution),
        "feedback": _hash(feedback), **custody_deps, **lock_dependencies,
    }
    if inputs.custody is not None:
        provenance = {item for value in dependencies.values()
                      for item in (value if type(value) is list else [value])}
        provenance.update((record["record_id"], record["record_digest"], observation["target_id"]))
        provenance.update(value for value in observation["source"].values() if type(value) is str)
        excluded = inputs.custody.trust.withdrawn | inputs.custody.trust.advisories
        require(not provenance.intersection(excluded), "TRAINING_ADMISSION_INPUT_WITHDRAWN")
    body = {"format": FORMAT, "record_id": record["record_id"], "record_digest": record["record_digest"],
            "record_bytes_digest": _hash(record), "dependencies": dependencies,
            "verified_profile": profile, "fresh_outcome": feedback["outcome"], "custody": custody_scope,
            "generation_lock": lock, "decision_scope": decision["credit_scope"], "claim_scope": rebuilt["claim_scope"],
            "kernel_scope": feedback["kernel_scope"], "target": row_target, "source_roots": roots,
            "supervision": {"kind": {scalar.PROFILE: "kernel-proved-program-value", PROFILE: "model-conditional-finite-support",
                                     measured.PROFILE: "publisher-reported-measurement"}[profile], "values": support,
                            "point_identified": len(support) == 1, "empirical_ground_truth": False},
            "qualification_status": "NOT_QUALIFIED", "credit_granted": False}
    if profile == PROFILE and "measurement_binding" in request:
        body["supervision"].update(measurement_binding=request["measurement_binding"],
                                   verified_measurement_records=len(outcome["verified_acquisition_records"]))
    if reported:
        body["supervision"].update(unit=target["unit"], physical_measurement_error="not-established")
        if "chart" in target:
            body["supervision"]["measurement_chart"] = target["chart"]
    if native and request["format"] == scalar.QUANTITY_REQUEST:
        body["supervision"].update(kind="kernel-proved-program-quantity", quantity=target["quantity"])
    return {**body, "admission_digest": _hash(body)}


class TrainingAdmission:
    """Consumer-configured resolver from record ID to fresh external material."""
    def __init__(self, resolve: Callable[[str], AdmissionInputs]):
        require(callable(resolve), "TRAINING_ADMISSION_RESOLVER")
        self._resolve = resolve

    def admit(self, record, *, expected_custody=None):
        if type(record) is bytes:
            raw = record
            record = _object(raw)
            require(canonical(record) == raw, "TRAINING_ADMISSION_CANONICAL_RECORD")
        row = validate_training_record(record)
        try:
            inputs = self._resolve(row["record_id"])
        except (KeyError, OSError) as error:
            raise VerificationError("TRAINING_ADMISSION_EVIDENCE_UNAVAILABLE") from error
        require(type(inputs) is AdmissionInputs, "TRAINING_ADMISSION_EVIDENCE_UNAVAILABLE")
        if expected_custody is not None:
            snapshot, now, max_age = expected_custody
            custody = inputs.custody
            require(type(custody) is AdmissionCustody and type(custody.trust) is TrustSnapshot and
                    custody.trust.identity() == snapshot and custody.now == now and
                    type(custody.max_age) is int and 0 <= custody.max_age <= max_age,
                    "TRAINING_EXPORT_TRUST_SNAPSHOT")
        require(all(type(getattr(inputs, name)) is bytes for name in (
            "source", "request", "contract", "authority", "observation", "execution")),
            "TRAINING_ADMISSION_ORIGINAL_BYTES")
        if inputs.numerical_review is not None or _object(inputs.contract).get("required_profile") == routed.PROFILE:
            _, receipt = routed.reconstruct(inputs, expected=row)
            return _seal(receipt)
        return _seal(_reconstruct(row, inputs))

    def replay(self, record, receipt):
        """Compare a receipt against fresh verification under current host trust."""
        expected = self.admit(record)
        require(type(receipt) is dict, "TRAINING_ADMISSION_RECEIPT_MISMATCH")
        plain = validated_admission(expected, receipt.get("record_digest"))
        require(canonical(receipt) == canonical(plain), "TRAINING_ADMISSION_RECEIPT_MISMATCH")
        return expected

    def reread_interval(self, record, *, con, trust, now, max_age):
        """Recompute a previously reserved fit row in its training-store transaction."""
        row = validate_training_record(record)
        try:
            inputs = self._resolve(row["record_id"])
        except (KeyError, OSError) as error:
            raise VerificationError("TRAINING_ADMISSION_EVIDENCE_UNAVAILABLE") from error
        require(type(inputs) is AdmissionInputs and type(inputs.custody) is AdmissionCustody,
                "TRAINING_ADMISSION_EVIDENCE_UNAVAILABLE")
        custody = replace(inputs.custody, now=now, trust=trust, max_age=min(inputs.custody.max_age, max_age))
        _, receipt = routed.reconstruct(replace(inputs, custody=custody), expected=row, reserved_connection=con)
        return _seal(receipt)


def admission_for_batch(admission, records, refusals):
    receipts = {}
    if admission is None:
        return receipts
    require(type(admission) is TrainingAdmission, "TRAINING_ADMISSION_RESOLVER")
    for record in records:
        digest = record["record_digest"]
        try:
            receipts[digest] = TrainingAdmission.admit(admission, record)
        except VerificationError as error:
            reasons = refusals.setdefault(digest, [])
            if error.code not in reasons:
                reasons.append(error.code)
    return receipts
