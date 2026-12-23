"""Freeze the predicted reading of a registered proxy before its first attested acquisition."""
from ..core.codec import canonical, decode, digest
from ..core.errors import require
from ..language.v1.modules import MAX_MODULES
from ..language.v1.scientific import bind_source
from ..numerics.rational import format_q, rational
from ..packages import measurement_inference
from ..packages.evidence import original_bytes
from . import forecast_register as register, proxy_accuracy, source_validation
from .sealed_observations import json_identity
from .source_validation import referenced_pins as _referenced_pins


FORMAT = "scicert-prospective-proxy-issue/1"
ACCURACY_FORMAT = "scicert-prospective-proxy-issue/2"
RELEASE = "scicert-prospective-proxy-release/1"
SUPPORT = "scicert-prospective-proxy-acquisition/1"
REQUEST = "scicert-prospective-proxy-request/1"
PLAN = {"format", "study", "source", "request", "support", "binding", "issue_time", *register.ROLES}


def adoption_statement(issue):
    return {"format": "scicert-proxy-fit-and-sampling-adoption/1", "issue": digest(issue)}


def _plan(plan):
    require(type(plan) is dict and plan.get("format") in (FORMAT, ACCURACY_FORMAT), "PROXY_ISSUE_PLAN")
    accuracy = plan["format"] == ACCURACY_FORMAT
    fields = PLAN | {"accuracy_criterion"} if accuracy else PLAN
    if accuracy and "dependencies" in plan:
        fields = fields | {"dependencies"}
        pins = plan["dependencies"]
        require(type(pins) is list and len(pins) < MAX_MODULES and all(register._pin(pin) for pin in pins)
                and len(set(pins)) == len(pins), "PROXY_ISSUE_DEPENDENCIES")
    require(plan.keys() == fields
            and all(register._pin(plan[k]) for k in ("study", "source", "request", "support"))
            and type(plan["issue_time"]) is int and plan["issue_time"] >= 0
            and all(type(plan[k]) is str and plan[k] and plan[k] == plan[k].strip() for k in register.ROLES)
            and type(plan["binding"]) is str and bool(plan["binding"]), "PROXY_ISSUE_PLAN")
    if accuracy:
        proxy_accuracy.check(plan["accuracy_criterion"])


def _issue(raw):
    issue = decode(raw)
    require(type(issue) is dict and canonical(issue) == raw and register._pin(issue.get("prediction")),
            "PROXY_ISSUE_FIELDS")
    plan = {k: v for k, v in issue.items() if k != "prediction"}
    _plan(plan)
    return issue, plan


def _raw(materials, pin):
    return original_bytes(materials, pin, error_code="PROXY_ISSUE_ORIGINAL", nonempty=True)


def _binding(source, name, dependencies):
    binding = bind_source(source, dependencies=dependencies).binding(name)
    require(binding.category == "inference" and binding.profile == "measurement_inference.prospective_proxy",
            "PROXY_ISSUE_BINDING")
    return binding


def prepare(plan, materials):
    """Recompute the unobserved reading support from the adopted source and original inputs."""
    from ..evidence import prospective_proxy

    _plan(plan)
    source, request, acquisition_raw = (_raw(materials, plan[k]) for k in ("source", "request", "support"))
    q, acquisition = decode(request), decode(acquisition_raw)
    require(type(q) is dict and q.keys() == {"format", "model_digest", "target_id", "acquisition_digest", "trajectory_reduction"}
            and q["format"] == REQUEST and q["acquisition_digest"] == plan["support"]
            and type(acquisition) is dict and acquisition.get("format") == SUPPORT, "PROXY_ISSUE_SUPPORT")
    modules = {pin: _raw(materials, pin) for pin in plan.get("dependencies", ())}
    dependencies = tuple(modules.values())
    binding = _binding(source, plan["binding"], dependencies)
    fit = prospective_proxy.evaluate_source(binding.value, materials, request)
    # A fully reconstructed /2 forecast can carry unresolved curve coverage
    # in one world. Its signed criterion records the missing guarantee.
    resolved = fit.get("result_kind") in (prospective_proxy.EXACT, prospective_proxy.OUTER)
    partial = (plan["format"] == ACCURACY_FORMAT and fit.get("result_kind") == "unresolved"
               and fit.get("baseline_result_kind") in (prospective_proxy.EXACT, prospective_proxy.OUTER)
               and bool(fit.get("prediction", {}).get("worlds")))
    require((resolved or partial) and "followup" not in fit, "PROXY_FIT_UNRESOLVED")
    originals = {pin: _raw(materials, pin) for pin in fit["originals"]}
    source_validation.check_workflow(source, plan["binding"], request, originals, measurement_inference.PROSPECTIVE,
                                     fit, "PROXY_ISSUE_EXECUTION", "PROXY_ISSUE_BINDING", dependencies=dependencies)
    family, collection = acquisition["family"], acquisition["collection"]
    require(register._pin(family) and register._pin(collection) and plan["support"] in originals
            and collection in originals and acquisition["calibration_digest"] in originals, "PROXY_ISSUE_SUPPORT")
    descriptors = {plan["support"]: acquisition_raw, collection: originals[collection]}
    future = source_validation.identities(descriptors)
    # The family names a sample without making its eventual reading available.
    # The collection is an original document with both byte and content identity.
    require(plan["support"] != collection and json_identity(acquisition_raw) != json_identity(originals[collection])
            and family not in future, "PROXY_ACQUISITION_FAMILY")
    collection_id = json_identity(originals[collection]) or collection
    slot = digest({"collection": collection_id, "support": acquisition["support"], "time_datum": acquisition["time_datum"],
                   "age": [format_q(rational(t, 256)) for t in acquisition["age"]], "state": acquisition["probe"]["state"]})
    future.update((family, slot))
    evidence = {pin: raw for pin, raw in originals.items() if pin not in descriptors}
    baseline = fit["baseline_finding"]
    require(set(baseline["originals"]) <= evidence.keys() and acquisition["calibration_digest"] in evidence,
            "PROXY_ACQUISITION_ROLE_REUSE")
    programs = {plan["source"]: source, **modules}
    inventory = {*originals, *programs, plan["request"]}
    require(len(inventory) == len(originals) + len(modules) + 2, "PROXY_ACQUISITION_ROLE_REUSE")
    fitted = source_validation.identities({**evidence, **programs, plan["request"]: request})
    # Observations, laws and charts may use a content digest as a scientific
    # label. Check these as well as the byte and canonical digests of files.
    for raw in evidence.values():
        fitted.update(_referenced_pins(raw))
    # The source and request deliberately name the adopted acquisition. That
    # one reference is part of the protocol; other issue-side pins stay bound.
    for raw in (*programs.values(), request):
        fitted.update(_referenced_pins(raw) - {plan["support"]})
    require(fitted.isdisjoint(future), "PROXY_ACQUISITION_ROLE_REUSE")
    # The acquisition and collection can declare upstream identities, even
    # when a later release uses a different byte encoding of the same reading.
    metadata = {k: v for k, v in acquisition.items() if k not in ("family", "collection")}
    fitted.update(_referenced_pins(canonical(metadata)))
    require(fitted.isdisjoint(future), "PROXY_ACQUISITION_ROLE_REUSE")
    fitted.update(_referenced_pins(originals[collection]) - future)
    receipt = {"format": "scicert-frozen-proxy-prediction/1", "plan": digest(plan), "fit": digest(fit),
               "baseline_fit": digest(baseline), "predicted_reading_center_support": fit["prediction"].get("reading_center_support"),
               "originals": sorted(inventory),
               "source_identities": sorted(fitted), "target_identities": sorted(future)}
    if plan["format"] == ACCURACY_FORMAT:
        receipt.update(format="scicert-frozen-proxy-prediction/2",
                       preregistered_accuracy=proxy_accuracy.preregister(plan["accuracy_criterion"], fit))
    if modules:
        receipt["module_lock_sha256"] = binding.module_lock_sha256
    return receipt


def _followup(report, issued_fit, native):
    require(type(report) is dict and type(report.get("followup")) is dict, "PROXY_RELEASE_FINDING")
    followup = report["followup"]
    require(followup.get("released") == native and digest({k: v for k, v in report.items() if k != "followup"}) == issued_fit,
            "PROXY_FIT_CHANGED")
    return followup


def _validation(plan, receipt, frozen, native, reading):
    from ..evidence import prospective_proxy

    dependencies = tuple(frozen[pin] for pin in plan.get("dependencies", ()))
    binding = _binding(frozen[plan["source"]], plan["binding"], dependencies)
    require(binding.module_lock_sha256 == receipt.get("module_lock_sha256"), "PROXY_MODULE_LOCK_CHANGED")
    report = prospective_proxy.evaluate_source(binding.value, {**frozen, native: reading}, frozen[plan["request"]], released=native)
    return _assessed_followup(report, receipt, native)


def _assessed_followup(report, receipt, native):
    followup = _followup(report, receipt["fit"], native)
    if "preregistered_accuracy" in receipt:
        assessment = proxy_accuracy.assess(receipt["preregistered_accuracy"], followup, receipt["fit"])
        return {**followup, "accuracy_assessment": assessment}
    return followup


def _certify_release(plan, receipt, frozen, native, reading, result, installation, proof_path, *, budget=None):
    from ..language.v1.prospective_proxy_native import certify_release

    proof = certify_release(frozen[plan["source"]], frozen[plan["request"]], binding=plan["binding"],
                            adopted_digest=plan["request"], attachments={**frozen, native: reading}, released=native,
                            installation=installation, proof_path=proof_path,
                            dependencies=tuple(frozen[pin] for pin in plan.get("dependencies", ())), budget=budget)
    require(proof.get("original_future_reading_projection_kernel_checked") is True
            and proof.get("released_target_projection_kernel_checked") is True and proof.get("release_sha256") == native
            and proof.get("source_sha256") == plan["source"] and proof.get("binding") == plan["binding"]
            and proof.get("module_lock_sha256") == receipt.get("module_lock_sha256")
            and proof.get("adopted_request_sha256") == plan["request"]
            and _assessed_followup(proof["finding"], receipt, native) == result, "PROXY_NATIVE_RELEASE_MISMATCH")
    return proof


_PROFILE = source_validation.Study(
    name="proxy", read_issue=_issue, prepare=prepare, adoption_statement=adoption_statement, release_format=RELEASE,
    result_format="scicert-prospective-proxy-validation/1", result_field="followup", evaluate=_validation,
    certify=_certify_release, closed_inventory=True,
)

disclosure_ids = _PROFILE.disclosure_ids


def freeze(db, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age, history_materials=None):
    return source_validation.freeze(_PROFILE, db, raw, adoption_envelope, forecast_envelope, materials,
                                    trust=trust, now=now, max_age=max_age, history_materials=history_materials)


def validate(db, key, request, release_envelope, materials, *, trust, now, max_age, installation=None, proof_path=None):
    result = source_validation.validate(_PROFILE, db, key, request, release_envelope, materials, trust=trust,
                                        now=now, max_age=max_age, installation=installation, proof_path=proof_path)
    return _with_accuracy_scope(result)


def replay(db, key, validation_receipt, *, trust, now, max_age, expected_audit_head=None,
           installation=None, proof_path=None, exact_snapshot=False, budget=None):
    result = source_validation.replay(_PROFILE, db, key, validation_receipt, trust=trust, now=now, max_age=max_age,
                                      expected_audit_head=expected_audit_head,
                                      installation=installation, proof_path=proof_path, exact_snapshot=exact_snapshot, budget=budget)
    return _with_accuracy_scope(result)


def _with_accuracy_scope(result):
    assessment = result["followup"].get("accuracy_assessment")
    if assessment is not None and "native_validation" in result:
        result["native_validation"]["host_accuracy"] = {
            "criterion_digest": assessment["criterion_digest"], "assessment_digest": digest(assessment),
            "thresholds_kernel_checked": False,
        }
    return result
