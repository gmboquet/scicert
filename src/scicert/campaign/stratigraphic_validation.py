"""Freeze a fitted source study before the first attested date or proxy reading."""
from dataclasses import replace

from ..core.codec import canonical, decode, digest, raw_digest
from ..core.errors import require
from ..evidence import joint_chronology as dates
from ..language.v1.scientific import bind_source
from ..packages.earth_science import stratigraphic_evidence_comparison as comparison
from ..packages.earth_science import stratigraphic_identification as stratigraphy
from ..packages.earth_science import stratigraphic_joint_forecast as joint_forecast
from ..packages.earth_science import stratigraphic_posterior as posterior
from ..packages.earth_science import stratigraphic_prior_sensitivity as sensitivity
from ..packages.evidence import original_bytes
from . import forecast_register as register
from . import source_validation, stratigraphic_reading_validation as reading
from .sealed_observations import json_identity


FORMAT = "scicert-prospective-stratigraphy-issue/1"
POSTERIOR_FORMAT = "scicert-prospective-stratigraphic-posterior-issue/1"
SUPPORT = "scicert-prospective-dated-control-support/1"
RELEASE = "scicert-prospective-dated-control-release/1"
OPERATOR = "stratigraphic_history_set"
POSTERIOR_OPERATOR = "stratigraphic_history_posterior"
PLAN = {"format", "study", "source", "request", "support", "binding", "issue_time", *register.ROLES}


def adoption_statement(issue):
    return {"format": "scicert-stratigraphic-fit-and-sampling-adoption/1", "issue": digest(issue)}


def _raw(materials, pin):
    return original_bytes(materials, pin, error_code="STRATIGRAPHIC_ISSUE_ORIGINAL", nonempty=True)


def _plan(plan):
    options = (plan.keys() & reading.UPDATE_OPTIONS
               if type(plan) is dict and plan.get("format") == reading.UPDATE_FORMAT else set())
    require(type(plan) is dict and plan.keys() == (PLAN | options)
            and plan["format"] in (FORMAT, POSTERIOR_FORMAT, *reading.FORMATS)
            and all(type(plan[flag]) is bool for flag in options)
            and all(register._pin(plan[k]) for k in ("study", "source", "request", "support"))
            and type(plan["issue_time"]) is int and plan["issue_time"] >= 0
            and all(type(plan[k]) is str and plan[k] and plan[k] == plan[k].strip() for k in register.ROLES),
            "STRATIGRAPHIC_ISSUE_PLAN")
    dates._id(plan["binding"])


def _issue(raw):
    issue = decode(raw)
    require(type(issue) is dict and canonical(issue) == raw and register._pin(issue.get("prediction")),
            "STRATIGRAPHIC_ISSUE_FIELDS")
    plan = {k: v for k, v in issue.items() if k != "prediction"}
    _plan(plan)
    return issue, plan


def _source_binding(source, name, operator):
    binding = bind_source(source).binding(name)
    require(binding.category == "inference" and binding.profile == "earth_science." + operator,
            "STRATIGRAPHIC_ISSUE_BINDING")
    return binding.value


def _operator(plan):
    return POSTERIOR_OPERATOR if plan["format"] in (POSTERIOR_FORMAT, *reading.FORMATS) else OPERATOR


def _evaluate(operator, value, materials, request, *, released_control=None):
    if operator == POSTERIOR_OPERATOR:
        return posterior.evaluate_source(value, materials, request, released_control=released_control)
    return stratigraphy.evaluate_source(value, materials, request, history_set=True, released_control=released_control)


def prepare(plan, materials):
    """Compute the fit to sign from its source and full pre-release closure."""
    _plan(plan)
    source, request = (_raw(materials, plan[k]) for k in ("source", "request"))
    q = decode(request, dates.LIMITS)
    operator = _operator(plan)
    if plan["format"] in reading.FORMATS:
        formats = (posterior.COUPLED_REQUEST,)
    elif operator == POSTERIOR_OPERATOR:
        formats = (posterior.REQUEST, posterior.COUPLED_REQUEST)
    else:
        formats = (stratigraphy.HISTORY_SET_REQUEST, stratigraphy.AFFINE_HISTORY_SET_REQUEST,
                   stratigraphy.CALIBRATED_HISTORY_SET_REQUEST, stratigraphy.COUPLED_HISTORY_SET_REQUEST,
                   stratigraphy.COUPLED_HISTORY_SET_BOUNDS_REQUEST)
    require(type(q) is dict and q.get("format") in formats
            and ("heldout_controls" in q) == plan.get("after_selected_dates", False),
            "STRATIGRAPHIC_OUTCOME_IN_ISSUE")
    binding = plan["binding"]
    fit = _evaluate(operator, _source_binding(source, binding, operator), materials, request)
    if operator == POSTERIOR_OPERATOR:
        require(fit["status"] == "OPEN" and type(fit.get("posteriors")) is dict, "STRATIGRAPHIC_FIT_UNRESOLVED")
    else:
        require(fit["result_kind"] in ("exact-attainable-set", "outer-enclosure"), "STRATIGRAPHIC_FIT_UNRESOLVED")
    inputs = {pin: _raw(materials, pin) for pin in fit["originals"]}
    source_validation.check_workflow(source, binding, request, inputs, operator, fit,
                                     "STRATIGRAPHIC_ISSUE_EXECUTION", "STRATIGRAPHIC_ISSUE_BINDING")

    if plan["format"] in reading.FORMATS:
        originals = {**inputs, plan["source"]: source, plan["request"]: request}
        return reading.prepare(plan, q, fit, originals, lambda pin: _raw(materials, pin))

    support_raw = _raw(materials, plan["support"])
    support = decode(support_raw, dates.LIMITS)
    require(type(support) is dict and support.keys() == {"format", "location", "axis", "group", "collection"}
            and support["format"] == SUPPORT, "STRATIGRAPHIC_ACQUISITION_SUPPORT")
    location = dates._location(support["location"])
    dates._axis(support["axis"])
    group = dates._id(support["group"])
    chronology = decode(inputs[q["chronology"]], dates.LIMITS)
    _, groups = dates._curve(decode(inputs[chronology["calibration"]], dates.LIMITS))
    require(group in groups and len(chronology["controls"]) < 64, "STRATIGRAPHIC_ACQUISITION_SUPPORT")
    _, histories = dates._model(decode(inputs[chronology["model"]], dates.LIMITS))
    for sections in histories.values():
        dates._age(location, sections)
    families = {control["family"] for control in fit["dated_controls"].values()}
    families.update(event["family"] for event in chronology["events"])
    require(location["id"] not in fit["dated_controls"] and location["family"] not in families,
            "STRATIGRAPHIC_ACQUISITION_FAMILY")
    collection = support["collection"]
    collection_raw = _raw(materials, collection)
    originals = {**inputs, plan["source"]: source, plan["request"]: request, plan["support"]: support_raw}
    input_ids = source_validation.identities(originals)
    collection_identity = json_identity(collection_raw) or collection
    collection_ids = {collection, collection_identity}
    require(collection_ids.isdisjoint(input_ids), "STRATIGRAPHIC_ACQUISITION_COLLECTION")
    slot = {"collection": collection_identity, **{k: support["location"][k] for k in ("section", "depth", "side")}}
    targets = {plan["support"], location["family"], digest(slot)} | collection_ids
    return {"format": "scicert-frozen-stratigraphic-fit/1", "plan": digest(plan), "fit": digest(fit),
            "originals": sorted({*originals, collection}), "source_identities": sorted(input_ids | families),
            "target_identities": sorted(targets)}


def _validation(plan, receipt, frozen, control_pin, control_bytes):
    support = decode(frozen[plan["support"]], dates.LIMITS)
    control = decode(control_bytes, dates.LIMITS)
    require(type(control) is dict and control.keys() == {"format", "location", "axis", "group", "observation"}
            and control["format"] == dates.CONTROL
            and all(control[k] == support[k] for k in ("location", "axis", "group")),
            "STRATIGRAPHIC_ACQUISITION_SUPPORT")
    name = control["location"]["id"]
    operator = _operator(plan)
    value = _source_binding(frozen[plan["source"]], plan["binding"], operator)
    observed = _evaluate(operator, value, {**frozen, control_pin: control_bytes}, frozen[plan["request"]],
                         released_control=(name, control_pin))
    projection = _posterior_projection if operator == POSTERIOR_OPERATOR else _release_projection
    return projection(observed, name, control_pin, receipt["fit"])


def _release_projection(observed, name, control_pin, fitted_digest):
    if observed["result_kind"] == "unresolved":
        return {k: observed[k] for k in ("result_kind", "identification_status", "diagnostic")}
    followup = observed.pop("heldout_validation")
    observed["dated_controls"].pop(name)
    observed["originals"].remove(control_pin)
    histories = {key: mode.pop("heldout_validation") for key, mode in observed["histories"].items()}
    require(digest(observed) == fitted_digest, "STRATIGRAPHIC_FIT_CHANGED")
    return {**followup, "histories": histories}


def _posterior_projection(observed, name, control_pin, fitted_digest):
    if observed["status"] != "OPEN":
        return {k: observed[k] for k in ("status", "result_kind", "diagnostic")}
    followup = observed.pop("heldout_validation")
    control = observed["dated_controls"].pop(name)
    require(followup["controls"] == [name] and control["source"] == control_pin and control["role"] == "withheld",
            "STRATIGRAPHIC_POSTERIOR_RELEASE_SELECTION")
    observed["originals"].remove(control_pin)
    archives = {}
    for archive, report in observed["archives"].items():
        cells = [{"calibration_cell": row["calibration_cell"],
                  "prior_mass_with_heldout_dates": row.pop("prior_mass_with_heldout_dates")}
                 for row in report["dated_cells"]]
        worlds = {}
        for world, record in report["world_reports"].items():
            update = {key.removeprefix("heldout_"): record.pop(key)
                      for key in tuple(record) if key.startswith("heldout_")}
            channels = {ch: sensor.pop("heldout_on_dated_support") for ch, sensor in record["channels"].items()
                        if "heldout_on_dated_support" in sensor}
            if channels:
                update["channel_error_bounds_on_dated_support"] = channels
            worlds[world] = update
        archives[archive] = {"dated_cells": cells, "world_reports": worlds}
    require(digest(observed) == fitted_digest, "STRATIGRAPHIC_FIT_CHANGED")
    return {**followup, "control": {"id": name, **control}, "archives": archives}


def _certify_release(plan, receipt, frozen, control_pin, control_bytes, result, installation, proof_path, *, budget=None):
    from ..language.v1.stratigraphic_identification_native import certify_release

    control = decode(control_bytes, dates.LIMITS)
    name = control["location"]["id"]
    proof = certify_release(
        frozen[plan["source"]], frozen[plan["request"]], binding=plan["binding"], adopted_digest=plan["request"],
        attachments={**frozen, control_pin: control_bytes}, released_control=(name, control_pin),
        installation=installation, proof_path=proof_path, budget=budget)
    finding = proof.pop("finding")
    require(proof["heldout_target_projection_kernel_checked"] and
            proof["released_control"] == {"id": name, "source": control_pin} and
            _release_projection(finding, name, control_pin, receipt["fit"]) == result,
            "STRATIGRAPHIC_NATIVE_RELEASE_MISMATCH")
    if "heldout_discrimination" in result:
        require(proof.get("original_dated_pair_discrimination_kernel_checked") is True,
                "STRATIGRAPHIC_NATIVE_RELEASE_MISMATCH")
    return proof


def _certify_posterior_release(plan, receipt, frozen, control_pin, control_bytes, result, installation, proof_path, *, budget=None):
    from ..language.v1.stratigraphic_posterior_native import certify

    name = decode(control_bytes, dates.LIMITS)["location"]["id"]
    proof = certify(
        frozen[plan["source"]], frozen[plan["request"]], binding=plan["binding"], adopted_digest=plan["request"],
        attachments={**frozen, control_pin: control_bytes}, released_control=(name, control_pin),
        installation=installation, proof_path=proof_path, budget=budget)
    finding = proof.pop("finding")
    require(proof["original_inputs_kernel_checked"] and proof["heldout_dates_interpreted_under_fitted_probability_measure"]
            and proof["updated_probability_measure_is_conditioned_fitted_measure"]
            and proof["released_control"] == {"id": name, "source": control_pin}
            and _posterior_projection(finding, name, control_pin, receipt["fit"]) == result,
            "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
    if "calendar_age_window" in result:
        require(proof.get("original_heldout_calendar_age_probabilities_kernel_checked") is True,
                "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
        if result["calendar_age_window"].get("include_target", False):
            require(proof.get("original_heldout_calendar_target_probabilities_kernel_checked") is True,
                    "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
        if result["calendar_age_window"].get("retain_modes", False):
            require(proof.get("original_heldout_calendar_mode_probabilities_kernel_checked") is True,
                    "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
    if sensitivity.FIELD in result:
        require(proof.get("original_heldout_prior_family_probabilities_kernel_checked") is True,
                "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
        if sensitivity.MODE_VERTICES in result:
            require(proof.get("original_heldout_prior_family_mode_probabilities_kernel_checked") is True,
                    "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
    if "future_reading" in result:
        require(proof.get("original_heldout_future_reading_probabilities_kernel_checked") is True,
                "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
    if joint_forecast.FIELD in result:
        require(proof.get("original_heldout_joint_future_reading_probabilities_kernel_checked") is True,
                "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
        if joint_forecast.FAMILY in result:
            require(proof.get("original_heldout_joint_future_reading_prior_family_kernel_checked") is True,
                    "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
    if comparison.FIELD in result:
        require(proof.get("original_history_evidence_pair_kernel_checked") is True
                and proof.get("original_heldout_history_evidence_comparison_kernel_checked") is True,
                "STRATIGRAPHIC_POSTERIOR_NATIVE_RELEASE_MISMATCH")
    return proof


def _native_request(raw):
    adopted = decode(raw, dates.LIMITS)
    require(adopted["format"] in (stratigraphy.AFFINE_HISTORY_SET_REQUEST,
                                  stratigraphy.CALIBRATED_HISTORY_SET_REQUEST,
                                  stratigraphy.COUPLED_HISTORY_SET_REQUEST,
                                  stratigraphy.COUPLED_HISTORY_SET_BOUNDS_REQUEST), "STRATIGRAPHIC_NATIVE_REQUEST")


_PROFILE = source_validation.Study(
    name="stratigraphic", read_issue=_issue, prepare=prepare, adoption_statement=adoption_statement,
    release_format=RELEASE, release_limits=dates.LIMITS, result_format="scicert-prospective-stratigraphy-result/1",
    result_field="heldout_validation", evaluate=_validation, native_request=_native_request, certify=_certify_release,
)

_POSTERIOR_PROFILE = source_validation.Study(
    name="stratigraphic_posterior", read_issue=_issue, prepare=prepare, adoption_statement=adoption_statement,
    release_format=RELEASE, release_limits=dates.LIMITS, result_format="scicert-prospective-stratigraphic-posterior-result/1",
    result_field="heldout_validation", evaluate=_validation, certify=_certify_posterior_release,
    checkable=lambda result: type(result.get("posteriors")) is dict,
)


_READING_PROFILE = source_validation.Study(
    name="stratigraphic_reading", read_issue=_issue, prepare=prepare, adoption_statement=adoption_statement,
    release_format=reading.RELEASE, release_limits=dates.LIMITS, result_format=reading.RESULT,
    result_field="reading_validation", evaluate=reading.validate_release, certify=reading.certify_release,
    checkable=lambda result: "brier_loss_by_prior" in result, closed_inventory=True,
)

_PROFILES = {
    FORMAT: _PROFILE, POSTERIOR_FORMAT: _POSTERIOR_PROFILE, reading.FORMAT: _READING_PROFILE,
    reading.UPDATE_FORMAT: replace(_READING_PROFILE, result_format=reading.UPDATE_RESULT),
}


def _profile(issue):
    return _PROFILES[issue["format"]]


def disclosure_ids(con, key, issue, release_pin):
    return _profile(issue).disclosure_ids(con, key, issue, release_pin)


def freeze(db, raw, adoption_envelope, forecast_envelope, materials, *, trust, now, max_age, history_materials=None):
    issue, _ = _issue(raw)
    return source_validation.freeze(_profile(issue), db, raw, adoption_envelope, forecast_envelope, materials,
                                    trust=trust, now=now, max_age=max_age, history_materials=history_materials)


def _stored_profile(db, key):
    require(register._pin(key), "FORECAST_ISSUE_PIN")
    with db.read_transaction() as con:
        row = con.execute("SELECT declaration FROM forecast_issues WHERE issue_id=?", (key,)).fetchone()
        require(row and raw_digest(row[0]) == key, "FORECAST_ISSUE_UNKNOWN")
        issue, _ = _issue(row[0])
    return _profile(issue)


def validate(db, key, request, release_envelope, materials, *, trust, now, max_age,
             installation=None, proof_path=None):
    return source_validation.validate(_stored_profile(db, key), db, key, request, release_envelope, materials,
                                      trust=trust, now=now, max_age=max_age, installation=installation,
                                      proof_path=proof_path)


def replay(db, key, validation_receipt, *, trust, now, max_age, expected_audit_head=None,
           installation=None, proof_path=None, exact_snapshot=False, budget=None):
    return source_validation.replay(_stored_profile(db, key), db, key, validation_receipt, trust=trust,
                                    now=now, max_age=max_age, expected_audit_head=expected_audit_head,
                                    installation=installation, proof_path=proof_path, exact_snapshot=exact_snapshot, budget=budget)
