"""Issue a coupled physical forecast before recording the first signed instrument acquisition."""
from ..core.codec import canonical, decode, digest
from ..core.errors import VerificationError, require
from ..evidence import coupled_history, planned_reading_release as acquisition
from ..language.v1.modules import MAX_MODULES
from ..language.v1.scientific import bind_source
from ..packages import measurement_inference
from ..packages.evidence import original_bytes
from . import forecast_register as register, planned_reading_custody, source_validation
from .sealed_observations import json_identity

FORMAT = "scicert-planned-reading-issue/1"
RELEASE = "scicert-planned-reading-release/1"
RESULT = "scicert-planned-reading-validation/1"
OPERATOR = "measurement_inference.coupled_history_posterior"
ERROR = "PLANNED_READING_VALIDATION"


def adoption_statement(issue):
    return {"format": "scicert-planned-reading-adoption/1", "issue": digest(issue)}


def _plan(plan):
    require(type(plan) is dict and plan.get("format") == FORMAT, ERROR + "_PLAN")
    fields = {"format", "study", "source", "request", "support", "binding", "issue_time", *register.ROLES}
    if "dependencies" in plan:
        fields.add("dependencies")
        modules = plan["dependencies"]
        require(type(modules) is list and len(modules) < MAX_MODULES and all(map(register._pin, modules))
                and len(set(modules)) == len(modules), ERROR + "_DEPENDENCIES")
    require(plan.keys() == fields and all(register._pin(plan[k]) for k in ("study", "source", "request", "support"))
            and type(plan["issue_time"]) is int and plan["issue_time"] >= 0
            and all(type(plan[k]) is str and plan[k] and plan[k] == plan[k].strip()
                    for k in ("binding", *register.ROLES)), ERROR + "_PLAN")


def _issue(raw):
    issue = decode(raw)
    require(type(issue) is dict and canonical(issue) == raw and register._pin(issue.get("prediction")), ERROR + "_ISSUE")
    plan = {k: v for k, v in issue.items() if k != "prediction"}
    _plan(plan)
    return issue, plan


def _raw(materials, pin):
    return original_bytes(materials, pin, error_code=ERROR + "_ORIGINAL", nonempty=True)


def fitted_study(plan, materials, *, budget=None):
    source = _raw(materials, plan["source"])
    request = _raw(materials, plan["request"])
    q = decode(request)
    require(type(q) is dict and type(q.get("format")) is str and q["format"] in coupled_history.PLANNED_FORMATS,
            ERROR + "_REQUEST")
    modules = {pin: _raw(materials, pin) for pin in plan.get("dependencies", ())}
    binding = bind_source(source, dependencies=tuple(modules.values())).binding(plan["binding"])
    require(binding.category == "inference" and binding.profile == OPERATOR, ERROR + "_BINDING")
    fit = coupled_history.evaluate_source(binding.value, materials, request, posterior=True, budget=budget)
    if "diagnostic" in fit:
        raise VerificationError(**fit["diagnostic"])
    require(fit["format"] == coupled_history.PLANNED_FORMATS[q["format"]] and fit.get("status") == "OPEN"
            and fit["planned_outcomes_observed"] is False
            and fit["withheld_observations_used_in_likelihood"] is False and type(fit["posteriors"]) is dict
            and fit["posteriors"], ERROR + "_INCOMPLETE_FORECAST")
    return source, request, modules, binding, fit


def prepare(plan, materials):
    """Reconstruct the forecast and freeze the original design, collection and sample identities."""
    _plan(plan)
    source, request, modules, binding, fit = fitted_study(plan, materials)
    originals = {pin: _raw(materials, pin) for pin in fit["originals"]}
    source_validation.check_workflow(source, plan["binding"], request, originals, measurement_inference.COUPLED_POSTERIOR,
                                     fit, ERROR + "_EXECUTION", ERROR + "_BINDING", dependencies=tuple(modules.values()))
    support_pin = plan["support"]
    support_raw = _raw(materials, support_pin)
    rows = acquisition.support_rows(support_raw, fit, originals)
    collections = {pin: _raw(materials, pin) for pin in {row["collection"] for row in rows.values()}}
    material = {plan["source"]: source, plan["request"]: request, **modules, **originals}
    require(len(material) == 2 + len(modules) + len(originals), ERROR + "_ORIGINAL_ROLES")
    source_ids = source_validation.identities(material)
    for raw in material.values():
        source_ids.update(source_validation.referenced_pins(raw, embedded_formats=planned_reading_custody.OBSERVATIONS))
    target_ids = source_validation.identities({support_pin: support_raw, **collections})
    collection_ids = {pin: json_identity(raw) or pin for pin, raw in collections.items()}
    require(support_pin not in collections and (json_identity(support_raw) or support_pin) not in collection_ids.values(),
            ERROR + "_COLLECTION_ROLE")
    families = {row["family"] for row in rows.values()}
    require(families.isdisjoint(target_ids), ERROR + "_FAMILY_ROLE")
    target_ids.update(families)
    target_ids.update(digest({"collection": collection_ids[row["collection"]], "sample": row["sample"]})
                      for row in rows.values())
    public_laws = {*fit["simulation_digests"], *fit["calibrations"].values()}
    references = planned_reading_custody.collection_reader(rows, originals, public_pins=public_laws,
                                                          measurement_pins=fit["measurement_digests"])
    for raw in collections.values():
        target_ids.update(references(raw))
    require(source_ids.isdisjoint(target_ids), ERROR + "_TARGET_IN_FIT")
    return {"format": "scicert-frozen-planned-reading-forecast/1", "plan": digest(plan), "fit": digest(fit),
            "forecast": acquisition.forecast_summary(fit), "module_lock_sha256": binding.module_lock_sha256,
            "originals": sorted({*material, support_pin, *collections}),
            "source_identities": sorted(source_ids), "target_identities": sorted(target_ids)}


def _validation(plan, receipt, frozen, native, reading):
    _, _, _, binding, fit = fitted_study(plan, frozen)
    require(receipt["fit"] == digest(fit) and receipt["forecast"] == acquisition.forecast_summary(fit)
            and binding.module_lock_sha256 == receipt["module_lock_sha256"],
            ERROR + "_FIT_CHANGED")
    return acquisition.score(fit, plan["support"], frozen[plan["support"]], native, reading, frozen)


def _certify(plan, receipt, frozen, native, reading, result, installation, proof_path, *, budget=None):
    from ..language.v1 import coupled_planned_release_native
    proof = coupled_planned_release_native.certify(plan, receipt, frozen, native, reading, result, installation,
                                                   proof_path, budget=budget)
    claims = ["original_released_reading_roster_kernel_checked", "original_released_reading_brier_loss_kernel_checked",
              "original_outcome_selected_target_law_kernel_checked"]
    if "observed_world_comparison" in result:
        claims.append("released_world_likelihood_comparison_kernel_checked")
    require(proof["source_sha256"] == plan["source"] and proof["adopted_request_sha256"] == plan["request"]
            and proof["binding"] == plan["binding"] and proof["module_lock_sha256"] == receipt["module_lock_sha256"]
            and proof["release_sha256"] == native and proof["support_sha256"] == plan["support"]
            and proof["registered_fit"] == receipt["fit"] and proof["result"] == result
            and all(proof.get(flag) is True for flag in claims), ERROR + "_NATIVE_MISMATCH")
    return proof


_PROFILE = source_validation.Study(
    name="planned_reading", read_issue=_issue, prepare=prepare, adoption_statement=adoption_statement,
    release_format=RELEASE, result_format=RESULT, result_field="reading_score", evaluate=_validation,
    certify=_certify, closed_inventory=True, checkable=lambda result: type(result.get("event_observed")) is bool,
)

disclosure_ids = _PROFILE.disclosure_ids
