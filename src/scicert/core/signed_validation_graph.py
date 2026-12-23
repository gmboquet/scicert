"""Original-input native graph replay of a first signed field acquisition."""

from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory

from ..policy.trust_snapshot import TrustSnapshot
from .codec import digest, ingress, raw_digest
from .errors import VerificationError, require

PROFILE = "signed-field-validation/v1"
CLAIM = "scicert-native-signed-field-validation-claim/1"
RECORDER_PINS = "scicert-native-graph-recorder-pins/1"


def validation_profile(fmt, error):
    from ..campaign import planned_reading_validation as planned, proxy_validation, stratigraphic_validation as dates

    if fmt == planned.FORMAT:
        return planned._PROFILE
    if fmt in (proxy_validation.FORMAT, proxy_validation.ACCURACY_FORMAT):
        return proxy_validation._PROFILE
    require(fmt in dates._PROFILES, error)
    return dates._PROFILES[fmt]


def planned_quantity(finding):
    from ..packages import measurement_inference as measurement
    from .coupled_posterior_graph import _project

    name = "planned_reading_probability"
    descriptor = measurement.ANSWER_OUTPUTS[measurement.COUPLED_POSTERIOR][name]
    return _project(descriptor, {"output": name}, finding)


def recorder_pins(packet, node_ids, requested, trust, now, max_age, budget):
    if not node_ids:
        require(requested is None, "UNSUPPORTED_PROFILE_REQUEST")
        return {}
    from .native_evidence_graph import _digest, _fields

    require(requested is not None, "NATIVE_GRAPH_RECORDER_PINS_REQUIRED")
    request = _fields(ingress(requested, budget.limits), {"format", "graph_sha256", "checkpoints"},
                      "NATIVE_GRAPH_RECORDER_PINS")
    require(request["format"] == RECORDER_PINS and request["graph_sha256"] == raw_digest(packet),
            "NATIVE_GRAPH_RECORDER_PINS")
    checkpoints = _fields(request["checkpoints"], node_ids, "NATIVE_GRAPH_RECORDER_PINS")
    for checkpoint in checkpoints.values():
        _digest(checkpoint, "NATIVE_GRAPH_RECORDER_PINS")
    require(isinstance(trust, TrustSnapshot) and trust.fresh(now, max_age), "FORECAST_TRUST_STALE")
    return checkpoints


def _fit_dependency(node, node_id, issue, results, profile):
    require(type(node_id) is str and any(item["node_id"] == node_id for item in node["dependencies"]),
            "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")
    fitted = results[node_id]
    require(fitted["profile"] == profile and fitted["kernel_checked"] is True,
            "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")
    prior = fitted["native_receipt"]
    require(prior["source_sha256"] == issue["source"] and prior["adopted_request_sha256"] == issue["request"]
            and prior["binding"] == issue["binding"], "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")
    return fitted


def replay(node, source, claim, attachments, installation, budget, *, results, checkpoint, trust, now, max_age):
    from ..campaign import planned_reading_validation as planned, proxy_validation, stratigraphic_validation as dates
    from ..campaign.forecast_register import ForecastRegister
    from ..campaign.stratigraphic_reading_validation import FORMATS as READING_FORMATS
    from ..evidence import coupled_history
    from ..language.v1.ast import LanguageError
    from .native_evidence_graph import COUPLED_POSTERIOR_PROFILE, STRATIGRAPHIC_PROFILE, _attachment_digests, _digest, _fields

    adopted = _fields(ingress(claim, budget.limits),
                      {"format", "validation_receipt", "registered_fit", "release", "acquisition", "fit_node"},
                      "NATIVE_GRAPH_SIGNED_CLAIM")
    require(adopted["format"] == CLAIM, "NATIVE_GRAPH_SIGNED_CLAIM")
    for name in ("validation_receipt", "registered_fit", "release", "acquisition"):
        _digest(adopted[name], "NATIVE_GRAPH_SIGNED_CLAIM")
    issue = ingress(source, budget.limits)
    require(type(issue) is dict and type(issue.get("format")) is str, "NATIVE_GRAPH_SIGNED_ISSUE")
    profile = issue["format"]
    study = validation_profile(profile, "NATIVE_GRAPH_SIGNED_ISSUE")
    issue, plan = study.read_issue(source)
    is_planned = profile == planned.FORMAT
    if is_planned or profile in (dates.POSTERIOR_FORMAT, *READING_FORMATS):
        expected_profile = COUPLED_POSTERIOR_PROFILE if is_planned else STRATIGRAPHIC_PROFILE
        fitted = _fit_dependency(node, adopted["fit_node"], issue, results, expected_profile)
        fit_receipt = fitted["native_receipt"]
        finding = fit_receipt["finding"]
        require(digest(finding, budget.limits) == adopted["registered_fit"], "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")
        if is_planned:
            expected_roles = {"request": plan["request"],
                              **{"module:" + pin: pin for pin in plan.get("dependencies", ())},
                              **{"evidence:" + pin: pin for pin in finding["originals"]}}
            require(finding["format"] in coupled_history.PLANNED_FORMATS.values()
                    and fitted["attachment_sha256"] == expected_roles
                    and fitted["native_result"]["quantity"] == planned_quantity(finding),
                    "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")
    else:
        require(adopted["fit_node"] is None, "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")

    roles = _fields(_attachment_digests(node), {"recorder"}, "NATIVE_GRAPH_SIGNED_RECORDER")
    recorder = attachments[roles["recorder"]]
    require(recorder.startswith(b"SQLite format 3\x00"), "NATIVE_GRAPH_SIGNED_RECORDER")
    with TemporaryDirectory(prefix="scicert-field-validation-") as directory:
        path = Path(directory) / "forecast.sqlite"
        path.write_bytes(recorder)
        register = ForecastRegister(path, read_only=True)
        if is_planned:
            check = register.replay_planned_reading
        elif study is proxy_validation._PROFILE:
            check = register.replay_proxy
        else:
            check = register.replay_stratigraphy
        try:
            outcome = check(raw_digest(source), adopted["validation_receipt"], trust=trust, now=now, max_age=max_age,
                            expected_audit_head=checkpoint, exact_snapshot=True, installation=installation,
                            proof_path=path.with_suffix(".lean"), budget=budget)
        except sqlite3.Error as error:
            raise VerificationError("NATIVE_GRAPH_SIGNED_RECORDER", path=node["node_id"]) from error
        except LanguageError as error:
            raise VerificationError(error.code, error.message, node["node_id"]) from error

    proof = outcome["native_validation"]["proof"]
    native = proof["native"]
    if is_planned:
        require("module_lock_sha256" in proof and proof["module_lock_sha256"] == fit_receipt["module_lock_sha256"],
                "NATIVE_GRAPH_SIGNED_FIT_DEPENDENCY")
    require(proof["source_sha256"] == issue["source"] and proof["adopted_request_sha256"] == issue["request"]
            and proof["binding"] == issue["binding"] and native["accepted"] is True and native["kernel_checked"] is True
            and native["per_input_kernel_proof"] is True
            and native["proof_environment"]["manifest_sha256"] == node["backend"]["environment_sha256"],
            "NATIVE_GRAPH_NATIVE_EVIDENCE_REQUIRED")
    require(all(outcome[name] == adopted[name] for name in ("validation_receipt", "registered_fit", "release", "acquisition")),
            "NATIVE_GRAPH_CLAIM_BINDING")
    return adopted, outcome
