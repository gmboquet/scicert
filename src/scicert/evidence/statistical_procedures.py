"""General statistical procedure contracts and simultaneous risk accounting."""
from __future__ import annotations

from importlib.resources import files
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import re
import tempfile
from typing import Any

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from ..core.lean_bridge import LeanInstallation
from ..numerics.rational import format_q, probability, rational


ADAPTIVE_FORMAT = "scicert-adaptive-composition/0.1"
ADAPTIVE_CLAIM_FORMAT = "scicert-adaptive-composition-claim/0.1"
ADAPTIVE_THEOREM = "SciCert.Statistics.AdaptiveComposition.stopped_selected_failure_coverage"
JOINT_PROCEDURE_METHOD = "measurable-joint-calibration/v1"


def _adaptive_law(value: Any) -> dict[str, Any]:
    value = _fields(value, {"identity", "measurable_space", "probability_witness", "study_sampling"})
    require(type(value["identity"]) is str and bool(value["identity"]), "ADAPTIVE_LAW_IDENTITY")
    require(type(value["measurable_space"]) is str and bool(value["measurable_space"]),
            "ADAPTIVE_MEASURABLE_SPACE")
    _digest(value["probability_witness"], "ADAPTIVE_PROBABILITY_LAW")
    require(value["study_sampling"] in ("actual", "hypothetical"), "STUDY_SAMPLING")
    return value


def _adaptive_marginal(value: Any, law: str, code: str) -> Fraction:
    value = _fields(value, {"identity", "law", "measurable_event_witness", "bad_risk",
                            "bad_risk_witness"})
    require(type(value["identity"]) is str and bool(value["identity"]), "ADAPTIVE_EVENT_IDENTITY")
    require(value["law"] == law, "ADAPTIVE_JOINT_LAW_MISMATCH")
    _digest(value["measurable_event_witness"], code + "_MEASURABILITY")
    _digest(value["bad_risk_witness"], code + "_RISK_EVIDENCE")
    return probability(value["bad_risk"])


def verify_adaptive_composition(value: Any, *, requested_claim: Any = None,
                                budget: Budget | None = None) -> dict[str, Any]:
    """Check the original-byte I05 stopping/selection/failure consumer contract.

    The source certificate and request are decoded independently and their raw
    bytes are hashed. This is a host contract check, not native original-byte
    decoding or evidence that a declared sampling/failure premise holds.
    """
    budget = budget or Budget()
    raw = value if type(value) is bytes else canonical(value, budget.limits)
    document = _fields(ingress(raw, budget.limits), {"format", "native", "claim"},
                       "ADAPTIVE_FIELDS")
    require(document["format"] == ADAPTIVE_FORMAT, "ADAPTIVE_FORMAT")
    native = _fields(document["native"], {"source_sha256", "theorem"}, "ADAPTIVE_NATIVE_FIELDS")
    _digest(native["source_sha256"], "ADAPTIVE_NATIVE_SOURCE")
    require(native["theorem"] == ADAPTIVE_THEOREM, "ADAPTIVE_THEOREM_PROFILE")
    claim = _fields(document["claim"], {
        "format", "law", "calibration_family", "selector", "prediction", "execution",
        "independence", "failure_semantics", "claimed_lower_bound",
    }, "ADAPTIVE_CLAIM_FIELDS")
    require(claim["format"] == ADAPTIVE_CLAIM_FORMAT, "ADAPTIVE_CLAIM_FORMAT")
    law = _adaptive_law(claim["law"])
    law_identity = law["identity"]

    family = claim["calibration_family"]
    require(type(family) is list and bool(family), "ADAPTIVE_SELECTION_FAMILY")
    identities = [entry.get("identity") if type(entry) is dict else None for entry in family]
    require(all(type(identity) is str and bool(identity) for identity in identities) and
            len(set(identities)) == len(identities), "ADAPTIVE_SELECTION_FAMILY")
    family_risks = []
    for entry in family:
        entry = _fields(entry, {
            "identity", "law", "time_uniform_event", "time_uniform_risk",
            "time_uniform_witness", "stopping_time", "stopping_measurable_witness",
        }, "ADAPTIVE_PROCEDURE_FIELDS")
        require(entry["law"] == law_identity, "ADAPTIVE_JOINT_LAW_MISMATCH")
        require(type(entry["time_uniform_event"]) is str and bool(entry["time_uniform_event"]),
                "ADAPTIVE_TIME_UNIFORM_EVENT")
        _digest(entry["time_uniform_witness"], "ADAPTIVE_TIME_UNIFORM_EVIDENCE")
        require(type(entry["stopping_time"]) is str and bool(entry["stopping_time"]),
                "ADAPTIVE_STOPPING_IDENTITY")
        _digest(entry["stopping_measurable_witness"], "ADAPTIVE_STOPPING_MEASURABILITY")
        family_risks.append(probability(entry["time_uniform_risk"]))

    selector = _fields(claim["selector"], {"identity", "law", "family",
                                           "fiber_measurable_witnesses"},
                       "ADAPTIVE_SELECTOR_FIELDS")
    require(type(selector["identity"]) is str and bool(selector["identity"]),
            "ADAPTIVE_SELECTOR_IDENTITY")
    require(selector["law"] == law_identity, "ADAPTIVE_JOINT_LAW_MISMATCH")
    require(selector["family"] == identities, "ADAPTIVE_HIDDEN_SELECTION")
    fibers = selector["fiber_measurable_witnesses"]
    require(type(fibers) is dict and set(fibers) == set(identities),
            "ADAPTIVE_SELECTOR_MEASURABILITY")
    for identity in identities:
        _digest(fibers[identity], "ADAPTIVE_SELECTOR_MEASURABILITY")

    prediction_risk = _adaptive_marginal(claim["prediction"], law_identity, "ADAPTIVE_PREDICTION")
    execution_risk = _adaptive_marginal(claim["execution"], law_identity, "ADAPTIVE_EXECUTION")
    require(claim["independence"] == "not-assumed", "ADAPTIVE_INDEPENDENCE_NOT_ESTABLISHED")
    require(claim["failure_semantics"] == "explicit-good-event-no-success-conditioning/v1",
            "ADAPTIVE_FAILURE_CONDITIONING")
    selection_risk = min(probability("1/1"), sum(family_risks, probability("0/1")))
    terminal_risk = min(probability("1/1"), prediction_risk + execution_risk)
    lower_bound = 1 - selection_risk - terminal_risk
    require(rational(claim["claimed_lower_bound"]) == lower_bound, "ADAPTIVE_COVERAGE_BOUND")

    if requested_claim is None:
        request_raw = canonical(claim, budget.limits)
        request = claim
    else:
        request_raw = (requested_claim if type(requested_claim) is bytes else
                       canonical(requested_claim, budget.limits))
        request = ingress(request_raw, budget.limits)
    require(canonical(request, budget.limits) == canonical(claim, budget.limits),
            "FOREIGN_ADAPTIVE_REQUEST")
    return {
        "status": "OPEN",
        "resolution": "NATIVE_REPLAY_REQUIRED",
        "host_check": "original-byte-contract-only",
        "theorem": ADAPTIVE_THEOREM,
        "native_source_sha256": native["source_sha256"],
        "source_sha256": raw_digest(raw),
        "request_sha256": raw_digest(request_raw),
        "claim": claim,
        "law_identity": law_identity,
        "selection_risk": format_q(selection_risk),
        "prediction_risk": format_q(prediction_risk),
        "execution_failure_risk": format_q(execution_risk),
        "terminal_risk": format_q(terminal_risk),
        "joint_coverage_lower_bound": format_q(lower_bound),
        "dependence_scope": "single-arbitrary-measurable-law/v1",
        "stopping_scope": "measurable-stopping-with-time-uniform-bad-event-bound/v1",
        "selection_scope": "measurable-selector-within-simultaneously-covered-finite-family/v1",
        "failure_scope": "explicit-execution-good-event-without-success-conditioning/v1",
        "failure_outcomes_retained": True,
        "independence_assumed": False,
        "study_sampling": law["study_sampling"],
        "actual_study_sampling_established": False,
        "empirical_risk_established": False,
        "realized_target_membership": "NOT_ESTABLISHED",
        "kernel_checked": False,
        "source_to_parameter_binding": "HOST_ORIGINAL_BYTE_BINDING_NATIVE_REPLAY_REQUIRED",
        "qualification_status": "NOT_QUALIFIED",
    }


ADAPTIVE_PARAMETER_MODULES = [
    "SciCert.Analysis", "SciCert.EventBounds", "SciCert.Statistics.Risk",
    "SciCert.Statistics.UniformUnit", "SciCert.Statistics.JointCalibration",
    "SciCert.Statistics.AdaptiveComposition",
]
ADAPTIVE_WIRE_MODULES = ["SciCert.Wire." + name for name in [
    "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
    "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
]]
ADAPTIVE_MODULES = ADAPTIVE_PARAMETER_MODULES + ADAPTIVE_WIRE_MODULES + [
    "SciCert.Statistics.AdaptiveCompositionSource",
]
ADAPTIVE_METHOD_AUDITS = [
    "SciCert.Statistics.AdaptiveComposition.measurable_stoppedGood",
    "SciCert.Statistics.AdaptiveComposition.stopped_budget",
    "SciCert.Statistics.AdaptiveComposition.stopped_selected_failure_coverage",
    "SciCert.Wire.Fields.decodeBytes_sound",
    "SciCert.Statistics.AdaptiveCompositionSource.decodeBytes_sound",
    "SciCert.Statistics.AdaptiveCompositionSource.OriginalCertificate.source_meaning",
    "SciCert.Statistics.AdaptiveCompositionSource.meaning_coverage",
    "SciCert.Statistics.AdaptiveCompositionSource.OriginalCertificate.sound",
    "SciCert.Statistics.AdaptiveCompositionSource.canonical_coverage",
]
ADAPTIVE_INPUT_AUDITS = ["SciCert.AdaptiveCompositionInput." + name for name in [
    "native_valid", "source_packet", "source_request", "original_meaning", "conclusion",
]]


def render_adaptive_source_certificate(packet: bytes, request: bytes,
                                       limits: Limits | None = None) -> str:
    """Embed only primitive original bytes in the verifier-owned Lean template.

    The requested value is deliberately the bounded canonical claim. Lean must
    independently decode both documents to that value; host JSON interpretation
    and producer text are never interpolated into proof syntax.
    """
    limits = limits or Limits()
    require(type(packet) is bytes and type(request) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, 8192) and
            len(request) <= min(limits.bytes, 8192), "BYTE_LIMIT")
    packet_literal = ",".join(str(byte) for byte in packet)
    request_literal = ",".join(str(byte) for byte in request)
    return f"""import SciCert.Statistics.AdaptiveCompositionSource

set_option maxRecDepth 10000

namespace SciCert.AdaptiveCompositionInput
open SciCert.Statistics

def packetBytes : List UInt8 := [{packet_literal}]
def requestBytes : List UInt8 := [{request_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, 8192)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def requested : AdaptiveCompositionSource.Claim := ⟨1/8, 1/8, 1/4, 1/16, 7/16⟩

theorem native_valid : AdaptiveCompositionSource.Valid requested := by
  decide +kernel

theorem source_packet :
    AdaptiveCompositionSource.decodeBytes AdaptiveCompositionSource.decodePacket
      packetBytes wireLimits = some requested := by
  decide +kernel

theorem source_request :
    AdaptiveCompositionSource.decodeBytes AdaptiveCompositionSource.decodeClaim
      requestBytes wireLimits = some requested := by
  decide +kernel

def certificate : AdaptiveCompositionSource.OriginalCertificate
    packetBytes requestBytes wireLimits requested :=
  ⟨requested, source_packet, source_request, rfl, native_valid⟩

theorem original_meaning : AdaptiveCompositionSource.Meaning
    packetBytes requestBytes wireLimits requested := certificate.source_meaning

theorem conclusion : requested.coverage := certificate.sound.2

#print axioms native_valid
#print axioms source_packet
#print axioms source_request
#print axioms original_meaning
#print axioms conclusion
end SciCert.AdaptiveCompositionInput
"""


def replay_adaptive_composition(packet: Any, request: Any, installation: Any,
                                proof_source: Any = None,
                                budget: Budget | None = None) -> dict[str, Any]:
    """Freshly check the bounded canonical continuous source and request bytes.

    Host-valid but noncanonical profiles are rejected by Lean. No compiler
    failure is converted into host-only acceptance or a qualified receipt.
    """
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    require(type(packet) is bytes and type(request) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, 8192) and
            len(request) <= min(budget.limits.bytes, 8192), "BYTE_LIMIT")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-adaptive-proof-") as folder:
            return replay_adaptive_composition(
                packet, request, installation, Path(folder) / "Certificate.lean", budget)
    outcome = verify_adaptive_composition(packet, requested_claim=request, budget=budget)
    from ..core.owned_kernel import check_owned_source
    evidence = check_owned_source(
        installation, ADAPTIVE_MODULES, ADAPTIVE_METHOD_AUDITS, ADAPTIVE_INPUT_AUDITS,
        render_adaptive_source_certificate(packet, request, budget.limits),
        proof_source, budget, helpers=[Path(__file__)])
    return {
        "format": "scicert-adaptive-composition-kernel-replay/0.1",
        **evidence,
        "claim": outcome["claim"],
        "source_sha256": raw_digest(packet),
        "request_sha256": raw_digest(request),
        "native_source_sha256": outcome["native_source_sha256"],
        "native_profile": "bounded-canonical-continuous-adaptive-composition/v1",
        "selection_risk": outcome["selection_risk"],
        "prediction_risk": outcome["prediction_risk"],
        "execution_failure_risk": outcome["execution_failure_risk"],
        "terminal_risk": outcome["terminal_risk"],
        "joint_coverage_lower_bound": outcome["joint_coverage_lower_bound"],
        "kernel_json_source_correspondence_established": True,
        "kernel_separate_request_correspondence_established": True,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_bridge": "Host captures primitive packet/request bytes and supplies the owned byte-literal template. Lean independently checks strict JSON, every bounded profile field, rational text, source/request correspondence and canonical coverage.",
        "bounded_canonical_native_scope_only": True,
        "arbitrary_adaptive_identities_supported": False,
        "time_indexed_events_constant_in_fixture": True,
        "actual_study_sampling_established": False,
        "empirical_risk_established": False,
        "filtration_acquisition_correspondence_established": False,
        "producer_execution_failure_rate_established": False,
        "physical_qualification_established": False,
        "native_capacity_isolation_qualified": False,
        "production_admitted": False,
    }


@lru_cache(maxsize=1)
def contract() -> dict[str, Any]:
    return json.loads(files("scicert.spec").joinpath("statistical-procedures.json").read_text())


def _fields(value: Any, names: set[str], code: str = "STATISTICAL_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None, code)
    return value


def verify_procedure(value: Any) -> dict[str, Any]:
    value = _fields(value, {"format", "law", "procedure", "premises", "execution", "risk", "report"})
    require(value["format"] == contract()["format"], "STATISTICAL_FORMAT")
    law = _fields(value["law"], {"kind", "parameter_space", "nonempty_witness", "study_sampling"})
    require(law["kind"] == "real-valued-measurable/v1", "REAL_VALUED_LAW")
    require(type(law["parameter_space"]) is str and bool(law["parameter_space"]), "PARAMETER_SPACE")
    _digest(law["nonempty_witness"], "EMPTY_LAW_CLASS")
    require(law["study_sampling"] in ("actual", "hypothetical"), "STUDY_SAMPLING")
    procedure = _fields(value["procedure"], {"method", "source_digest", "theorem_profile"})
    require(procedure["method"] in contract()["methods"], "STATISTICAL_METHOD")
    _digest(procedure["source_digest"], "PROCEDURE_SOURCE")
    require(type(procedure["theorem_profile"]) is str and bool(procedure["theorem_profile"]), "THEOREM_PROFILE")
    premises = value["premises"]
    require(type(premises) is dict, "STATISTICAL_PREMISES")
    method = procedure["method"]
    required = {
        "bounded-real-iid/v1": {"independent_digest", "lower", "upper"},
        "filtration-sequential/v1": {"filtration_digest", "stopping_digest", "martingale_digest"},
        "declared-dependence/v1": {"dependence_digest", "mixing_bound"},
        "exchangeable-split-conformal/v1": {"exchangeable_digest", "calibration_partition", "test_partition"},
        "supported-rare-event/v1": {"support_digest", "second_moment_bound", "proposal_digest"},
        JOINT_PROCEDURE_METHOD: {"composition"},
    }[method]
    require(set(premises) == required, "STATISTICAL_PREMISES")
    for key in required:
        if key.endswith("_digest"):
            _digest(premises[key], "STATISTICAL_PREMISE")
    if method == "bounded-real-iid/v1":
        require(rational(premises["lower"]) <= rational(premises["upper"]), "BOUNDED_REAL_SUPPORT")
    if method == "declared-dependence/v1":
        require(rational(premises["mixing_bound"]) >= 0, "DEPENDENCE_BOUND")
    if method == "exchangeable-split-conformal/v1":
        calibration, test = premises["calibration_partition"], premises["test_partition"]
        require(type(calibration) is list and type(test) is list and calibration and test, "CONFORMAL_PARTITION")
        for partition in (calibration, test):
            require(all((type(item) is int and item >= 0) or (type(item) is str and bool(item))
                        for item in partition)
                    and len(set(partition)) == len(partition), "CONFORMAL_PARTITION")
        require(not set(calibration).intersection(test), "CONFORMAL_DATA_REUSE")
    if method == "supported-rare-event/v1":
        require(rational(premises["second_moment_bound"]) > 0, "IMPORTANCE_MOMENT")

    execution = _fields(value["execution"], {"stopping", "selection_family", "numerical_failure"})
    require(execution["stopping"] in ("fixed", "filtration-valid"), "OPTIONAL_STOPPING")
    if method in {"filtration-sequential/v1", JOINT_PROCEDURE_METHOD}:
        require(execution["stopping"] == "filtration-valid", "OPTIONAL_STOPPING")
    selection = execution["selection_family"]
    require(type(selection) is list and all(type(identity) is str and bool(identity) for identity in selection)
            and len(set(selection)) == len(selection), "SELECTION_FAMILY")
    require(type(execution["numerical_failure"]) is bool, "NUMERICAL_FAILURE")
    risk = _fields(value["risk"], {"statistical", "numerical", "failure", "selection", "total"})
    allocations = {name: probability(risk[name]) for name in ("statistical", "numerical", "failure", "selection")}
    total = probability(risk["total"])
    require(sum(allocations.values()) == total, "RISK_BUDGET")
    if selection:
        require(allocations["selection"] > 0, "UNBUDGETED_SELECTION")
    else:
        require(allocations["selection"] == 0, "HIDDEN_SELECTION_BUDGET")
    if execution["numerical_failure"]:
        require(allocations["failure"] > 0, "UNBUDGETED_NUMERICAL_FAILURE")

    joint = None
    if method == JOINT_PROCEDURE_METHOD:
        composition = premises["composition"]
        joint = verify_adaptive_composition(composition)
        claim = joint["claim"]
        require(procedure["source_digest"] == raw_digest(canonical(composition)),
                "JOINT_PROCEDURE_SOURCE")
        require(procedure["theorem_profile"] == ADAPTIVE_THEOREM, "JOINT_PROCEDURE_THEOREM")
        require(law["parameter_space"] == claim["law"]["measurable_space"]
                and law["study_sampling"] == claim["law"]["study_sampling"],
                "JOINT_LAW_CONTEXT")
        require(selection == claim["selector"]["family"], "JOINT_SELECTION_CONTEXT")
        require(execution["numerical_failure"], "JOINT_FAILURE_CONTEXT")
        expected = {
            "statistical": rational(joint["prediction_risk"]),
            "numerical": Fraction(0),
            "failure": rational(joint["execution_failure_risk"]),
            "selection": rational(joint["selection_risk"]),
        }
        require(allocations == expected, "JOINT_RISK_CHANNEL")
        require(rational(joint["joint_coverage_lower_bound"]) == 1 - total,
                "JOINT_COVERAGE_BINDING")

    report = _fields(value["report"], {"lower", "upper", "realized_target_membership"})
    require(rational(report["lower"]) <= rational(report["upper"]), "REPORT_INTERVAL")
    require(report["realized_target_membership"] is None, "REALIZED_TARGET_OVERCLAIM")
    return {
        "status": "OPEN",
        "contract_shape_checked": True,
        "coverage_scope": ("MODEL_CONDITIONAL_JOINT_COVERAGE_NATIVE_REPLAY_REQUIRED"
                           if joint is not None else "NOT_ESTABLISHED"),
        "open_obligations": ([
            "Replay the exact adaptive source/request through the owned native profile.",
            "Resolve the measurable law, stopping, selection, prediction and execution-failure premises; model-conditional coverage does not establish empirical risk.",
        ] if joint is not None else [
            "Resolve and prove the law/procedure premises and derive the claimed bound; digest syntax and risk arithmetic alone do not establish coverage."
        ]),
        "study_sampling": law["study_sampling"],
        "risk_total": total,
        "joint_coverage_lower_bound": (None if joint is None else
                                       joint["joint_coverage_lower_bound"]),
        "composition_source_sha256": None if joint is None else joint["source_sha256"],
        "realized_target_membership": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        **({
            "resolution": joint["resolution"],
            "kernel_checked": False,
            "independence_assumed": False,
            "empirical_risk_established": False,
        } if joint is not None else {}),
    }
