"""Original-byte native replay for bounded two-world historical identification.

Lean independently decodes the complete serialized certificate, including either
the nested base two-history or continuous two-history/four-component historical-UQ
certificate. It recomputes chronology, baseline enclosures, held-out compatibility,
identification retention, target and mechanism semantics; the continuous branch
also recomputes all component moments, retention and model-conditional coverage.
No host-success fallback is used.
"""
from __future__ import annotations

from fractions import Fraction
from importlib.resources import files
import json
from pathlib import Path
import tempfile
from typing import Any, Mapping

from .budget import Budget, Limits
from .codec import ingress, raw_digest
from .errors import require
from .lean_bridge import LeanInstallation
from .historical_uq_kernel import (
    BASE_NATIVE_PROFILE, HISTORICAL_UQ_BASE_METHOD_AUDITS, HISTORICAL_UQ_METHOD_AUDITS,
    HISTORICAL_UQ_MODULES, HISTORICAL_UQ_POINTWISE_MODULE, NATIVE_PROFILE as CONTINUOUS_UQ_NATIVE_PROFILE,
    native_base_result, native_continuous_result, render_base_replay_result,
    render_continuous_replay_result,
)
from .owned_library import ordered_imports
from ..evidence.historical_identification import verify_historical_identification
from ..evidence.historical_uq import verify_historical_uq
from ..numerics.rational import format_q, rational


PACKAGE = Path(str(files("scicert"))).resolve()
NATIVE_PROFILE = "bounded-two-world-climate-preservation-identification/v1"
TRANSPORTED_NATIVE_PROFILE = "bounded-public-nonidentity-target-transport-identification/v1"
NESTED_REPLAY_BOUNDARY = "native-original-byte-base-two-history-historical-uq/v1"
CONTINUOUS_NESTED_REPLAY_BOUNDARY = (
    "native-original-byte-continuous-two-history-four-component-historical-uq/v1")
TRANSPORT_REPLAY_BOUNDARY = "native-original-byte-public-target-set-transport-identification/v1"
_BYTE_LIMIT = 16384
_IDENTIFICATION_SOURCE = "SciCert.Historical.IdentificationSource"
_TRANSPORT_SOURCE = "SciCert.Historical.IdentificationTransportSource"
HISTORICAL_IDENTIFICATION_MODULES = HISTORICAL_UQ_MODULES + [
    _IDENTIFICATION_SOURCE,
]
HISTORICAL_IDENTIFICATION_TRANSPORT_MODULES = HISTORICAL_IDENTIFICATION_MODULES + [
    "SciCert.Transport.Target",
    _TRANSPORT_SOURCE,
]
HISTORICAL_IDENTIFICATION_METHOD_AUDITS = list(dict.fromkeys(
    HISTORICAL_UQ_BASE_METHOD_AUDITS + HISTORICAL_UQ_METHOD_AUDITS + [
        "SciCert.Historical.IdentificationSource.decodeBytes_sound",
        "SciCert.Historical.IdentificationSource.decodeReplay_sound",
        "SciCert.Historical.IdentificationSource.OriginalCertificate.source_meaning",
        "SciCert.Historical.IdentificationSource.OriginalCertificate.sound",
    ]))
HISTORICAL_IDENTIFICATION_TRANSPORT_METHOD_AUDITS = (
    HISTORICAL_IDENTIFICATION_METHOD_AUDITS + [
        "SciCert.TargetTransport.transport_membership",
        "SciCert.TargetTransport.affine_error_bound",
        "SciCert.TargetTransport.transported_error_bound",
        "SciCert.TargetTransport.transported_composition",
        "SciCert.TargetTransport.transported_finite_membership",
        "SciCert.TargetTransport.transported_finite_list_membership",
        "SciCert.Historical.IdentificationTransportSource.decodeBytes_sound",
        "SciCert.Historical.IdentificationTransportSource.OriginalCertificate.source_meaning",
        "SciCert.Historical.IdentificationTransportSource.OriginalCertificate.sound",
    ])
HISTORICAL_IDENTIFICATION_INPUT_AUDITS = [
    "SciCert.HistoricalIdentificationInput." + name for name in [
        "source_packet", "native_result", "original_meaning", "conclusion",
    ]
]
_NESTED_POINTWISE_METHOD_AUDIT = HISTORICAL_UQ_POINTWISE_MODULE + ".original_nested_event_meaning"
_NESTED_POINTWISE_INPUT_AUDIT = "SciCert.HistoricalIdentificationInput.nested_pointwise_event_integral"


def _packet_prefix(packet: bytes, limits: Limits, *, transported: bool = False, pointwise: bool = False) -> str:
    packet_literal = ",".join(str(byte) for byte in packet)
    module = _TRANSPORT_SOURCE if transported else _IDENTIFICATION_SOURCE
    transport_open = ("open SciCert.Historical.IdentificationTransportSource\n"
                      if transported else "")
    pointwise_import = f"import {HISTORICAL_UQ_POINTWISE_MODULE}\n" if pointwise else ""
    return f"""import {module}
{pointwise_import}
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace SciCert.HistoricalIdentificationInput
open SciCert.Historical.IdentificationSource
{transport_open}
def packetBytes : List UInt8 := [{packet_literal}]
def wireLimits : SciCert.Wire.Limits :=
  ⟨{min(limits.bytes, _BYTE_LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
"""


def _lean_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=True)


def _lean_rational(value: Any) -> str:
    number = value if type(value) is Fraction else rational(value, 4096)
    return f"(({number.numerator} : ℚ) / {number.denominator})"


def _lean_interval(value: Any) -> str:
    return f"⟨{_lean_rational(value['lower'])}, {_lean_rational(value['upper'])}⟩"


def _lean_strings(values: list[str]) -> str:
    return "[" + ", ".join(_lean_string(value) for value in values) + "]"


def _lean_bool(value: bool) -> str:
    return "true" if value else "false"


def _nested_is_continuous(document: Any) -> bool:
    return document["historical_uq"].get("continuous_reference") is not None


def _nested_profile(document: Any) -> str:
    return CONTINUOUS_UQ_NATIVE_PROFILE if _nested_is_continuous(document) else BASE_NATIVE_PROFILE


def _nested_boundary(document: Any) -> str:
    return (CONTINUOUS_NESTED_REPLAY_BOUNDARY if _nested_is_continuous(document)
            else NESTED_REPLAY_BOUNDARY)


def _render_nested_result(host: Any) -> str:
    if host["continuous_reference"] is None:
        return f"NestedReplayResult.base {render_base_replay_result(host)}"
    return f"NestedReplayResult.continuous {render_continuous_replay_result(host)}"


def _project_nested_result(host: Any) -> dict[str, Any]:
    if host["continuous_reference"] is None:
        return native_base_result(host)
    return native_continuous_result(host)


def _is_transported(document: Any) -> bool:
    return "target_transport" in document


def _transport_proof_attachments(
        document: Any, attachments: Mapping[str, bytes] | None) -> dict[str, bytes]:
    require(isinstance(attachments, Mapping), "IDENTIFICATION_TRANSPORT_ATTACHMENTS_REQUIRED")
    transport = document["target_transport"]
    keys = {
        "sourceSetBytes": transport["source_target_set"],
        "destinationSetBytes": transport["destination_target_set"],
        "modelEvidenceBytes": transport["correspondence"]["model"]["evidence"],
        "regimeEvidenceBytes": transport["correspondence"]["regime"]["evidence"],
        "instrumentEvidenceBytes": transport["correspondence"]["instrument"]["evidence"],
    }
    result = {}
    for name, digest in keys.items():
        raw = attachments.get(digest)
        require(type(raw) is bytes and raw_digest(raw) == digest,
                "IDENTIFICATION_TRANSPORT_ATTACHMENT_BINDING")
        result[name] = raw
    return result


def _lean_rationals(values: list[Any]) -> str:
    return "[" + ", ".join(_lean_rational(value) for value in values) + "]"


def _render_transport_result(transport: Any) -> str:
    contexts = []
    for coordinate, name in (("conductivity", "model"), ("forcing", "regime"),
                             ("gain", "instrument")):
        item = transport["context_maps"][name]
        require(item["kind"] == "affine", "NATIVE_PROFILE_UNSUPPORTED")
        contexts.append(
            f"⟨{_lean_string(coordinate)}, {_lean_rational(item['scale'])}, "
            f"{_lean_rational(item['offset'])}, {_lean_string(item['evidence'])}⟩")
    common = [
        f"⟨{_lean_string(check['program_digest'])}, {_lean_string(check['request_digest'])}, "
        f"{_lean_string(check['model_root'])}⟩"
        for check in transport["common_checks"]
    ]
    require(len(common) == 2 and all(
        check["kernel_checked"] and check["resolution"] == "NATIVE_SOURCE_CONFIRMED"
        for check in transport["common_checks"]), "IDENTIFICATION_TRANSPORT_NATIVE_REQUIRED")
    return f"""⟨{_lean_string(transport['source_model_root'])},
  {_lean_string(transport['destination_model_root'])},
  {_lean_string(transport['source_target_set_root'])},
  {_lean_string(transport['destination_target_set_root'])},
  {_lean_rationals(transport['source_values'])},
  {_lean_rationals(transport['destination_values'])},
  {_lean_rationals(transport['destination_member_values'])},
  {_lean_rational(transport['destination_estimate'])},
  {_lean_rational(transport['correspondence_error'])},
  {_lean_rational(transport['destination_error_bound'])},
  {_lean_string(transport['identified_mode'])}, {_lean_string(transport['authority'])},
  {_lean_rational(transport['failure_budget'])},
  [{', '.join(contexts)}], [{', '.join(common)}]⟩"""


def _expected_transported_result(document: Any, host: Any) -> str:
    return (f"⟨{_expected_result(document, host)},\n"
            f"{_render_transport_result(host['target_transport'])}⟩")


def _profile_check(document: Any) -> None:
    historical = document["historical_uq"]
    transported = _is_transported(document)
    require(("continuous_reference" in historical) == ("continuous_claim" in historical) and
            document["model"]["target"]["display_unit"] == "centi-index" and
            [world["world_id"] for world in document["worlds"]] ==
            ["climate-forcing", "preservation-shift"] and
            [observation["observation_id"] for observation in document["discriminating_observations"]] ==
            ["independent-common-temperature", "independent-biological-marker"] and
            [history["history_id"] for history in historical["histories"]] ==
            ["gradual-uplift", "rapid-uplift"], "NATIVE_PROFILE_UNSUPPORTED")
    if transported:
        require(document["target_transport"].get("format") ==
                    "scicert-public-affine-target-set-transport/0.1" and
                document["model"]["target"].get("dimension") == [0] * 7,
                "NATIVE_PROFILE_UNSUPPORTED")
    else:
        require("target_transport" not in document, "NATIVE_PROFILE_UNSUPPORTED")


def _expected_result(document: Any, host: Any) -> str:
    _profile_check(document)
    historical = document["historical_uq"]
    baseline_sources = [
        historical["inverse_observation"]["source_digest"],
        historical["held_out"]["source_digest"],
        historical["chronology"]["withheld"]["observation_digest"],
    ]
    host_observations = {
        observation["observation_id"]: observation
        for observation in host["discriminating_observations"]
    }
    observations = []
    for raw in document["discriminating_observations"]:
        observation = host_observations[raw["observation_id"]]
        observations.append(
            "⟨" + ", ".join([
                _lean_string(observation["observation_id"]),
                _lean_string(observation["source_digest"]),
                _lean_string(observation["exclusion_assumption_digest"]),
                _lean_interval(observation["observed_interval"]),
            ]) + "⟩"
        )
    worlds = []
    for world in host["worlds"]:
        checks = {check["observation_id"]: check for check in world["constraint_checks"]}
        worlds.append(
            "⟨" + ", ".join([
                _lean_string(world["world_id"]), _lean_rational(world["target_value"]),
                _lean_bool(world["baseline_compatible"]),
                _lean_bool(checks["independent-common-temperature"]["compatible"]),
                _lean_bool(checks["independent-biological-marker"]["compatible"]),
                _lean_strings(world["excluded_by"]), _lean_bool(world["retained"]),
            ]) + "⟩"
        )
    enclosure = host["identified_target_enclosure"]
    rendered_enclosure = "none" if enclosure is None else f"some {_lean_interval(enclosure)}"
    mechanism = {
        "empty-world-class": ".emptyWorldClass",
        "model-conditional-mechanism/v1": ".modelConditional",
        "abstain": ".abstain",
    }[host["mechanism_selection"]]
    target = {
        "empty-world-class": ".emptyWorldClass",
        "point-model-conditional/v1": ".pointModelConditional",
        "set-model-conditional/v1": ".setModelConditional",
    }[host["target_identification"]]
    claim = (
        f"⟨{_lean_strings(host['baseline_compatible_worlds'])}, "
        f"{_lean_strings(host['retained_worlds'])}, {rendered_enclosure}, "
        f"{mechanism}, {target}⟩"
    )
    resolution = (".sourcePremisesRequired" if host["resolution"] == "SOURCE_PREMISES_REQUIRED"
                  else ".worldClassEmpty")
    nested = _render_nested_result(verify_historical_uq(historical))
    return f"""  ⟨{_lean_rational(host['target']['unit_scale'])}, {_lean_rational(host['target']['unit_offset'])},
    {_lean_strings(baseline_sources)},
    [{', '.join(observations)}],
    [{', '.join(worlds)}],
    {claim}, {resolution}, {nested}⟩"""


def _transported_certificate(
        packet: bytes, limits: Limits, document: Any, host: Any,
        attachments: Mapping[str, bytes] | None) -> str:
    proof_attachments = _transport_proof_attachments(document, attachments)
    declarations = "\n".join(
        f"def {name} : List UInt8 := [{','.join(str(byte) for byte in raw)}]"
        for name, raw in proof_attachments.items())
    decoder = ("SciCert.Historical.IdentificationTransportSource.decodeBytes packetBytes "
               "sourceSetBytes destinationSetBytes modelEvidenceBytes regimeEvidenceBytes "
               "instrumentEvidenceBytes wireLimits")
    meaning = ("SciCert.Historical.IdentificationTransportSource.Meaning packetBytes "
               "sourceSetBytes destinationSetBytes modelEvidenceBytes regimeEvidenceBytes "
               "instrumentEvidenceBytes wireLimits expected")
    continuous = _nested_is_continuous(document)
    pointwise_proof = _nested_pointwise_proof("expected.base") if continuous else ""
    return _packet_prefix(packet, limits, transported=True, pointwise=continuous) + f"""
{declarations}

def expected : TransportedReplayResult :=
{_expected_transported_result(document, host)}

theorem native_result : {decoder} = some expected := by
  decide +kernel

theorem source_packet : ({decoder}).isSome = true := by
  rw [native_result]
  rfl

def certificate : SciCert.Historical.IdentificationTransportSource.OriginalCertificate
    packetBytes sourceSetBytes destinationSetBytes modelEvidenceBytes regimeEvidenceBytes
    instrumentEvidenceBytes wireLimits expected := ⟨expected, native_result, rfl⟩

theorem original_meaning : {meaning} := certificate.source_meaning

theorem conclusion : {meaning} := certificate.sound
{pointwise_proof}
#print axioms source_packet
#print axioms native_result
#print axioms original_meaning
#print axioms conclusion
end SciCert.HistoricalIdentificationInput
"""


def _nested_pointwise_proof(identification_result: str) -> str:
    return f"""
def publishedNestedCoverage : ℚ :=
  match {identification_result}.nestedHistoricalUq with
  | .continuous result => result.pointwiseCoverage
  | .base _ => 0

theorem nested_pointwise_event_integral :
    SciCert.UQ.HistoricalUQPointwise.NestedEventMeaning packetBytes wireLimits publishedNestedCoverage := by
  apply SciCert.UQ.HistoricalUQPointwise.original_nested_event_meaning
  decide +kernel

#print axioms nested_pointwise_event_integral
"""


def render_historical_identification_certificate(
        packet: bytes, limits: Limits | None = None, *,
        attachments: Mapping[str, bytes] | None = None,
        proof_backend: Any = None, budget: Budget | None = None, host: Any = None) -> str:
    """Embed original bytes and a host-expected result for native reconstruction."""
    limits = limits or Limits()
    budget = budget or Budget(limits)
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    document = ingress(packet, limits)
    _profile_check(document)
    if host is None:
        host = verify_historical_identification(
            document, attachments=attachments, proof_backend=proof_backend, budget=budget)
    if _is_transported(document):
        return _transported_certificate(packet, limits, document, host, attachments)
    continuous = _nested_is_continuous(document)
    pointwise_proof = _nested_pointwise_proof("expected") if continuous else ""
    return _packet_prefix(packet, limits, pointwise=continuous) + f"""
def expected : ReplayResult :=
{_expected_result(document, host)}

theorem source_packet :
    (decodeBytes decodeValidPacket packetBytes wireLimits).isSome = true := by
  decide +kernel

theorem native_result : decodeBytes decodeReplay packetBytes wireLimits = some expected := by
  decide +kernel

def certificate : OriginalCertificate packetBytes wireLimits expected :=
  ⟨expected, native_result, rfl⟩

theorem original_meaning : Meaning packetBytes wireLimits expected :=
  certificate.source_meaning

theorem conclusion : Meaning packetBytes wireLimits expected := certificate.sound
{pointwise_proof}
#print axioms source_packet
#print axioms native_result
#print axioms original_meaning
#print axioms conclusion
end SciCert.HistoricalIdentificationInput
"""


def render_historical_identification_rejection_certificate(
        packet: bytes, limits: Limits | None = None, *,
        attachments: Mapping[str, bytes] | None = None) -> str:
    """Prove native semantic rejection of an invalid bounded-profile packet."""
    limits = limits or Limits()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    document = ingress(packet, limits)
    if _is_transported(document):
        proof_attachments = _transport_proof_attachments(document, attachments)
        declarations = "\n".join(
            f"def {name} : List UInt8 := [{','.join(str(byte) for byte in raw)}]"
            for name, raw in proof_attachments.items())
        decoder = ("SciCert.Historical.IdentificationTransportSource.decodeBytes packetBytes "
                   "sourceSetBytes destinationSetBytes modelEvidenceBytes regimeEvidenceBytes "
                   "instrumentEvidenceBytes wireLimits")
        return _packet_prefix(packet, limits, transported=True) + f"""
{declarations}

theorem source_rejected : {decoder} = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.HistoricalIdentificationInput
"""
    return _packet_prefix(packet, limits) + """
theorem source_rejected : decodeBytes decodeValidPacket packetBytes wireLimits = none := by
  decide +kernel

#print axioms source_rejected
end SciCert.HistoricalIdentificationInput
"""


def _native_result(document: Any, host: Any) -> dict[str, Any]:
    historical = document["historical_uq"]
    observations = []
    host_observations = {
        observation["observation_id"]: observation
        for observation in host["discriminating_observations"]
    }
    for raw in document["discriminating_observations"]:
        observation = host_observations[raw["observation_id"]]
        observations.append({
            "observation_id": observation["observation_id"],
            "source_digest": observation["source_digest"],
            "exclusion_assumption_digest": observation["exclusion_assumption_digest"],
            "observed_interval": {
                key: format_q(observation["observed_interval"][key]) for key in ("lower", "upper")
            },
        })
    worlds = []
    for world in host["worlds"]:
        checks = {check["observation_id"]: check for check in world["constraint_checks"]}
        worlds.append({
            "world_id": world["world_id"], "target_value": format_q(world["target_value"]),
            "baseline_compatible": world["baseline_compatible"],
            "temperature_compatible": checks["independent-common-temperature"]["compatible"],
            "biological_compatible": checks["independent-biological-marker"]["compatible"],
            "excluded_by": world["excluded_by"], "retained": world["retained"],
        })
    enclosure = host["identified_target_enclosure"]
    result = {
        "unit_scale": format_q(host["target"]["unit_scale"]),
        "unit_offset": format_q(host["target"]["unit_offset"]),
        "baseline_evidence_source_digests": [
            historical["inverse_observation"]["source_digest"],
            historical["held_out"]["source_digest"],
            historical["chronology"]["withheld"]["observation_digest"],
        ],
        "discriminating_observations": observations,
        "worlds": worlds,
        "claim": {
            "baseline_compatible_worlds": host["baseline_compatible_worlds"],
            "retained_worlds": host["retained_worlds"],
            "identified_target_enclosure": None if enclosure is None else {
                key: format_q(enclosure[key]) for key in ("lower", "upper")
            },
            "mechanism_selection": host["mechanism_selection"],
            "target_identification": host["target_identification"],
        },
        "resolution": host["resolution"],
        "nested_historical_uq": _project_nested_result(verify_historical_uq(historical)),
    }
    if _is_transported(document):
        result["target_transport"] = host["target_transport"]
    return result


def replay_historical_identification(
        packet: Any, installation: Any, proof_source: Any = None,
        budget: Budget | None = None, *,
        attachments: Mapping[str, bytes] | None = None, host: Any = None) -> dict[str, Any]:
    """Freshly decode and recompute one bounded certificate without fallback."""
    budget = budget or Budget()
    require(type(packet) is bytes, "BYTE_INPUT_REQUIRED")
    require(len(packet) <= min(budget.limits.bytes, _BYTE_LIMIT), "BYTE_LIMIT")
    document = ingress(packet, budget.limits)
    _profile_check(document)
    transported = _is_transported(document)
    if transported:
        from ..frontend.model_graph import ModelGraphBackend
        require(isinstance(installation, ModelGraphBackend), "UNSUPPORTED_LEAN_BACKEND")
        native_installation = installation.installation
        common_backend = installation
    else:
        require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
        native_installation = installation
        common_backend = None
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-historical-identification-proof-") as folder:
            return replay_historical_identification(
                packet, installation, Path(folder) / "Certificate.lean", budget,
                attachments=attachments, host=host)

    # Host success is only a preliminary contract check and expected-value source.
    # Owned Lean and common model-graph results independently match the original bytes.
    if host is None:
        host = verify_historical_identification(
            document, attachments=attachments, proof_backend=common_backend, budget=budget)
    continuous = _nested_is_continuous(document)
    modules = (HISTORICAL_IDENTIFICATION_TRANSPORT_MODULES if transported
               else HISTORICAL_IDENTIFICATION_MODULES)
    methods = (HISTORICAL_IDENTIFICATION_TRANSPORT_METHOD_AUDITS if transported
               else HISTORICAL_IDENTIFICATION_METHOD_AUDITS)
    input_audits = HISTORICAL_IDENTIFICATION_INPUT_AUDITS
    if continuous:
        root = _TRANSPORT_SOURCE if transported else _IDENTIFICATION_SOURCE
        modules = ordered_imports(
            native_installation, [HISTORICAL_UQ_POINTWISE_MODULE, root], budget,
        )
        methods = [*methods, _NESTED_POINTWISE_METHOD_AUDIT]
        input_audits = [*input_audits, _NESTED_POINTWISE_INPUT_AUDIT]
    helpers = [
        Path(__file__), PACKAGE / "core/historical_uq_kernel.py",
        PACKAGE / "core/scientific_transport.py",
        PACKAGE / "evidence/historical_identification.py",
        PACKAGE / "evidence/historical_uq.py",
        PACKAGE / "evidence/chronology_inference.py",
    ]
    if transported:
        helpers.append(PACKAGE / "frontend/model_graph.py")
    from .owned_kernel import check_owned_source
    evidence = check_owned_source(
        native_installation, modules, methods, input_audits,
        render_historical_identification_certificate(
            packet, budget.limits, attachments=attachments, proof_backend=common_backend,
            budget=budget, host=host),
        proof_source, budget, helpers=helpers)
    attachment_bindings = {}
    if transported:
        proof_attachments = _transport_proof_attachments(document, attachments)
        required = {raw_digest(raw) for raw in proof_attachments.values()}
        required |= {
            check[key]
            for check in host["target_transport"]["common_checks"]
            for key in ("program_digest", "request_digest")
        }
        for digest in sorted(required):
            raw = attachments.get(digest)
            require(type(raw) is bytes and raw_digest(raw) == digest,
                    "IDENTIFICATION_TRANSPORT_ATTACHMENT_BINDING")
            attachment_bindings[digest] = raw_digest(raw)
    return {
        "format": "scicert-historical-identification-kernel-replay/0.1",
        **evidence,
        "source_sha256": raw_digest(packet),
        "native_profile": TRANSPORTED_NATIVE_PROFILE if transported else NATIVE_PROFILE,
        "native_profile_replay_established": True,
        "status": host["status"],
        "resolution": host["resolution"],
        "native_result": _native_result(document, host),
        "kernel_json_source_correspondence_established": True,
        "kernel_unit_scale_offset_interval_replay_established": True,
        "kernel_baseline_overlap_from_declared_nested_enclosures_replay_established": False,
        "kernel_baseline_overlap_from_native_nested_enclosures_replay_established": True,
        "kernel_discriminating_observation_overlap_exclusion_replay_established": True,
        "kernel_retained_world_set_replay_established": True,
        "kernel_target_enclosure_replay_established": True,
        "kernel_singleton_mechanism_and_abstention_replay_established": True,
        "kernel_observation_source_assumption_identity_replay_established": True,
        "kernel_baseline_evidence_reuse_rejection_established": True,
        "kernel_historical_uq_native_replay_established": True,
        "nested_historical_uq_native_profile": _nested_profile(document),
        "nested_historical_uq_replay_boundary": _nested_boundary(document),
        "nested_chronology_native_replay_established": True,
        "nested_base_inverse_prediction_enclosure_native_replay_established": True,
        "nested_held_out_compatibility_native_replay_established": True,
        "nested_continuous_historical_uq_native_replay_established": continuous,
        "nested_continuous_component_retention_native_replay_established": continuous,
        "nested_continuous_inverse_prediction_enclosure_native_replay_established": continuous,
        "nested_continuous_held_out_native_replay_established": continuous,
        "nested_continuous_component_coverage_native_replay_established": continuous,
        "nested_continuous_pointwise_coverage_native_replay_established": continuous,
        "target_transport_supported": transported,
        "target_transport_replay_boundary": TRANSPORT_REPLAY_BOUNDARY if transported else None,
        "native_target_transport_replay_established": transported,
        "native_affine_context_and_output_maps_replay_established": transported,
        "native_source_destination_membership_replay_established": transported,
        "native_transport_model_roots_dimensions_replay_established": transported,
        "native_transport_error_propagation_replay_established": transported,
        "native_transport_authority_failure_budget_replay_established": transported,
        "native_public_program_request_replay_established": transported,
        "transport_attachment_sha256": attachment_bindings,
        "transport_attachment_identity_in_host_tcb": transported,
        "transport_membership_warrants_proved": False,
        "empirical_correspondence_established": False,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
        "host_fallback_used": False,
        "digest_only_acceptance": False,
        "bounded_native_scope_only": True,
        "world_count_limit": 2,
        "discriminating_observation_count_limit": 2,
        "arbitrary_world_or_observation_identities_supported": False,
        "model_conditional_only": True,
        "frequentist_or_empirical_coverage_established": False,
        "continuous_posterior_coverage_established": False,
        "complete_world_class_coverage_established": False,
        "actual_acquisition_independence_established": False,
        "actual_study_sampling_established": False,
        "causation_established": False,
        "empirical_adequacy_established": False,
        "physical_or_production_qualification_established": False,
        "physical_qualification_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }
