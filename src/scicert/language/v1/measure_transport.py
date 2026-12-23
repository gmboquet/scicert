"""Source-declared finite-box affine measure transport.

This adapter lowers only the existing strict ``forward/v2`` profile.  It binds
that profile to exact source model, law, support and target declarations, checks
SI dimensions, and executes the ordinary original-byte UQ verifier.  The source
law remains an explicit, unqualified declaration: no empirical prior validity,
nonlinear transport, acquisition validity, or scientific qualification is
inferred.
"""
from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
from typing import Any, Mapping

from scicert.core.codec import canonical, ingress, raw_digest
from scicert.core.errors import require
from scicert.core.scientific_types import Declaration, model_target_identity
from scicert.core.types import unit_type
from scicert.evidence.uq_certificates import (
    ARTIFACT_FORMAT,
    CHANNEL_NAMES,
    REQUEST_FORMAT as UQ_REQUEST_FORMAT,
    TRANSPORT_DIGEST,
    TRANSPORT_MODULE,
    replay_uq_forward_source,
    verify_uq_source,
)
from scicert.numerics.rational import format_q, rational


FORMAT = "scicert-language-affine-measure-transport/1"
REQUEST_FORMAT = "scicert-language-affine-measure-transport-request/1"
RESULT_FORMAT = "scicert-language-affine-measure-transport-result/1"
_SOURCE_FIELDS = {
    "format", "model", "law", "support", "target", "slope", "intercept",
    "slope_unit", "computed_enclosure", "channels", "confidence",
}
_REQUEST_FIELDS = {
    "format", "language_source", "source", "mode", "model", "law", "support",
    "target", "end_to_end_upper", "total_risk_upper", "required_channels",
}
_MODEL_PREMISES = [
    "probability-law-on-declared-compact-support",
    "measurable-affine-output-on-declared-support",
]


def _fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _declaration(declarations: Mapping[str, Declaration], identifier: Any,
                 kind: str, code: str) -> Declaration:
    require(type(identifier) is str, code)
    declaration = declarations.get(identifier)
    require(type(declaration) is Declaration and declaration.kind == kind, code)
    return declaration


def _identity(declaration: Declaration) -> dict[str, str]:
    return {
        "id": declaration.identifier,
        "denotation": declaration.denotation_digest,
        "source": declaration.source_digest,
    }


def _artifact(kind: str, projection: dict[str, Any],
              assumptions: list[str]) -> dict[str, Any]:
    return {
        "format": ARTIFACT_FORMAT,
        "kind": kind,
        "origin": "synthetic-fixture",
        "assumptions": assumptions,
        "qualification": "NOT_QUALIFIED",
        "projection": projection,
    }


def _channels(value: Any) -> dict[str, dict[str, Any]]:
    require(type(value) is dict and set(value) == CHANNEL_NAMES,
            "MEASURE_TRANSPORT_CHANNELS")
    result = {}
    for name in sorted(CHANNEL_NAMES):
        channel = _fields(value[name], {"bound", "basis"}, "MEASURE_TRANSPORT_CHANNELS")
        require(type(channel["basis"]) is str and bool(channel["basis"]),
                "MEASURE_TRANSPORT_CHANNELS")
        if channel["bound"] is not None:
            require(rational(channel["bound"]) >= 0, "MEASURE_TRANSPORT_CHANNEL_BOUND")
        result[name] = deepcopy(channel)
    return result


def _confidence(value: Any) -> dict[str, str]:
    confidence = _fields(value, {
        "statistical_risk", "numerical_failure_risk", "total_risk",
    }, "MEASURE_TRANSPORT_CONFIDENCE")
    return {key: format_q(rational(item)) for key, item in confidence.items()}


def _stable_native(value: Any) -> Any:
    """Drop timing and cache-origin labels from deterministic replay evidence."""
    volatile = {
        "elapsed_seconds", "compilation_origin", "freshly_compiled",
        "fresh_compilations",
    }
    if type(value) is dict:
        stable = {key: _stable_native(item) for key, item in value.items()
                  if key not in volatile}
        library = stable.get("owned_library")
        if type(library) is dict:
            library.pop("origin", None)
        return stable
    if type(value) is list:
        return [_stable_native(item) for item in value]
    require(value is None or type(value) in (bool, int, str, Fraction),
            "MEASURE_TRANSPORT_NATIVE_BINDING")
    return value


def lower(value: Any, declarations: Mapping[str, Declaration]) -> dict[str, Any]:
    """Bind source arguments to declarations and derive a forward/v2 candidate.

    No certificate bytes, theorem choice, certified enclosure, law artifact, or
    pushforward artifact are accepted from the caller.  Those are derived here
    and subsequently checked by the existing verifier.
    """
    source = _fields(value, _SOURCE_FIELDS, "MEASURE_TRANSPORT_SOURCE_FIELDS")
    require(source["format"] == FORMAT, "MEASURE_TRANSPORT_SOURCE_FORMAT")
    model = _declaration(declarations, source["model"], "model",
                         "MEASURE_TRANSPORT_MODEL")
    law = _declaration(declarations, source["law"], "law", "MEASURE_TRANSPORT_LAW")
    support = _declaration(declarations, source["support"], "domain",
                           "MEASURE_TRANSPORT_SUPPORT")
    target = _declaration(declarations, source["target"], "target",
                          "MEASURE_TRANSPORT_TARGET")

    require(model.payload["law"] == law.identifier, "MEASURE_TRANSPORT_MODEL_LAW")
    space = _declaration(declarations, model.payload["space"], "space",
                         "MEASURE_TRANSPORT_MODEL_SPACE")
    require(space.payload["extent"] == 1 and space.payload["domain"] == support.identifier and
            law.payload["parameter_space"] == law.payload["sample_space"] == space.identifier,
            "MEASURE_TRANSPORT_SUPPORT")
    require(target.payload["model"] == model.identifier, "MEASURE_TRANSPORT_TARGET_MODEL")
    require(set(support.payload["extent"]) == {"x"} and support.payload["time"] is False,
            "MEASURE_TRANSPORT_SUPPORT")
    require(law.payload["family"] in {"continuous-nonfinite/v1", "general-nonfinite/v1"},
            "MEASURE_TRANSPORT_LAW")

    input_unit = unit_type(space.payload["unit"])
    output_unit = unit_type(target.payload["output_unit"])
    slope_unit = unit_type(source["slope_unit"])
    require(tuple(a + b for a, b in zip(input_unit, slope_unit, strict=True)) == output_unit,
            "MEASURE_TRANSPORT_SLOPE_UNIT")
    slope = format_q(rational(source["slope"]))
    intercept = format_q(rational(source["intercept"]))
    bounds = support.payload["extent"]["x"]
    domain = {
        "kind": "compact-real-interval/v1",
        "lower": format_q(rational(bounds["lower"])),
        "upper": format_q(rational(bounds["upper"])),
    }
    computed = _fields(source["computed_enclosure"], {"lower", "upper"},
                       "MEASURE_TRANSPORT_ENCLOSURE")
    computed = {key: format_q(rational(computed[key])) for key in ("lower", "upper")}
    require(rational(computed["lower"]) <= rational(computed["upper"]),
            "MEASURE_TRANSPORT_ENCLOSURE")
    channels = _channels(source["channels"])
    confidence = _confidence(source["confidence"])
    total = sum((Fraction(0) if channels[name]["bound"] is None else
                 rational(channels[name]["bound"]) for name in sorted(CHANNEL_NAMES)),
                start=Fraction(0))
    certified = {
        "lower": format_q(rational(computed["lower"]) - total),
        "upper": format_q(rational(computed["upper"]) + total),
    }

    target_identity = model_target_identity(target)
    law_projection = {"family": law.payload["family"], "model_premises": _MODEL_PREMISES}
    law_artifact = _artifact("input-law/v2", law_projection, [
        "source-law-is-an-explicit-unqualified-probability-declaration",
        "model=" + model.denotation_digest,
        "law=" + law.denotation_digest,
        "support=" + support.denotation_digest,
    ])
    law_raw = canonical(law_artifact)
    law_digest = raw_digest(law_raw)
    exact_output = {"slope": slope, "intercept": intercept}
    push_artifact = _artifact("pushforward/v2", {
        "law_digest": law_digest,
        "domain": domain,
        "exact_output": exact_output,
        "computed_enclosure": computed,
    }, [
        "affine-output-and-computed-enclosure-are-source-declarations",
        "target=" + target_identity,
    ])
    push_raw = canonical(push_artifact)
    packet = {
        "format": "scicert-uq-certificate/0.1",
        "mode": "forward/v2",
        "law": {
            "family": law.payload["family"],
            "source_digest": law_digest,
            "model_premises": list(_MODEL_PREMISES),
        },
        "channels": channels,
        "confidence": confidence,
        "profile": {
            "proof": {
                "module": TRANSPORT_MODULE,
                "theorem": "forward_affine_pushforward_enclosure",
                "source_digest": TRANSPORT_DIGEST,
            },
            "kind": "enclosure",
            "domain": domain,
            "exact_output": exact_output,
            "computed_enclosure": computed,
            "certified_enclosure": certified,
            "pushforward_digest": raw_digest(push_raw),
        },
    }
    return {
        "format": FORMAT,
        "model": _identity(model),
        "law": {**_identity(law), "family": law.payload["family"]},
        "support": {**_identity(support), "domain": domain},
        "target": {
            **_identity(target), "identity": target_identity,
            "output_unit": list(output_unit),
        },
        "input_unit": list(input_unit),
        "slope_unit": list(slope_unit),
        "certificate": packet,
        "artifacts": {"law": law_artifact, "pushforward": push_artifact},
    }


def _request(value: dict[str, Any], request: Any, language_source: str) -> tuple[dict[str, Any], bytes]:
    require(type(request) is bytes, "MEASURE_TRANSPORT_REQUEST_REQUIRED")
    adopted = _fields(ingress(request), _REQUEST_FIELDS, "MEASURE_TRANSPORT_REQUEST_FIELDS")
    require(adopted["format"] == REQUEST_FORMAT, "MEASURE_TRANSPORT_REQUEST_FORMAT")
    require(adopted["language_source"] == language_source,
            "MEASURE_TRANSPORT_REQUEST_LANGUAGE_SOURCE")
    for key in ("model", "law", "support"):
        require(adopted[key] == value[key]["denotation"],
                "MEASURE_TRANSPORT_REQUEST_" + key.upper())
    require(adopted["target"] == value["target"]["identity"],
            "MEASURE_TRANSPORT_REQUEST_TARGET")
    require(adopted["mode"] == "forward/v2", "MEASURE_TRANSPORT_REQUEST_MODE")
    inner = {
        "format": UQ_REQUEST_FORMAT,
        "source": adopted["source"],
        "mode": adopted["mode"],
        "end_to_end_upper": adopted["end_to_end_upper"],
        "total_risk_upper": adopted["total_risk_upper"],
        "required_channels": adopted["required_channels"],
    }
    return adopted, canonical(inner)


def evaluate(value: dict[str, Any], *, request: bytes, language_source: str,
             proof_backend: Any = None) -> dict[str, Any]:
    """Execute the existing verifier, optionally with its owned native replay."""
    require(type(value) is dict and value.get("format") == FORMAT and
            set(value) == {
                "format", "model", "law", "support", "target", "input_unit",
                "slope_unit", "certificate", "artifacts",
            }, "MEASURE_TRANSPORT_BINDING")
    source = canonical(value["certificate"])
    artifacts = value["artifacts"]
    require(type(artifacts) is dict and set(artifacts) == {"law", "pushforward"},
            "MEASURE_TRANSPORT_BINDING")
    law_raw = canonical(artifacts["law"])
    push_raw = canonical(artifacts["pushforward"])
    attachments = {raw_digest(law_raw): law_raw, raw_digest(push_raw): push_raw}
    _, inner_request = _request(value, request, language_source)
    checked = verify_uq_source(
        source, requested_claim=inner_request, attachments=attachments)

    result = {
        "format": RESULT_FORMAT,
        "status": checked["status"],
        "mode": "forward/v2",
        "model": deepcopy(value["model"]),
        "law": deepcopy(value["law"]),
        "support": deepcopy(value["support"]),
        "target": deepcopy(value["target"]),
        "input_unit": list(value["input_unit"]),
        "slope_unit": list(value["slope_unit"]),
        "language_source_sha256": language_source,
        "source_sha256": raw_digest(source),
        "request_sha256": raw_digest(request),
        "uq_request_sha256": raw_digest(inner_request),
        "end_to_end_bound": checked["end_to_end_bound"],
        "model_enclosure": checked["model_enclosure"],
        "certified_enclosure": checked["certified_enclosure"],
        "combined_error": checked["combined_error"],
        "total_risk": checked["total_risk"],
        "uq_result": checked,
        "kernel_checked": False,
        "probability_normalization_scope": "existing-forward-v2-pushforward-full-mass",
        "source_mathematical_premises_established": False,
        "empirical_prior_validity_established": False,
        "nonlinear_transport_established": False,
        "acquisition_validity_established": False,
        "qualification_status": "NOT_QUALIFIED",
    }
    if proof_backend is not None:
        replay = replay_uq_forward_source(
            source, requested_claim=inner_request, attachments=attachments,
            installation=proof_backend)
        require(replay["source_result"] == checked and
                replay["source_sha256"] == raw_digest(source) and
                replay["request_sha256"] == raw_digest(inner_request),
                "MEASURE_TRANSPORT_NATIVE_BINDING")
        result.update(
            kernel_checked=True,
            kernel_evidence=_stable_native(replay),
            kernel_checked_scope=replay["kernel_scope"],
        )
    return result
