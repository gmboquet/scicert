"""Theorem-bound forward, posterior and robust UQ witness checks.

The strict /v2 profiles check the rational premises of the corresponding Lean
results in ``SciCert.UQ.Transport``.  They do not turn source digests, sampler
diagnostics or local feasible values into mathematical evidence.  The older
/v1 profiles remain parseable for migration, but are always OPEN.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import json
import re
import tempfile
from typing import Any, Mapping

from ..core.budget import Budget, Limits
from ..core.codec import canonical, ingress, raw_digest
from ..core.errors import require
from ..core.lean_bridge import LeanInstallation
from ..core.lean_source import byte_source, kernel_decision
from ..core.owned_kernel import PACKAGE, check_owned_source
from ..numerics.rational import format_q, probability, rational


TRANSPORT_MODULE = "SciCert.UQ.Transport"
# Updated together with scicert/proofs/SciCert/UQ/Transport.lean.
TRANSPORT_DIGEST = "sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a"
FORWARD_SOURCE_MODULE = "SciCert.UQ.ForwardSource"
# Updated together with scicert/proofs/SciCert/UQ/ForwardSource.lean.
FORWARD_SOURCE_DIGEST = "sha256:ae8cd3fff34d588fc39ba82c14013680009e2fdb167069c8d45af55b9bee84b4"
CONFIDENCE_MODULE = "SciCert.UQ.ConfidenceComposition"
CONFIDENCE_DIGEST = "sha256:559ee2120170627d87702968699eaaf9888ceca424752840c8d5d43ea52fcca6"
POSTERIOR_SOURCE_MODULE = "SciCert.UQ.PosteriorSource"
# Updated together with scicert/proofs/SciCert/UQ/PosteriorSource.lean.
POSTERIOR_SOURCE_DIGEST = "sha256:0ef6abf48fe599a9108b04194152d8ed49bf634d7ee61df1f5436430b02c248b"
AFFINE_POSTERIOR_MODULE = "SciCert.UQ.AffinePosteriorRealization"
AFFINE_POSTERIOR_DIGEST = "sha256:9b0bc09c7c6cabe82af69d4287bb5314d41afe5138b1ffe74501434c7970e371"
ROBUST_SOURCE_MODULE = "SciCert.UQ.RobustSource"
# Updated together with scicert/proofs/SciCert/UQ/RobustSource.lean.
ROBUST_SOURCE_DIGEST = "sha256:dd862c77de94d180efbff1c2b0297c5c56a0a71938802cd2071b78ac533a1bff"
STRICT_MODES = {"forward/v2", "continuous-posterior/v2", "robust-global-dual/v2"}
LEGACY_MODES = {"forward/v1", "continuous-posterior/v1", "robust-global-dual/v1"}
CHANNEL_NAMES = {"distribution", "sampling", "discretization", "solver", "surrogate", "numerical"}
REQUEST_FORMAT = "scicert-uq-request/0.2"
ARTIFACT_FORMAT = "scicert-uq-source-artifact/0.2"
AFFINE_LIKELIHOOD_FORMAT = "scicert-uq-affine-likelihood-source-artifact/1"
UNIFORM_INTERVAL_PRIOR = "uniform-on-registered-interval/v1"
SOURCE_RESULT_FORMAT = "scicert-uq-source-result/0.2"
FORWARD_REPLAY_FORMAT = "scicert-uq-forward-kernel-replay/0.1"
POSTERIOR_REPLAY_FORMAT = "scicert-uq-posterior-kernel-replay/0.1"
ROBUST_REPLAY_FORMAT = "scicert-uq-robust-kernel-replay/0.1"

FORWARD_KERNEL_SCOPE = (
    "four-original-byte-document-decodes",
    "input-law-and-pushforward-declaration-projections",
    "all-six-resolved-error-radii-summed-exactly-once",
    "affine-endpoint-model-enclosure",
    "certified-enclosure-and-request-ceilings",
    "arbitrary-probability-law-pushforward-full-mass",
    "joint-failure-union-bound-conditional-on-both-marginal-bounds",
)
POSTERIOR_KERNEL_SCOPE = (
    "four-original-byte-document-decodes",
    "input-law-and-likelihood-declaration-projections",
    "positive-exact-and-approximate-normalization",
    "all-six-resolved-error-radii-summed-exactly-once",
    "normalizer-moment-transport-and-error-composition",
    "exact-and-approximate-posterior-expectations-and-request-ceilings",
    "arbitrary-prior-likelihood-test-normalized-posterior-expectation-bound",
)
ROBUST_KERNEL_SCOPE = (
    "four-original-byte-document-decodes",
    "input-law-and-dual-witness-declaration-projections",
    "all-six-resolved-error-radii-summed-exactly-once",
    "whole-interval-affine-moment-residual-including-interior-vertex",
    "continuous-support-primal-moment-objective-dual-value-and-exact-gap",
    "end-to-end-error-composition-and-request-ceilings",
    "arbitrary-probability-law-objective-expectation-upper-bound",
)
AFFINE_POSTERIOR_KERNEL_SCOPE = "original-uniform-affine-likelihood-integrals-and-computed-gap"


def _fields(value: Any, names: set[str]) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, "UQ_FIELDS")
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None, code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _proof(profile: dict[str, Any], theorem: str) -> None:
    proof = _fields(profile["proof"], {"module", "theorem", "source_digest"})
    require(proof["module"] == TRANSPORT_MODULE and proof["theorem"] == theorem,
            "THEOREM_IDENTITY")
    require(_digest(proof["source_digest"], "THEOREM_IDENTITY") == TRANSPORT_DIGEST,
            "THEOREM_IDENTITY")


def _domain(value: Any) -> tuple[Fraction, Fraction]:
    domain = _fields(value, {"kind", "lower", "upper"})
    require(domain["kind"] == "compact-real-interval/v1", "GLOBAL_DOMAIN")
    lower, upper = rational(domain["lower"]), rational(domain["upper"])
    require(lower <= upper, "GLOBAL_DOMAIN")
    return lower, upper


def _interval(value: Any, code: str) -> tuple[Fraction, Fraction]:
    interval = _fields(value, {"lower", "upper"})
    lower, upper = rational(interval["lower"]), rational(interval["upper"])
    require(lower <= upper, code)
    return lower, upper


def _affine(value: Any) -> tuple[Fraction, Fraction]:
    affine = _fields(value, {"slope", "intercept"})
    return rational(affine["slope"]), rational(affine["intercept"])


def _evaluate(coefficients: list[Fraction], point: Fraction) -> Fraction:
    result = Fraction(0)
    for coefficient in reversed(coefficients):
        result = result * point + coefficient
    return result


def _polynomial(value: Any, degree: int) -> list[Fraction]:
    require(type(value) is list and len(value) == degree + 1, "POLYNOMIAL_ARITY")
    return [rational(coefficient) for coefficient in value]


def _quadratic_minimum_on_interval(
        coefficients: list[Fraction], lower: Fraction, upper: Fraction) -> tuple[Fraction, Fraction]:
    """Exact minimum check for a quadratic on a compact real interval.

    Endpoints suffice for linear/concave quadratics.  A convex quadratic also
    requires its vertex when that vertex lies in the interval. All arithmetic
    uses exact rationals.
    """
    _, linear, quadratic = coefficients
    points = [lower, upper]
    if quadratic > 0:
        vertex = -linear / (2 * quadratic)
        if lower <= vertex <= upper:
            points.append(vertex)
    return min(((point, _evaluate(coefficients, point)) for point in points), key=lambda item: item[1])


def _common(value: Any) -> tuple[dict[str, Any], Fraction, list[str], Fraction, dict[str, Any]]:
    value = _fields(value, {"format", "mode", "law", "channels", "confidence", "profile"})
    require(value["format"] == "scicert-uq-certificate/0.1", "UQ_FORMAT")
    mode = value["mode"]
    require(type(mode) is str and mode in STRICT_MODES | LEGACY_MODES, "UQ_MODE")
    law = _fields(value["law"], {"family", "source_digest", "model_premises"})
    require(law["family"] in ("continuous-nonfinite/v1", "general-nonfinite/v1"),
            "FINITE_TABLE_LAW_SUBSTITUTION")
    _digest(law["source_digest"], "INPUT_LAW_IDENTITY")
    require(type(law["model_premises"]) is list and law["model_premises"] and
            all(type(premise) is str and premise for premise in law["model_premises"]),
            "MODEL_PREMISES")
    channels = value["channels"]
    require(type(channels) is dict and set(channels) == CHANNEL_NAMES, "UQ_CHANNEL_COVERAGE")
    total = Fraction(0)
    unresolved = []
    retained = {}
    for name in sorted(CHANNEL_NAMES):
        channel = _fields(channels[name], {"bound", "basis"})
        require(type(channel["basis"]) is str and bool(channel["basis"]), "UQ_CHANNEL_BASIS")
        retained[name] = channel["bound"]
        if channel["bound"] is None:
            unresolved.append(name)
        else:
            total += _nonnegative(channel["bound"], "UQ_CHANNEL_BOUND")
    confidence = _fields(value["confidence"],
                         {"statistical_risk", "numerical_failure_risk", "total_risk"})
    statistical = probability(confidence["statistical_risk"])
    numerical = probability(confidence["numerical_failure_risk"])
    combined = probability(confidence["total_risk"])
    require(statistical + numerical == combined, "UQ_RISK_DOUBLE_COUNT")
    return law, total, unresolved, combined, retained


def _result(value: dict[str, Any], law: dict[str, Any], total: Fraction,
            unresolved: list[str], risk: Fraction, channels: dict[str, Any],
            profile_bound: Fraction, end_to_end_bound: Fraction,
            status: str = "BOUND_VERIFIED", **extra: Any) -> dict[str, Any]:
    result = {
        "status": "OPEN" if unresolved else status,
        "mode": value["mode"],
        "profile_bound": profile_bound,
        "end_to_end_bound": end_to_end_bound,
        "combined_numerical_error": total,
        "combined_error": total,
        "channel_bounds": channels,
        "error_channels": {name: dict(value["channels"][name]) for name in channels},
        "unresolved_channels": unresolved,
        "total_risk": risk,
        "confidence": dict(value["confidence"]),
        "input_law_digest": law["source_digest"],
        "input_law": {**law, "model_premises": list(law["model_premises"])},
        "qualification_status": "NOT_QUALIFIED",
    }
    result.update(extra)
    return result


def _verify_legacy(value: dict[str, Any], law: dict[str, Any], total: Fraction,
                   unresolved: list[str], risk: Fraction,
                   channels: dict[str, Any]) -> dict[str, Any]:
    profile = value["profile"]
    if value["mode"] == "forward/v1":
        profile = _fields(profile, {"kind", "pushforward_digest", "bound"})
        require(profile["kind"] in {"moment", "tail", "enclosure"}, "FORWARD_BOUND_KIND")
        _digest(profile["pushforward_digest"], "PUSHFORWARD_WITNESS")
        bound = _nonnegative(profile["bound"], "FORWARD_BOUND")
    elif value["mode"] == "continuous-posterior/v1":
        profile = _fields(profile, {"normalizer_lower", "likelihood_error",
                                   "expectation_lipschitz", "approximation_error",
                                   "sampler_diagnostics"})
        normalizer = rational(profile["normalizer_lower"])
        require(normalizer > 0, "POSTERIOR_NORMALIZER")
        likelihood = _nonnegative(profile["likelihood_error"], "LIKELIHOOD_ERROR")
        lipschitz = _nonnegative(profile["expectation_lipschitz"], "EXPECTATION_LIPSCHITZ")
        approximation = _nonnegative(profile["approximation_error"], "POSTERIOR_APPROXIMATION")
        require(type(profile["sampler_diagnostics"]) is dict, "SAMPLER_DIAGNOSTICS")
        bound = lipschitz * approximation + likelihood / normalizer
    else:
        profile = _fields(profile, {"domain", "dual_witness_digest", "scope",
                                   "feasible_value", "dual_bound", "duality_gap"})
        domain = _fields(profile["domain"], {"kind", "compact", "dimension"})
        require(domain["kind"] == "continuous/v1" and domain["compact"] is True,
                "GLOBAL_DOMAIN")
        require(type(domain["dimension"]) is int and domain["dimension"] > 0,
                "GLOBAL_DOMAIN")
        _digest(profile["dual_witness_digest"], "DUAL_WITNESS")
        require(profile["scope"] == "global", "LOCAL_OPTIMUM_OVERCLAIM")
        feasible, dual = rational(profile["feasible_value"]), rational(profile["dual_bound"])
        gap = _nonnegative(profile["duality_gap"], "DUALITY_GAP")
        require(0 <= dual - feasible <= gap, "DUALITY_GAP")
        bound = dual
    return _result(value, law, total, unresolved + ["theorem-witness-correspondence"],
                   risk, channels, bound, bound + total, legacy=True)


def _verify_forward(value: dict[str, Any], law: dict[str, Any], total: Fraction,
                    unresolved: list[str], risk: Fraction,
                    channels: dict[str, Any]) -> dict[str, Any]:
    profile = _fields(value["profile"], {
        "proof", "kind", "domain", "exact_output", "computed_enclosure",
        "certified_enclosure", "pushforward_digest"})
    _proof(profile, "forward_affine_pushforward_enclosure")
    require(profile["kind"] == "enclosure", "FORWARD_BOUND_KIND")
    lower, upper = _domain(profile["domain"])
    slope, intercept = _affine(profile["exact_output"])
    _digest(profile["pushforward_digest"], "PUSHFORWARD_WITNESS")
    outputs = [slope * point + intercept for point in (lower, upper)]
    model_lower, model_upper = min(outputs), max(outputs)
    computed_lower, computed_upper = _interval(profile["computed_enclosure"], "FORWARD_ENCLOSURE")
    certified_lower, certified_upper = _interval(profile["certified_enclosure"], "FORWARD_ENCLOSURE")
    expected_lower, expected_upper = computed_lower - total, computed_upper + total
    require((certified_lower, certified_upper) == (expected_lower, expected_upper),
            "FORWARD_ERROR_COMPOSITION")
    require(certified_lower <= model_lower and model_upper <= certified_upper,
            "FORWARD_MODEL_ENCLOSURE")
    bound = max(abs(certified_lower), abs(certified_upper))
    return _result(
        value, law, total, unresolved, risk, channels,
        max(abs(model_lower), abs(model_upper)), bound,
        theorem=f"{TRANSPORT_MODULE}.forward_affine_pushforward_enclosure",
        theorem_source_digest=TRANSPORT_DIGEST,
        model_enclosure=[format_q(model_lower), format_q(model_upper)],
        certified_enclosure=[format_q(certified_lower), format_q(certified_upper)])


def _verify_posterior(value: dict[str, Any], law: dict[str, Any], total: Fraction,
                      unresolved: list[str], risk: Fraction,
                      channels: dict[str, Any]) -> dict[str, Any]:
    profile = _fields(value["profile"], {
        "proof", "domain", "prior_digest", "likelihood_digest", "exact_normalizer",
        "approximate_normalizer", "normalizer_lower", "likelihood_error", "test_bound",
        "exact_unnormalized_expectation", "approximate_unnormalized_expectation",
        "approximation_error", "end_to_end_bound", "sampler_diagnostics"})
    _proof(profile, "posterior_expectation_transport_with_errors")
    _domain(profile["domain"])
    require(_digest(profile["prior_digest"], "PRIOR_SUPPORT") == law["source_digest"],
            "PRIOR_SUPPORT")
    _digest(profile["likelihood_digest"], "LIKELIHOOD_IDENTITY")
    exact_z = rational(profile["exact_normalizer"])
    approximate_z = rational(profile["approximate_normalizer"])
    lower = rational(profile["normalizer_lower"])
    require(lower > 0 and lower <= exact_z and lower <= approximate_z,
            "POSTERIOR_NORMALIZER")
    epsilon = _nonnegative(profile["likelihood_error"], "LIKELIHOOD_ERROR")
    test_bound = _nonnegative(profile["test_bound"], "POSTERIOR_TEST_BOUND")
    exact_a = rational(profile["exact_unnormalized_expectation"])
    approximate_a = rational(profile["approximate_unnormalized_expectation"])
    require(abs(exact_z - approximate_z) <= epsilon, "NORMALIZER_TRANSPORT")
    require(abs(exact_a - approximate_a) <= test_bound * epsilon,
            "LIKELIHOOD_MOMENT_TRANSPORT")
    require(abs(approximate_a) <= test_bound * approximate_z,
            "POSTERIOR_TEST_BOUND")
    approximation = _nonnegative(profile["approximation_error"], "POSTERIOR_APPROXIMATION")
    require(type(profile["sampler_diagnostics"]) is dict, "SAMPLER_DIAGNOSTICS")
    mathematical = 2 * test_bound * epsilon / lower
    profile_bound = mathematical + approximation
    end_to_end = profile_bound + total
    require(rational(profile["end_to_end_bound"]) == end_to_end,
            "POSTERIOR_ERROR_COMPOSITION")
    return _result(
        value, law, total, unresolved, risk, channels, profile_bound, end_to_end,
        theorem=f"{TRANSPORT_MODULE}.posterior_expectation_transport_with_errors",
        theorem_source_digest=TRANSPORT_DIGEST,
        normalizer_transport_bound=mathematical,
        posterior_transport={
            "prior_digest": profile["prior_digest"],
            "likelihood_digest": profile["likelihood_digest"],
            "normalizers": {"exact": exact_z, "approximate": approximate_z, "lower": lower},
            "likelihood_error": epsilon,
            "test_bound": test_bound,
            "approximation_error": approximation,
        },
        exact_posterior_expectation=exact_a / exact_z,
        approximate_posterior_expectation=approximate_a / approximate_z)


def _verify_robust(value: dict[str, Any], law: dict[str, Any], total: Fraction,
                   unresolved: list[str], risk: Fraction,
                   channels: dict[str, Any]) -> dict[str, Any]:
    profile = _fields(value["profile"], {
        "proof", "domain", "objective", "moment", "dual", "moment_target",
        "primal_point", "feasible_value", "dual_bound", "duality_gap",
        "end_to_end_upper", "scope", "dual_witness_digest"})
    _proof(profile, "global_affine_dual_upper")
    lower, upper = _domain(profile["domain"])
    objective = _polynomial(profile["objective"], 2)
    moment = _polynomial(profile["moment"], 1)
    dual = _fields(profile["dual"], {"intercept", "slope"})
    intercept, slope = rational(dual["intercept"]), rational(dual["slope"])
    residual = [
        intercept + slope * moment[0] - objective[0],
        slope * moment[1] - objective[1],
        -objective[2],
    ]
    minimum_point, minimum_value = _quadratic_minimum_on_interval(residual, lower, upper)
    require(minimum_value >= 0, "DUAL_DOMAIN_INFEASIBLE")
    target, primal = rational(profile["moment_target"]), rational(profile["primal_point"])
    require(lower <= primal <= upper, "PRIMAL_SUPPORT")
    require(_evaluate(moment, primal) == target, "PRIMAL_MOMENT_INFEASIBLE")
    feasible = _evaluate(objective, primal)
    require(rational(profile["feasible_value"]) == feasible, "PRIMAL_OBJECTIVE")
    dual_bound = intercept + slope * target
    require(rational(profile["dual_bound"]) == dual_bound, "DUAL_VALUE")
    require(feasible <= dual_bound, "DUALITY_GAP")
    gap = _nonnegative(profile["duality_gap"], "DUALITY_GAP")
    require(dual_bound - feasible == gap, "DUALITY_GAP")
    require(profile["scope"] == "global", "LOCAL_OPTIMUM_OVERCLAIM")
    _digest(profile["dual_witness_digest"], "DUAL_WITNESS")
    end_to_end = dual_bound + total
    require(rational(profile["end_to_end_upper"]) == end_to_end,
            "ROBUST_ERROR_COMPOSITION")
    return _result(
        value, law, total, unresolved, risk, channels, dual_bound, end_to_end,
        theorem=f"{TRANSPORT_MODULE}.global_affine_dual_upper",
        theorem_source_digest=TRANSPORT_DIGEST,
        feasible_value=feasible, duality_gap=gap,
        robust_dual={
            "witness_digest": profile["dual_witness_digest"],
            "domain": {"lower": lower, "upper": upper},
            "moment_target": target,
            "primal_point": primal,
            "dual_bound": dual_bound,
            "residual_minimum": {"point": minimum_point, "value": minimum_value},
        },
        global_residual_minimum_checked=True)


def verify_uq(value: Any) -> dict[str, Any]:
    """Verify one UQ witness without admitting scientific qualification.

    Strict profiles recompute every rational inequality used by their named
    theorem.  An unresolved channel makes the result OPEN even when the
    mathematical profile itself is valid.  No independence approximation is
    used: error radii and failure risks are summed conservatively.
    """
    law, total, unresolved, risk, channels = _common(value)
    if value["mode"] in LEGACY_MODES:
        return _verify_legacy(value, law, total, unresolved, risk, channels)
    if value["mode"] == "forward/v2":
        return _verify_forward(value, law, total, unresolved, risk, channels)
    if value["mode"] == "continuous-posterior/v2":
        return _verify_posterior(value, law, total, unresolved, risk, channels)
    return _verify_robust(value, law, total, unresolved, risk, channels)


def _source_fields(value: Any, names: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _affine_posterior_realization(realization, document, combined_error, budget):
    """Derive uniform-prior moments from the original affine model."""
    code = "UQ_AFFINE_POSTERIOR_REALIZATION"
    realization = _source_fields(realization, {
        "prior", "exact_likelihood", "approximate_likelihood", "observable", "computed",
    }, code)
    require(realization["prior"] == UNIFORM_INTERVAL_PRIOR
            and UNIFORM_INTERVAL_PRIOR in document["law"]["model_premises"], code)
    profile = document["profile"]
    bits = min(budget.limits.input_integer_bits, 4096)

    def read(value):
        return budget.fraction(rational(value, bits))

    def affine(name):
        encoded = _source_fields(realization[name], {"slope", "intercept"}, code)
        return read(encoded["slope"]), read(encoded["intercept"])

    lower, upper = (read(profile["domain"][field]) for field in ("lower", "upper"))
    require(lower < upper, "UQ_AFFINE_POSTERIOR_DOMAIN")
    exact, approximate, observable = (affine(name) for name in ("exact_likelihood", "approximate_likelihood", "observable"))

    def endpoints(curve):
        slope, intercept = curve
        return [budget.fraction(budget.fraction(slope * point) + intercept) for point in (lower, upper)]

    require(min(endpoints(exact) + endpoints(approximate)) >= 0, "UQ_AFFINE_POSTERIOR_LIKELIHOOD")

    mean = budget.fraction((lower + upper) / 2)
    second = budget.fraction(
        sum(budget.fraction(term) for term in (lower**2, lower * upper, upper**2)) / 3)

    def moments(curve):
        slope, intercept = curve
        test_slope, test_intercept = observable
        normalizer = budget.fraction(budget.fraction(slope * mean) + intercept)
        linear = budget.fraction(budget.fraction(test_slope * intercept) + budget.fraction(test_intercept * slope))
        moment = budget.fraction(sum(budget.fraction(term) for term in
            (test_slope * slope * second, linear * mean, test_intercept * intercept)))
        return normalizer, moment

    exact_z, exact_a = moments(exact)
    approximate_z, approximate_a = moments(approximate)
    projected = tuple(read(profile[field]) for field in (
        "exact_normalizer", "exact_unnormalized_expectation",
        "approximate_normalizer", "approximate_unnormalized_expectation",
    ))
    require((exact_z, exact_a, approximate_z, approximate_a) == projected, "UQ_AFFINE_POSTERIOR_MOMENTS")
    computed = read(realization["computed"])
    computed_gap = abs(budget.fraction(budget.fraction(approximate_a / approximate_z) - computed))
    if combined_error is not None:
        require(computed_gap <= budget.fraction(read(profile["approximation_error"]) + combined_error),
                "UQ_AFFINE_POSTERIOR_COMPUTED_GAP")
    return {
        "format": AFFINE_LIKELIHOOD_FORMAT,
        "prior": UNIFORM_INTERVAL_PRIOR,
        "computed": format_q(computed),
        "computed_approximate_gap": format_q(computed_gap),
        "exact_error": format_q(abs(budget.fraction(budget.fraction(exact_a / exact_z) - computed))),
    }


def _source_artifact(
        attachments: Mapping[str, bytes] | None, digest: str, kind: str,
        expected_projection: dict[str, Any], budget: Budget, *, posterior=None, combined_error=None) -> dict[str, Any]:
    """Resolve one original-byte declaration and its exact semantic projection.

    The projection binds the declaration to fields checked by the numeric /v2
    verifier.  It is not evidence that the declaration's mathematical or
    empirical assumptions are true; those remain explicit and unqualified.
    """
    require(isinstance(attachments, Mapping), "UQ_SOURCE_ATTACHMENTS_REQUIRED")
    raw = attachments.get(digest)
    require(type(raw) is bytes, "UQ_SOURCE_ATTACHMENT_MISSING", digest)
    require(raw_digest(raw) == digest, "UQ_SOURCE_ATTACHMENT_IDENTITY", digest)
    artifact = ingress(raw, budget.limits)
    fields = {"format", "kind", "origin", "assumptions", "qualification", "projection"}
    realized = (posterior is not None and type(artifact) is dict
                and artifact.get("format") == AFFINE_LIKELIHOOD_FORMAT)
    _source_fields(artifact, fields | ({"realization"} if realized else set()), "UQ_SOURCE_ARTIFACT_FIELDS")
    require(realized or artifact["format"] == ARTIFACT_FORMAT, "UQ_SOURCE_ARTIFACT_FORMAT")
    require(artifact["kind"] == kind, "UQ_SOURCE_ARTIFACT_KIND")
    require(artifact["origin"] in (
        "synthetic-fixture", "empirical-declaration", "retained-producer",
    ), "UQ_SOURCE_ORIGIN")
    assumptions = artifact["assumptions"]
    require(type(assumptions) is list and assumptions and
            all(type(item) is str and bool(item) for item in assumptions) and
            len(set(assumptions)) == len(assumptions), "UQ_SOURCE_ASSUMPTIONS")
    require(artifact["qualification"] == "NOT_QUALIFIED",
            "UQ_SOURCE_ARTIFACT_QUALIFICATION")
    require(canonical(artifact["projection"], budget.limits) ==
            canonical(expected_projection, budget.limits), "UQ_SOURCE_PROJECTION")
    return {
        "digest": digest,
        "kind": kind,
        "origin": artifact["origin"],
        "bytes": len(raw),
        "assumptions": assumptions,
        "qualification": artifact["qualification"],
        **({"realization": _affine_posterior_realization(artifact["realization"], posterior, combined_error, budget)}
           if realized else {}),
    }


def _source_artifacts(
        value: dict[str, Any], attachments: Mapping[str, bytes] | None,
        budget: Budget, *, combined_error: Fraction | None) -> list[dict[str, Any]]:
    law = value["law"]
    profile = value["profile"]
    artifacts = [_source_artifact(
        attachments, law["source_digest"], "input-law/v2", {
            "family": law["family"],
            "model_premises": law["model_premises"],
        }, budget)]
    if value["mode"] == "forward/v2":
        artifacts.append(_source_artifact(
            attachments, profile["pushforward_digest"], "pushforward/v2", {
                "law_digest": law["source_digest"],
                "domain": profile["domain"],
                "exact_output": profile["exact_output"],
                "computed_enclosure": profile["computed_enclosure"],
            }, budget))
    elif value["mode"] == "continuous-posterior/v2":
        artifacts.append(_source_artifact(
            attachments, profile["likelihood_digest"], "likelihood/v2", {
                "prior_digest": law["source_digest"],
                "domain": profile["domain"],
                "exact_normalizer": profile["exact_normalizer"],
                "approximate_normalizer": profile["approximate_normalizer"],
                "exact_unnormalized_expectation":
                    profile["exact_unnormalized_expectation"],
                "approximate_unnormalized_expectation":
                    profile["approximate_unnormalized_expectation"],
            }, budget, posterior=value, combined_error=combined_error))
    else:
        artifacts.append(_source_artifact(
            attachments, profile["dual_witness_digest"], "dual-witness/v2", {
                "law_digest": law["source_digest"],
                "domain": profile["domain"],
                "objective": profile["objective"],
                "moment": profile["moment"],
                "dual": profile["dual"],
            }, budget))
    return artifacts


def verify_uq_source(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Verify strict /v2 UQ from original source and request bytes.

    Unlike :func:`verify_uq`, this public source adapter binds the exact input
    packet, a separately supplied request and digest-keyed law/model artifacts.
    It never accepts legacy modes or derives a request from producer data.
    These are bounded host checks, not native original-byte decoding or
    empirical/source admission.
    """
    budget = budget or Budget()
    require(type(value) is bytes and type(requested_claim) is bytes,
            "BYTE_INPUT_REQUIRED")
    document = ingress(value, budget.limits)
    require(type(document) is dict and
            document.get("format") == "scicert-uq-certificate/0.1",
            "UQ_FORMAT")
    mode = document.get("mode")
    require(type(mode) is str and mode in STRICT_MODES, "UQ_SOURCE_MODE")
    source_digest = raw_digest(value)
    request_digest = raw_digest(requested_claim)
    request = _source_fields(ingress(requested_claim, budget.limits), {
        "format", "source", "mode", "end_to_end_upper", "total_risk_upper",
        "required_channels",
    }, "UQ_REQUEST_FIELDS")
    require(request["format"] == REQUEST_FORMAT, "UQ_REQUEST_FORMAT")
    require(_digest(request["source"], "UQ_REQUEST_SOURCE") == source_digest,
            "UQ_REQUEST_SOURCE")
    require(request["mode"] == document["mode"], "UQ_REQUEST_MODE")
    require(request["required_channels"] == sorted(CHANNEL_NAMES),
            "UQ_REQUEST_CHANNELS")
    requested_bound = _nonnegative(request["end_to_end_upper"], "UQ_REQUEST_BOUND")
    requested_risk = probability(request["total_risk_upper"])

    result = verify_uq(document)
    artifacts = _source_artifacts(document, attachments, budget, combined_error=(
        result["combined_error"] if not result["unresolved_channels"] else None))
    if result["status"] == "BOUND_VERIFIED":
        require(result["end_to_end_bound"] <= requested_bound, "UQ_REQUEST_BOUND")
        require(result["total_risk"] <= requested_risk, "UQ_REQUEST_RISK")
    result.update({
        "format": SOURCE_RESULT_FORMAT,
        "source_sha256": source_digest,
        "request_sha256": request_digest,
        "requested_end_to_end_upper": request["end_to_end_upper"],
        "requested_total_risk_upper": request["total_risk_upper"],
        "source_artifacts": artifacts,
        "source_binding": "HOST_ORIGINAL_BYTE_IDENTITY_AND_DECLARATION_PROJECTION",
        "source_mathematical_premises_established": False,
        "kernel_checked": False,
        "empirical_qualification": "NOT_ESTABLISHED",
        "physical_qualification": "NOT_ESTABLISHED",
    })
    return result


# Forward and posterior replay use separate owned modules and audit lists.
# Neither list authorizes robust-global-dual producer certificates.
NATIVE_BYTE_CAP = 65_536
_COMMON_NATIVE_MODULES = [TRANSPORT_MODULE] + [
    "SciCert.Wire." + name for name in [
        "StrictJson", "FormalGrammar", "GrammarLemmas", "ParserSoundness",
        "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields",
    ]
] + [FORWARD_SOURCE_MODULE]
_COMMON_NATIVE_METHOD_AUDITS = ["SciCert.UQ." + name for name in [
    "normalizedPosterior_isProbability", "normalizedPosterior_absolutelyContinuous",
    "integral_normalizedPosterior", "posterior_moment_gap",
    "posterior_expectation_transport_with_errors", "forward_pushforward_enclosure",
    "affine_mem_endpoint_enclosure", "forward_affine_pushforward_enclosure",
    "global_affine_dual_upper", "global_dual_upper", "duality_gap_exact",
]] + [
    "SciCert.Wire.Grammar.decoder_sound",
    "SciCert.Wire.Fields.rational_has_text_meaning",
    "SciCert.Wire.Fields.decodeBytes_sound",
] + [FORWARD_SOURCE_MODULE + "." + name for name in [
    "packet_sound", "OriginalCertificate.source_meaning", "meaning_sound",
    "OriginalCertificate.sound",
]]
NATIVE_MODULES = [*_COMMON_NATIVE_MODULES, CONFIDENCE_MODULE]
NATIVE_METHOD_AUDITS = [*_COMMON_NATIVE_METHOD_AUDITS, CONFIDENCE_MODULE + ".OriginalCertificate.joint_failure_bound"]
NATIVE_INPUT_AUDITS = ["SciCert.UQForwardInput." + name for name in [
    "source_packet", "source_request", "source_law", "source_push",
    "source_identities", "law_projection", "push_projection", "numeric_witness",
    "request_accepts", "reported_combined", "reported_certified", "reported_profile",
    "reported_end", "original_meaning", "conclusion", "conditional_joint_failure",
]]
POSTERIOR_NATIVE_MODULES = _COMMON_NATIVE_MODULES + [POSTERIOR_SOURCE_MODULE]
POSTERIOR_NATIVE_METHOD_AUDITS = _COMMON_NATIVE_METHOD_AUDITS + [
    POSTERIOR_SOURCE_MODULE + "." + name for name in [
        "packet_sound", "OriginalCertificate.source_meaning", "meaning_sound",
        "OriginalCertificate.sound",
    ]
]
POSTERIOR_NATIVE_INPUT_AUDITS = ["SciCert.UQPosteriorInput." + name for name in [
    "source_packet", "source_request", "source_law", "source_likelihood",
    "source_identities", "law_projection", "likelihood_projection", "numeric_witness",
    "request_accepts", "reported_combined", "reported_mathematical", "reported_profile",
    "reported_end", "reported_exact", "reported_approximate", "original_meaning", "conclusion",
]]
AFFINE_POSTERIOR_METHOD_AUDITS = [AFFINE_POSTERIOR_MODULE + "." + name for name in (
    "uniform_probability", "quadratic_integral", "original_application",
)]
AFFINE_POSTERIOR_INPUT_AUDITS = ["SciCert.UQPosteriorInput." + name for name in (
    "realization_decoded", "realization_checks", "original_affine_application",
)]
ROBUST_NATIVE_MODULES = _COMMON_NATIVE_MODULES + [ROBUST_SOURCE_MODULE]
ROBUST_NATIVE_METHOD_AUDITS = _COMMON_NATIVE_METHOD_AUDITS + [
    ROBUST_SOURCE_MODULE + "." + name for name in [
        "quadratic_nonnegative_on_interval", "packet_sound",
        "OriginalCertificate.source_meaning", "meaning_sound", "OriginalCertificate.sound",
    ]
]
ROBUST_NATIVE_INPUT_AUDITS = ["SciCert.UQRobustInput." + name for name in [
    "source_packet", "source_request", "source_law", "source_dual", "source_identities",
    "law_projection", "dual_projection", "numeric_witness", "request_accepts",
    "reported_combined", "reported_dual", "reported_end", "reported_feasible",
    "reported_gap", "original_meaning", "conclusion",
]]


def _native_rational(value: Any, bits: int) -> str:
    value = rational(value, bits) if type(value) is str else value
    require(type(value) is Fraction, "UQ_NATIVE_LITERAL_RATIONAL")
    return f"(({value.numerator}:ℚ)/{value.denominator})"


def _native_text(value: Any) -> str:
    require(type(value) is str, "UQ_NATIVE_LITERAL_STRING")
    return json.dumps(value, ensure_ascii=True)


def _native_strings(values: Any) -> str:
    require(type(values) is list and all(type(value) is str for value in values),
            "UQ_NATIVE_LITERAL_STRINGS")
    return "[" + ",".join(_native_text(value) for value in values) + "]"


def _native_interval(value: Any, bits: int) -> str:
    return (f"⟨{_native_rational(value['lower'], bits)},"
            f"{_native_rational(value['upper'], bits)}⟩")


def _native_affine(value: Any, bits: int) -> str:
    return (f"⟨{_native_rational(value['slope'], bits)},"
            f"{_native_rational(value['intercept'], bits)}⟩")


def _native_channel(value: Any, bits: int) -> str:
    bound = ("none" if value["bound"] is None else
             f"(some {_native_rational(value['bound'], bits)})")
    return f"⟨{bound},{_native_text(value['basis'])}⟩"


def _native_common_literals(document: dict[str, Any], bits: int) -> str:
    law = document["law"]
    channels = document["channels"]
    confidence = document["confidence"]
    return (
        f"⟨{_native_text(law['family'])},{_native_text(law['source_digest'])},"
        f"{_native_strings(law['model_premises'])}⟩,"
        f"⟨{_native_channel(channels['distribution'], bits)},"
        f"{_native_channel(channels['sampling'], bits)},"
        f"{_native_channel(channels['discretization'], bits)},"
        f"{_native_channel(channels['solver'], bits)},"
        f"{_native_channel(channels['surrogate'], bits)},"
        f"{_native_channel(channels['numerical'], bits)}⟩,"
        f"⟨{_native_rational(confidence['statistical_risk'], bits)},"
        f"{_native_rational(confidence['numerical_failure_risk'], bits)},"
        f"{_native_rational(confidence['total_risk'], bits)}⟩"
    )


@dataclass(frozen=True)
class ForwardSourceCertificate:
    """Host-captured bytes and separately checked numeric renderer expectations."""

    source: bytes
    request: bytes
    law: bytes
    push: bytes
    result: dict[str, Any]
    combined_error: Fraction
    certified_lower: Fraction
    certified_upper: Fraction
    profile_bound: Fraction
    end_to_end_bound: Fraction


def forward_source_certificate(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        budget: Budget | None = None) -> ForwardSourceCertificate:
    """Check a complete native candidate before generating any Lean source.

    Native replay certifies only resolved BOUND_VERIFIED forward packets.  The
    ordinary source adapter remains authoritative for OPEN unresolved-channel
    outcomes and for the two strict modes outside this bounded replay slice.
    """
    budget = budget or Budget()
    result = verify_uq_source(value, requested_claim=requested_claim,
                              attachments=attachments, budget=budget)
    require(result["mode"] == "forward/v2", "UNSUPPORTED_UQ_NATIVE_MODE",
            "Owned native UQ replay currently supports only forward/v2")
    require(result["status"] == "BOUND_VERIFIED" and not result["unresolved_channels"],
            "UQ_NATIVE_UNRESOLVED_CHANNELS",
            "Native forward replay never coerces null channel bounds to zero")
    document = ingress(value, budget.limits)
    request = ingress(requested_claim, budget.limits)
    law_digest = document["law"]["source_digest"]
    push_digest = document["profile"]["pushforward_digest"]
    require(isinstance(attachments, Mapping), "UQ_SOURCE_ATTACHMENTS_REQUIRED")
    law_raw, push_raw = attachments.get(law_digest), attachments.get(push_digest)
    require(type(law_raw) is bytes and type(push_raw) is bytes,
            "UQ_SOURCE_ATTACHMENT_MISSING")

    # Independent raw identity and numeric checks guard the host/kernel bridge.
    require(raw_digest(value) == request["source"] == result["source_sha256"],
            "KERNEL_SOURCE_BINDING")
    require(raw_digest(requested_claim) == result["request_sha256"],
            "KERNEL_REQUEST_BINDING")
    require(raw_digest(law_raw) == law_digest and raw_digest(push_raw) == push_digest,
            "KERNEL_ATTACHMENT_BINDING")
    require(all(raw_digest(raw) == entry["digest"]
                for raw, entry in zip((law_raw, push_raw), result["source_artifacts"], strict=True)),
            "KERNEL_ATTACHMENT_BINDING")

    total = Fraction(0)
    for name in sorted(CHANNEL_NAMES):
        bound = document["channels"][name]["bound"]
        require(bound is not None, "UQ_NATIVE_UNRESOLVED_CHANNELS")
        total += _nonnegative(bound, "UQ_CHANNEL_BOUND")
    require(total == result["combined_error"] == result["combined_numerical_error"],
            "KERNEL_NUMERIC_BINDING")
    profile = document["profile"]
    computed_lower, computed_upper = _interval(profile["computed_enclosure"], "FORWARD_ENCLOSURE")
    certified_lower, certified_upper = _interval(profile["certified_enclosure"], "FORWARD_ENCLOSURE")
    require((certified_lower, certified_upper) == (computed_lower - total, computed_upper + total),
            "KERNEL_NUMERIC_BINDING")
    require([certified_lower, certified_upper] ==
            [rational(item) for item in result["certified_enclosure"]],
            "KERNEL_NUMERIC_BINDING")
    lower, upper = _domain(profile["domain"])
    slope, intercept = _affine(profile["exact_output"])
    outputs = [slope * point + intercept for point in (lower, upper)]
    model_lower, model_upper = min(outputs), max(outputs)
    profile_bound = max(abs(model_lower), abs(model_upper))
    end_to_end = max(abs(certified_lower), abs(certified_upper))
    require(profile_bound == result["profile_bound"] and
            end_to_end == result["end_to_end_bound"], "KERNEL_NUMERIC_BINDING")
    require(end_to_end <= _nonnegative(request["end_to_end_upper"], "UQ_REQUEST_BOUND") and
            result["total_risk"] <= probability(request["total_risk_upper"]),
            "KERNEL_REQUEST_BINDING")
    for raw in (value, requested_claim, law_raw, push_raw):
        require(len(raw) <= min(budget.limits.bytes, NATIVE_BYTE_CAP), "BYTE_LIMIT")
    return ForwardSourceCertificate(
        value, requested_claim, law_raw, push_raw, result, total,
        certified_lower, certified_upper, profile_bound, end_to_end)


def render_forward_source_certificate(
        certificate: ForwardSourceCertificate, limits: Limits | None = None) -> str:
    """Render a closed, per-input original-byte proof from owned templates."""
    limits = limits or Limits()
    document = ingress(certificate.source, limits)
    request = ingress(certificate.request, limits)
    law_document = ingress(certificate.law, limits)
    push_document = ingress(certificate.push, limits)
    bits = min(limits.input_integer_bits, 4096)

    def rat(value: Any) -> str:
        value = rational(value, bits) if type(value) is str else value
        require(type(value) is Fraction, "UQ_NATIVE_LITERAL_RATIONAL")
        return f"(({value.numerator}:ℚ)/{value.denominator})"

    def text(value: Any) -> str:
        require(type(value) is str, "UQ_NATIVE_LITERAL_STRING")
        return json.dumps(value, ensure_ascii=True)

    def strings(values: Any) -> str:
        require(type(values) is list and all(type(value) is str for value in values),
                "UQ_NATIVE_LITERAL_STRINGS")
        return "[" + ",".join(text(value) for value in values) + "]"

    def interval(value: Any) -> str:
        return f"⟨{rat(value['lower'])},{rat(value['upper'])}⟩"

    def affine(value: Any) -> str:
        return f"⟨{rat(value['slope'])},{rat(value['intercept'])}⟩"

    def channel(value: Any) -> str:
        bound = "none" if value["bound"] is None else f"(some {rat(value['bound'])})"
        return f"⟨{bound},{text(value['basis'])}⟩"

    law = document["law"]
    channels = document["channels"]
    confidence = document["confidence"]
    profile = document["profile"]
    packet_literal = (
        f"⟨⟨{text(law['family'])},{text(law['source_digest'])},"
        f"{strings(law['model_premises'])}⟩,"
        f"⟨{channel(channels['distribution'])},{channel(channels['sampling'])},"
        f"{channel(channels['discretization'])},{channel(channels['solver'])},"
        f"{channel(channels['surrogate'])},{channel(channels['numerical'])}⟩,"
        f"⟨{rat(confidence['statistical_risk'])},{rat(confidence['numerical_failure_risk'])},"
        f"{rat(confidence['total_risk'])}⟩,"
        f"⟨{interval(profile['domain'])},{affine(profile['exact_output'])},"
        f"{interval(profile['computed_enclosure'])},{interval(profile['certified_enclosure'])},"
        f"{text(profile['pushforward_digest'])}⟩⟩"
    )
    request_literal = (
        f"⟨{text(request['source'])},{rat(request['end_to_end_upper'])},"
        f"{rat(request['total_risk_upper'])}⟩"
    )
    law_projection = law_document["projection"]
    law_literal = (
        f"⟨{text(law_document['origin'])},{strings(law_document['assumptions'])},"
        f"{text(law_projection['family'])},{strings(law_projection['model_premises'])}⟩"
    )
    push_projection = push_document["projection"]
    push_literal = (
        f"⟨{text(push_document['origin'])},{strings(push_document['assumptions'])},"
        f"{text(push_projection['law_digest'])},{interval(push_projection['domain'])},"
        f"{affine(push_projection['exact_output'])},"
        f"{interval(push_projection['computed_enclosure'])}⟩"
    )

    def checked(proposition: str) -> str:
        return kernel_decision(proposition, "UQ_FORWARD_NATIVE_CHECK_FALSE")

    source_digest = raw_digest(certificate.source)
    law_digest = raw_digest(certificate.law)
    push_digest = raw_digest(certificate.push)
    wire_bytes = min(limits.bytes, NATIVE_BYTE_CAP)
    return f'''import {CONFIDENCE_MODULE}
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SciCert.UQForwardInput
open MeasureTheory
open SciCert.UQ SciCert.UQ.ForwardSource

def packet : Packet := {packet_literal}
def requested : Request := {request_literal}
def lawArtifact : LawArtifact := {law_literal}
def pushArtifact : PushArtifact := {push_literal}
def sourceBytes : List UInt8 := {byte_source(certificate.source)}
def requestBytes : List UInt8 := {byte_source(certificate.request)}
def lawBytes : List UInt8 := {byte_source(certificate.law)}
def pushBytes : List UInt8 := {byte_source(certificate.push)}
def sourceDigest : String := {text(source_digest)}
def lawDigest : String := {text(law_digest)}
def pushDigest : String := {text(push_digest)}
def wireLimits : SciCert.Wire.Limits :=
  ⟨{wire_bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def reportedCombined : ℚ := {rat(certificate.combined_error)}
def reportedCertifiedLower : ℚ := {rat(certificate.certified_lower)}
def reportedCertifiedUpper : ℚ := {rat(certificate.certified_upper)}
def reportedProfile : ℚ := {rat(certificate.profile_bound)}
def reportedEnd : ℚ := {rat(certificate.end_to_end_bound)}

theorem source_packet : SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) sourceBytes wireLimits = some packet :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) sourceBytes wireLimits = some packet")}
theorem source_request : SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits = some requested :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits = some requested")}
theorem source_law : SciCert.Wire.Fields.decodeBytes decodeLawArtifact lawBytes wireLimits = some lawArtifact :=
  {checked("SciCert.Wire.Fields.decodeBytes decodeLawArtifact lawBytes wireLimits = some lawArtifact")}
theorem source_push : SciCert.Wire.Fields.decodeBytes (decodePushArtifact {bits}) pushBytes wireLimits = some pushArtifact :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodePushArtifact {bits}) pushBytes wireLimits = some pushArtifact")}
theorem source_identities : requested.sourceDigest = sourceDigest ∧
    packet.law.sourceDigest = lawDigest ∧ packet.profile.pushforwardDigest = pushDigest :=
  {checked("requested.sourceDigest = sourceDigest ∧ packet.law.sourceDigest = lawDigest ∧ packet.profile.pushforwardDigest = pushDigest")}
theorem law_projection : lawArtifact.Projects packet := {checked("lawArtifact.Projects packet")}
theorem push_projection : pushArtifact.Projects packet := {checked("pushArtifact.Projects packet")}
theorem numeric_witness : packet.Valid := {checked("packet.Valid")}
theorem request_accepts : requested.Accepts packet := {checked("requested.Accepts packet")}
theorem reported_combined : packet.channels.total = reportedCombined :=
  {checked("packet.channels.total = reportedCombined")}
theorem reported_certified : packet.profile.certified.lower = reportedCertifiedLower ∧
    packet.profile.certified.upper = reportedCertifiedUpper :=
  {checked("packet.profile.certified.lower = reportedCertifiedLower ∧ packet.profile.certified.upper = reportedCertifiedUpper")}
theorem reported_profile : max |min (packet.profile.output.slope * packet.profile.domain.lower + packet.profile.output.intercept)
    (packet.profile.output.slope * packet.profile.domain.upper + packet.profile.output.intercept)|
    |max (packet.profile.output.slope * packet.profile.domain.lower + packet.profile.output.intercept)
    (packet.profile.output.slope * packet.profile.domain.upper + packet.profile.output.intercept)| = reportedProfile :=
  {checked("max |min (packet.profile.output.slope * packet.profile.domain.lower + packet.profile.output.intercept) (packet.profile.output.slope * packet.profile.domain.upper + packet.profile.output.intercept)| |max (packet.profile.output.slope * packet.profile.domain.lower + packet.profile.output.intercept) (packet.profile.output.slope * packet.profile.domain.upper + packet.profile.output.intercept)| = reportedProfile")}
theorem reported_end : max |packet.profile.certified.lower| |packet.profile.certified.upper| = reportedEnd :=
  {checked("max |packet.profile.certified.lower| |packet.profile.certified.upper| = reportedEnd")}

def certificate : OriginalCertificate sourceBytes requestBytes lawBytes pushBytes wireLimits {bits}
    sourceDigest lawDigest pushDigest :=
  ⟨packet,requested,lawArtifact,pushArtifact,source_packet,source_request,source_law,source_push,
    source_identities.1,source_identities.2.1,source_identities.2.2,law_projection,push_projection,
    numeric_witness,request_accepts⟩
theorem original_meaning : Meaning sourceBytes requestBytes lawBytes pushBytes wireLimits {bits}
    sourceDigest lawDigest pushDigest := certificate.source_meaning
theorem conclusion : PushforwardConclusion packet := certificate.sound.2
theorem conditional_joint_failure : ConfidenceComposition.JointFailureBound packet.confidence :=
  ConfidenceComposition.OriginalCertificate.joint_failure_bound certificate

#print axioms SciCert.UQForwardInput.source_packet
#print axioms SciCert.UQForwardInput.source_request
#print axioms SciCert.UQForwardInput.source_law
#print axioms SciCert.UQForwardInput.source_push
#print axioms SciCert.UQForwardInput.source_identities
#print axioms SciCert.UQForwardInput.law_projection
#print axioms SciCert.UQForwardInput.push_projection
#print axioms SciCert.UQForwardInput.numeric_witness
#print axioms SciCert.UQForwardInput.request_accepts
#print axioms SciCert.UQForwardInput.reported_combined
#print axioms SciCert.UQForwardInput.reported_certified
#print axioms SciCert.UQForwardInput.reported_profile
#print axioms SciCert.UQForwardInput.reported_end
#print axioms SciCert.UQForwardInput.original_meaning
#print axioms SciCert.UQForwardInput.conclusion
#print axioms SciCert.UQForwardInput.conditional_joint_failure
end SciCert.UQForwardInput
'''


def replay_uq_forward_source(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        installation: LeanInstallation,
        proof_source: str | Path | None = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Owned per-input native replay for resolved strict `forward/v2` bytes."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    certificate = forward_source_certificate(
        value, requested_claim=requested_claim, attachments=attachments, budget=budget)
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-uq-forward-") as directory:
            return replay_uq_forward_source(
                value, requested_claim=requested_claim, attachments=attachments,
                installation=installation, proof_source=Path(directory) / "Certificate.lean",
                budget=budget)
    forward_path = PACKAGE / "proofs/SciCert/UQ/ForwardSource.lean"
    transport_path = PACKAGE / "proofs/SciCert/UQ/Transport.lean"
    confidence_path = PACKAGE / "proofs/SciCert/UQ/ConfidenceComposition.lean"
    require(raw_digest(forward_path.read_bytes()) == FORWARD_SOURCE_DIGEST and
            raw_digest(transport_path.read_bytes()) == TRANSPORT_DIGEST and
            raw_digest(confidence_path.read_bytes()) == CONFIDENCE_DIGEST,
            "METHOD_SOURCE_CHANGED")
    generated = render_forward_source_certificate(certificate, budget.limits)
    evidence = check_owned_source(
        installation, NATIVE_MODULES, NATIVE_METHOD_AUDITS, NATIVE_INPUT_AUDITS,
        generated, proof_source, budget,
        helpers=[Path(__file__), PACKAGE / "core/lean_source.py", PACKAGE / "core/codec.py"])

    # Recheck every public identity and numeric output after native compilation.
    checked = forward_source_certificate(
        value, requested_claim=requested_claim, attachments=attachments, budget=budget)
    require(checked == certificate, "KERNEL_NUMERIC_BINDING")
    return {
        "format": FORWARD_REPLAY_FORMAT,
        **evidence,
        "source_result": certificate.result,
        "source_sha256": raw_digest(value),
        "request_sha256": raw_digest(requested_claim),
        "attachment_sha256": {
            "input-law/v2": raw_digest(certificate.law),
            "pushforward/v2": raw_digest(certificate.push),
        },
        "transport_source_sha256": TRANSPORT_DIGEST,
        "forward_source_sha256": FORWARD_SOURCE_DIGEST,
        "confidence_source_sha256": CONFIDENCE_DIGEST,
        "native_mode": "forward/v2",
        "unsupported_native_modes": ["robust-global-dual/v2"],
        "native_original_byte_decoding_established": True,
        "native_declaration_projection_established": True,
        "native_raw_sha256_computed": False,
        "host_raw_sha256_binding_in_tcb": True,
        "native_unresolved_channel_coercion": False,
        "kernel_json_source_correspondence_established": True,
        "kernel_separate_request_correspondence_established": True,
        "kernel_scope": list(FORWARD_KERNEL_SCOPE),
        "source_mathematical_premises_established": False,
        "empirical_qualification": "NOT_ESTABLISHED",
        "physical_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        "production_admitted": False,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
    }



@dataclass(frozen=True)
class PosteriorSourceCertificate:
    """Host-captured posterior bytes and independently checked numeric outputs."""

    source: bytes
    request: bytes
    law: bytes
    likelihood: bytes
    result: dict[str, Any]
    combined_error: Fraction
    normalizer_transport_bound: Fraction
    profile_bound: Fraction
    end_to_end_bound: Fraction
    exact_posterior_expectation: Fraction
    approximate_posterior_expectation: Fraction


def posterior_source_certificate(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        budget: Budget | None = None) -> PosteriorSourceCertificate:
    """Check a complete native continuous-posterior candidate before rendering."""
    budget = budget or Budget()
    result = verify_uq_source(value, requested_claim=requested_claim,
                              attachments=attachments, budget=budget)
    require(result["mode"] == "continuous-posterior/v2", "UNSUPPORTED_UQ_NATIVE_MODE",
            "Owned native posterior replay supports only continuous-posterior/v2")
    require(result["status"] == "BOUND_VERIFIED" and not result["unresolved_channels"],
            "UQ_NATIVE_UNRESOLVED_CHANNELS",
            "Native posterior replay never coerces null channel bounds to zero")
    document = ingress(value, budget.limits)
    request = ingress(requested_claim, budget.limits)
    profile = document["profile"]
    law_digest = document["law"]["source_digest"]
    likelihood_digest = profile["likelihood_digest"]
    require(isinstance(attachments, Mapping), "UQ_SOURCE_ATTACHMENTS_REQUIRED")
    law_raw = attachments.get(law_digest)
    likelihood_raw = attachments.get(likelihood_digest)
    require(type(law_raw) is bytes and type(likelihood_raw) is bytes,
            "UQ_SOURCE_ATTACHMENT_MISSING")

    # Cryptographic identity is deliberately host-side; Lean receives these
    # exact byte arrays and independently proves their semantic identities.
    require(raw_digest(value) == request["source"] == result["source_sha256"],
            "KERNEL_SOURCE_BINDING")
    require(raw_digest(requested_claim) == result["request_sha256"],
            "KERNEL_REQUEST_BINDING")
    require(raw_digest(law_raw) == law_digest == profile["prior_digest"] and
            raw_digest(likelihood_raw) == likelihood_digest,
            "KERNEL_ATTACHMENT_BINDING")
    require(all(raw_digest(raw) == entry["digest"]
                for raw, entry in zip((law_raw, likelihood_raw),
                                      result["source_artifacts"], strict=True)),
            "KERNEL_ATTACHMENT_BINDING")

    total = Fraction(0)
    for name in sorted(CHANNEL_NAMES):
        bound = document["channels"][name]["bound"]
        require(bound is not None, "UQ_NATIVE_UNRESOLVED_CHANNELS")
        total += _nonnegative(bound, "UQ_CHANNEL_BOUND")
    require(total == result["combined_error"] == result["combined_numerical_error"],
            "KERNEL_NUMERIC_BINDING")
    exact_z = rational(profile["exact_normalizer"])
    approximate_z = rational(profile["approximate_normalizer"])
    lower = rational(profile["normalizer_lower"])
    epsilon = _nonnegative(profile["likelihood_error"], "LIKELIHOOD_ERROR")
    test_bound = _nonnegative(profile["test_bound"], "POSTERIOR_TEST_BOUND")
    exact_a = rational(profile["exact_unnormalized_expectation"])
    approximate_a = rational(profile["approximate_unnormalized_expectation"])
    approximation = _nonnegative(profile["approximation_error"], "POSTERIOR_APPROXIMATION")
    require(lower > 0 and lower <= exact_z and lower <= approximate_z,
            "POSTERIOR_NORMALIZER")
    require(abs(exact_z - approximate_z) <= epsilon and
            abs(exact_a - approximate_a) <= test_bound * epsilon and
            abs(approximate_a) <= test_bound * approximate_z,
            "KERNEL_NUMERIC_BINDING")
    mathematical = 2 * test_bound * epsilon / lower
    profile_bound = mathematical + approximation
    end_to_end = profile_bound + total
    exact_expectation = exact_a / exact_z
    approximate_expectation = approximate_a / approximate_z
    require(mathematical == result["normalizer_transport_bound"] and
            profile_bound == result["profile_bound"] and
            end_to_end == result["end_to_end_bound"] ==
                rational(profile["end_to_end_bound"]) and
            exact_expectation == result["exact_posterior_expectation"] and
            approximate_expectation == result["approximate_posterior_expectation"],
            "KERNEL_NUMERIC_BINDING")
    require(end_to_end <= _nonnegative(request["end_to_end_upper"], "UQ_REQUEST_BOUND") and
            result["total_risk"] <= probability(request["total_risk_upper"]),
            "KERNEL_REQUEST_BINDING")
    for raw in (value, requested_claim, law_raw, likelihood_raw):
        require(len(raw) <= min(budget.limits.bytes, NATIVE_BYTE_CAP), "BYTE_LIMIT")
    return PosteriorSourceCertificate(
        source=value, request=requested_claim, law=law_raw, likelihood=likelihood_raw,
        result=result, combined_error=total, normalizer_transport_bound=mathematical,
        profile_bound=profile_bound, end_to_end_bound=end_to_end,
        exact_posterior_expectation=exact_expectation,
        approximate_posterior_expectation=approximate_expectation)


def render_posterior_source_certificate(
        certificate: PosteriorSourceCertificate, limits: Limits | None = None) -> str:
    """Render a closed per-input posterior original-byte proof."""
    limits = limits or Limits()
    document = ingress(certificate.source, limits)
    request = ingress(certificate.request, limits)
    law_document = ingress(certificate.law, limits)
    likelihood_document = ingress(certificate.likelihood, limits)
    bits = min(limits.input_integer_bits, 4096)

    def rat(value: Any) -> str:
        value = rational(value, bits) if type(value) is str else value
        require(type(value) is Fraction, "UQ_NATIVE_LITERAL_RATIONAL")
        return f"(({value.numerator}:ℚ)/{value.denominator})"

    def text(value: Any) -> str:
        require(type(value) is str, "UQ_NATIVE_LITERAL_STRING")
        return json.dumps(value, ensure_ascii=True)

    def strings(values: Any) -> str:
        require(type(values) is list and all(type(value) is str for value in values),
                "UQ_NATIVE_LITERAL_STRINGS")
        return "[" + ",".join(text(value) for value in values) + "]"

    def interval(value: Any) -> str:
        return f"⟨{rat(value['lower'])},{rat(value['upper'])}⟩"

    def channel(value: Any) -> str:
        bound = "none" if value["bound"] is None else f"(some {rat(value['bound'])})"
        return f"⟨{bound},{text(value['basis'])}⟩"

    law = document["law"]
    channels = document["channels"]
    confidence = document["confidence"]
    profile = document["profile"]
    packet_literal = (
        f"⟨⟨{text(law['family'])},{text(law['source_digest'])},"
        f"{strings(law['model_premises'])}⟩,"
        f"⟨{channel(channels['distribution'])},{channel(channels['sampling'])},"
        f"{channel(channels['discretization'])},{channel(channels['solver'])},"
        f"{channel(channels['surrogate'])},{channel(channels['numerical'])}⟩,"
        f"⟨{rat(confidence['statistical_risk'])},{rat(confidence['numerical_failure_risk'])},"
        f"{rat(confidence['total_risk'])}⟩,"
        f"⟨{interval(profile['domain'])},{text(profile['prior_digest'])},"
        f"{text(profile['likelihood_digest'])},{rat(profile['exact_normalizer'])},"
        f"{rat(profile['approximate_normalizer'])},{rat(profile['normalizer_lower'])},"
        f"{rat(profile['likelihood_error'])},{rat(profile['test_bound'])},"
        f"{rat(profile['exact_unnormalized_expectation'])},"
        f"{rat(profile['approximate_unnormalized_expectation'])},"
        f"{rat(profile['approximation_error'])},{rat(profile['end_to_end_bound'])}⟩⟩"
    )
    request_literal = (
        f"⟨{text(request['source'])},{rat(request['end_to_end_upper'])},"
        f"{rat(request['total_risk_upper'])}⟩"
    )
    law_projection = law_document["projection"]
    law_literal = (
        f"⟨{text(law_document['origin'])},{strings(law_document['assumptions'])},"
        f"{text(law_projection['family'])},{strings(law_projection['model_premises'])}⟩"
    )
    likelihood_projection = likelihood_document["projection"]
    likelihood_literal = (
        f"⟨{text(likelihood_document['origin'])},{strings(likelihood_document['assumptions'])},"
        f"{text(likelihood_projection['prior_digest'])},{interval(likelihood_projection['domain'])},"
        f"{rat(likelihood_projection['exact_normalizer'])},"
        f"{rat(likelihood_projection['approximate_normalizer'])},"
        f"{rat(likelihood_projection['exact_unnormalized_expectation'])},"
        f"{rat(likelihood_projection['approximate_unnormalized_expectation'])}⟩"
    )

    def checked(proposition: str) -> str:
        return kernel_decision(proposition, "UQ_POSTERIOR_NATIVE_CHECK_FALSE")

    source_digest = raw_digest(certificate.source)
    law_digest = raw_digest(certificate.law)
    likelihood_digest = raw_digest(certificate.likelihood)
    wire_bytes = min(limits.bytes, NATIVE_BYTE_CAP)
    realized = likelihood_document["format"] == AFFINE_LIKELIHOOD_FORMAT
    native_module = AFFINE_POSTERIOR_MODULE if realized else POSTERIOR_SOURCE_MODULE
    reference_source = ""
    if realized:
        realization = likelihood_document["realization"]
        curves = [f"⟨{rat(realization[name]['slope'])},{rat(realization[name]['intercept'])}⟩"
                  for name in ("exact_likelihood", "approximate_likelihood", "observable")]
        literal = "⟨" + ",".join([*curves, rat(realization["computed"])]) + "⟩"
        decode_claim = (f"SciCert.Wire.Fields.decodeBytes (AffinePosteriorRealization.decode {bits}) "
                        "likelihoodBytes wireLimits = some realization")
        checks = "AffinePosteriorRealization.Checks packet realization"
        reference_source = f"""
def realization : AffinePosteriorRealization.Realization := {literal}
theorem realization_decoded : {decode_claim} := {checked(decode_claim)}
theorem realization_checks : {checks} := {checked(checks)}
theorem original_affine_application :
    ({decode_claim}) ∧ AffinePosteriorRealization.Applied packet realization :=
  AffinePosteriorRealization.original_application certificate realization realization_decoded realization_checks
""" + "\n".join(f"#print axioms {name}" for name in AFFINE_POSTERIOR_INPUT_AUDITS)

    return f'''import {native_module}
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SciCert.UQPosteriorInput
open MeasureTheory
open SciCert.UQ SciCert.UQ.PosteriorSource
open SciCert.UQ.ForwardSource (LawArtifact decodeLawArtifact)

def packet : Packet := {packet_literal}
def requested : Request := {request_literal}
def lawArtifact : LawArtifact := {law_literal}
def likelihoodArtifact : LikelihoodArtifact := {likelihood_literal}
def sourceBytes : List UInt8 := {byte_source(certificate.source)}
def requestBytes : List UInt8 := {byte_source(certificate.request)}
def lawBytes : List UInt8 := {byte_source(certificate.law)}
def likelihoodBytes : List UInt8 := {byte_source(certificate.likelihood)}
def sourceDigest : String := {text(source_digest)}
def lawDigest : String := {text(law_digest)}
def likelihoodDigest : String := {text(likelihood_digest)}
def wireLimits : SciCert.Wire.Limits :=
  ⟨{wire_bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def reportedCombined : ℚ := {rat(certificate.combined_error)}
def reportedMathematical : ℚ := {rat(certificate.normalizer_transport_bound)}
def reportedProfile : ℚ := {rat(certificate.profile_bound)}
def reportedEnd : ℚ := {rat(certificate.end_to_end_bound)}
def reportedExact : ℚ := {rat(certificate.exact_posterior_expectation)}
def reportedApproximate : ℚ := {rat(certificate.approximate_posterior_expectation)}

theorem source_packet : SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) sourceBytes wireLimits = some packet :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) sourceBytes wireLimits = some packet")}
theorem source_request : SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits = some requested :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits = some requested")}
theorem source_law : SciCert.Wire.Fields.decodeBytes decodeLawArtifact lawBytes wireLimits = some lawArtifact :=
  {checked("SciCert.Wire.Fields.decodeBytes decodeLawArtifact lawBytes wireLimits = some lawArtifact")}
theorem source_likelihood : SciCert.Wire.Fields.decodeBytes (decodeLikelihoodArtifact {bits}) likelihoodBytes wireLimits = some likelihoodArtifact :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodeLikelihoodArtifact {bits}) likelihoodBytes wireLimits = some likelihoodArtifact")}
theorem source_identities : requested.sourceDigest = sourceDigest ∧
    packet.law.sourceDigest = lawDigest ∧ packet.profile.priorDigest = lawDigest ∧
    packet.profile.likelihoodDigest = likelihoodDigest :=
  {checked("requested.sourceDigest = sourceDigest ∧ packet.law.sourceDigest = lawDigest ∧ packet.profile.priorDigest = lawDigest ∧ packet.profile.likelihoodDigest = likelihoodDigest")}
theorem law_projection : LawProjection lawArtifact packet :=
  {checked("LawProjection lawArtifact packet")}
theorem likelihood_projection : likelihoodArtifact.Projects packet :=
  {checked("likelihoodArtifact.Projects packet")}
theorem numeric_witness : packet.Valid := {checked("packet.Valid")}
theorem request_accepts : requested.Accepts packet := {checked("requested.Accepts packet")}
theorem reported_combined : packet.channels.total = reportedCombined :=
  {checked("packet.channels.total = reportedCombined")}
theorem reported_mathematical : 2 * packet.profile.testBound * packet.profile.likelihoodError /
    packet.profile.normalizerLower = reportedMathematical :=
  {checked("2 * packet.profile.testBound * packet.profile.likelihoodError / packet.profile.normalizerLower = reportedMathematical")}
theorem reported_profile : 2 * packet.profile.testBound * packet.profile.likelihoodError /
    packet.profile.normalizerLower + packet.profile.approximationError = reportedProfile :=
  {checked("2 * packet.profile.testBound * packet.profile.likelihoodError / packet.profile.normalizerLower + packet.profile.approximationError = reportedProfile")}
theorem reported_end : packet.profile.endToEndBound = reportedEnd :=
  {checked("packet.profile.endToEndBound = reportedEnd")}
theorem reported_exact : packet.profile.exactUnnormalizedExpectation /
    packet.profile.exactNormalizer = reportedExact :=
  {checked("packet.profile.exactUnnormalizedExpectation / packet.profile.exactNormalizer = reportedExact")}
theorem reported_approximate : packet.profile.approximateUnnormalizedExpectation /
    packet.profile.approximateNormalizer = reportedApproximate :=
  {checked("packet.profile.approximateUnnormalizedExpectation / packet.profile.approximateNormalizer = reportedApproximate")}

def certificate : OriginalCertificate sourceBytes requestBytes lawBytes likelihoodBytes wireLimits {bits}
    sourceDigest lawDigest likelihoodDigest :=
  ⟨packet,requested,lawArtifact,likelihoodArtifact,source_packet,source_request,source_law,
    source_likelihood,source_identities.1,source_identities.2.1,source_identities.2.2.1,
    source_identities.2.2.2,law_projection,likelihood_projection,numeric_witness,request_accepts⟩
theorem original_meaning : Meaning sourceBytes requestBytes lawBytes likelihoodBytes wireLimits {bits}
    sourceDigest lawDigest likelihoodDigest := certificate.source_meaning
theorem conclusion : PosteriorConclusion packet := certificate.sound.2

#print axioms SciCert.UQPosteriorInput.source_packet
#print axioms SciCert.UQPosteriorInput.source_request
#print axioms SciCert.UQPosteriorInput.source_law
#print axioms SciCert.UQPosteriorInput.source_likelihood
#print axioms SciCert.UQPosteriorInput.source_identities
#print axioms SciCert.UQPosteriorInput.law_projection
#print axioms SciCert.UQPosteriorInput.likelihood_projection
#print axioms SciCert.UQPosteriorInput.numeric_witness
#print axioms SciCert.UQPosteriorInput.request_accepts
#print axioms SciCert.UQPosteriorInput.reported_combined
#print axioms SciCert.UQPosteriorInput.reported_mathematical
#print axioms SciCert.UQPosteriorInput.reported_profile
#print axioms SciCert.UQPosteriorInput.reported_end
#print axioms SciCert.UQPosteriorInput.reported_exact
#print axioms SciCert.UQPosteriorInput.reported_approximate
#print axioms SciCert.UQPosteriorInput.original_meaning
#print axioms SciCert.UQPosteriorInput.conclusion
{reference_source}
end SciCert.UQPosteriorInput
'''


def replay_uq_posterior_source(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        installation: LeanInstallation,
        proof_source: str | Path | None = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Owned per-input native replay for resolved continuous-posterior/v2 bytes."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    certificate = posterior_source_certificate(
        value, requested_claim=requested_claim, attachments=attachments, budget=budget)
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-uq-posterior-") as directory:
            return replay_uq_posterior_source(
                value, requested_claim=requested_claim, attachments=attachments,
                installation=installation, proof_source=Path(directory) / "Certificate.lean",
                budget=budget)
    forward_path = PACKAGE / "proofs/SciCert/UQ/ForwardSource.lean"
    posterior_path = PACKAGE / "proofs/SciCert/UQ/PosteriorSource.lean"
    transport_path = PACKAGE / "proofs/SciCert/UQ/Transport.lean"
    require(raw_digest(forward_path.read_bytes()) == FORWARD_SOURCE_DIGEST and
            raw_digest(posterior_path.read_bytes()) == POSTERIOR_SOURCE_DIGEST and
            raw_digest(transport_path.read_bytes()) == TRANSPORT_DIGEST,
            "METHOD_SOURCE_CHANGED")
    realized = "realization" in certificate.result["source_artifacts"][1]
    modules, methods, inputs = POSTERIOR_NATIVE_MODULES, POSTERIOR_NATIVE_METHOD_AUDITS, POSTERIOR_NATIVE_INPUT_AUDITS
    if realized:
        method = PACKAGE / "proofs/SciCert/UQ/AffinePosteriorRealization.lean"
        require(raw_digest(method.read_bytes()) == AFFINE_POSTERIOR_DIGEST, "METHOD_SOURCE_CHANGED")
        modules = [*modules, AFFINE_POSTERIOR_MODULE]
        methods = [*methods, *AFFINE_POSTERIOR_METHOD_AUDITS]
        inputs = [*inputs, *AFFINE_POSTERIOR_INPUT_AUDITS]
    generated = render_posterior_source_certificate(certificate, budget.limits)
    evidence = check_owned_source(
        installation, modules, methods, inputs, generated, proof_source, budget,
        helpers=[Path(__file__), PACKAGE / "core/lean_source.py", PACKAGE / "core/codec.py"])

    # Recheck every public identity and numeric output after native compilation.
    checked = posterior_source_certificate(
        value, requested_claim=requested_claim, attachments=attachments, budget=budget)
    require(checked == certificate, "KERNEL_NUMERIC_BINDING")
    return {
        "format": POSTERIOR_REPLAY_FORMAT,
        **evidence,
        "source_result": certificate.result,
        "source_sha256": raw_digest(value),
        "request_sha256": raw_digest(requested_claim),
        "attachment_sha256": {
            "input-law/v2": raw_digest(certificate.law),
            "likelihood/v2": raw_digest(certificate.likelihood),
        },
        "transport_source_sha256": TRANSPORT_DIGEST,
        "forward_source_sha256": FORWARD_SOURCE_DIGEST,
        "posterior_source_sha256": POSTERIOR_SOURCE_DIGEST,
        **({"affine_posterior_source_sha256": AFFINE_POSTERIOR_DIGEST,
            "native_affine_posterior_application_established": True} if realized else {}),
        "native_mode": "continuous-posterior/v2",
        "unsupported_native_modes": ["robust-global-dual/v2"],
        "native_original_byte_decoding_established": True,
        "native_declaration_projection_established": True,
        "native_raw_sha256_computed": False,
        "host_raw_sha256_binding_in_tcb": True,
        "native_unresolved_channel_coercion": False,
        "kernel_json_source_correspondence_established": True,
        "kernel_separate_request_correspondence_established": True,
        "kernel_scope": [*POSTERIOR_KERNEL_SCOPE,
                         *([AFFINE_POSTERIOR_KERNEL_SCOPE] if realized else [])],
        "source_mathematical_premises_established": False,
        "empirical_qualification": "NOT_ESTABLISHED",
        "physical_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        "production_admitted": False,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
    }



@dataclass(frozen=True)
class RobustSourceCertificate:
    """Host-captured robust bytes and independently checked numeric outputs."""

    source: bytes
    request: bytes
    law: bytes
    dual: bytes
    result: dict[str, Any]
    combined_error: Fraction
    dual_bound: Fraction
    end_to_end_upper: Fraction
    feasible_value: Fraction
    duality_gap: Fraction


def robust_source_certificate(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        budget: Budget | None = None) -> RobustSourceCertificate:
    """Check a complete native robust-global-dual candidate before rendering."""
    budget = budget or Budget()
    result = verify_uq_source(value, requested_claim=requested_claim,
                              attachments=attachments, budget=budget)
    require(result["mode"] == "robust-global-dual/v2", "UNSUPPORTED_UQ_NATIVE_MODE",
            "Owned native robust replay supports only robust-global-dual/v2")
    require(result["status"] == "BOUND_VERIFIED" and not result["unresolved_channels"],
            "UQ_NATIVE_UNRESOLVED_CHANNELS",
            "Native robust replay never coerces null channel bounds to zero")
    document = ingress(value, budget.limits)
    request = ingress(requested_claim, budget.limits)
    profile = document["profile"]
    law_digest = document["law"]["source_digest"]
    dual_digest = profile["dual_witness_digest"]
    require(isinstance(attachments, Mapping), "UQ_SOURCE_ATTACHMENTS_REQUIRED")
    law_raw = attachments.get(law_digest)
    dual_raw = attachments.get(dual_digest)
    require(type(law_raw) is bytes and type(dual_raw) is bytes,
            "UQ_SOURCE_ATTACHMENT_MISSING")

    # Raw cryptographic identity is host-side; Lean independently decodes these
    # exact byte arrays and proves all semantic identities and projections.
    require(raw_digest(value) == request["source"] == result["source_sha256"],
            "KERNEL_SOURCE_BINDING")
    require(raw_digest(requested_claim) == result["request_sha256"],
            "KERNEL_REQUEST_BINDING")
    require(raw_digest(law_raw) == law_digest and raw_digest(dual_raw) == dual_digest,
            "KERNEL_ATTACHMENT_BINDING")
    require(all(raw_digest(raw) == entry["digest"]
                for raw, entry in zip((law_raw, dual_raw),
                                      result["source_artifacts"], strict=True)),
            "KERNEL_ATTACHMENT_BINDING")

    total = Fraction(0)
    for name in sorted(CHANNEL_NAMES):
        bound = document["channels"][name]["bound"]
        require(bound is not None, "UQ_NATIVE_UNRESOLVED_CHANNELS")
        total += _nonnegative(bound, "UQ_CHANNEL_BOUND")
    require(total == result["combined_error"] == result["combined_numerical_error"],
            "KERNEL_NUMERIC_BINDING")
    confidence = document["confidence"]
    risk = probability(confidence["statistical_risk"]) + probability(
        confidence["numerical_failure_risk"])
    require(risk == probability(confidence["total_risk"]) == result["total_risk"],
            "KERNEL_NUMERIC_BINDING")

    lower, upper = _domain(profile["domain"])
    objective = _polynomial(profile["objective"], 2)
    moment = _polynomial(profile["moment"], 1)
    dual = _fields(profile["dual"], {"intercept", "slope"})
    intercept, slope = rational(dual["intercept"]), rational(dual["slope"])
    residual = [
        intercept + slope * moment[0] - objective[0],
        slope * moment[1] - objective[1],
        -objective[2],
    ]
    minimum_point, minimum_value = _quadratic_minimum_on_interval(residual, lower, upper)
    require(minimum_value >= 0 and
            result["robust_dual"]["residual_minimum"] == {"point": minimum_point, "value": minimum_value},
            "KERNEL_NUMERIC_BINDING")
    target, primal = rational(profile["moment_target"]), rational(profile["primal_point"])
    require(lower <= primal <= upper, "KERNEL_NUMERIC_BINDING")
    require(_evaluate(moment, primal) == target, "KERNEL_NUMERIC_BINDING")
    feasible = _evaluate(objective, primal)
    dual_bound = intercept + slope * target
    gap = dual_bound - feasible
    end_to_end = dual_bound + total
    require(feasible == rational(profile["feasible_value"]) == result["feasible_value"] and
            dual_bound == rational(profile["dual_bound"]) == result["profile_bound"] and
            feasible <= dual_bound and gap >= 0 and
            gap == rational(profile["duality_gap"]) == result["duality_gap"] and
            end_to_end == rational(profile["end_to_end_upper"]) ==
                result["end_to_end_bound"] and
            result["global_residual_minimum_checked"] is True,
            "KERNEL_NUMERIC_BINDING")
    require(profile["scope"] == "global", "KERNEL_NUMERIC_BINDING")
    require(end_to_end <= _nonnegative(request["end_to_end_upper"], "UQ_REQUEST_BOUND") and
            risk <= probability(request["total_risk_upper"]),
            "KERNEL_REQUEST_BINDING")
    for raw in (value, requested_claim, law_raw, dual_raw):
        require(len(raw) <= min(budget.limits.bytes, NATIVE_BYTE_CAP), "BYTE_LIMIT")
    return RobustSourceCertificate(
        source=value, request=requested_claim, law=law_raw, dual=dual_raw,
        result=result, combined_error=total, dual_bound=dual_bound,
        end_to_end_upper=end_to_end, feasible_value=feasible, duality_gap=gap)


def render_robust_source_certificate(
        certificate: RobustSourceCertificate, limits: Limits | None = None) -> str:
    """Render a closed per-input robust original-byte proof."""
    limits = limits or Limits()
    document = ingress(certificate.source, limits)
    request = ingress(certificate.request, limits)
    law_document = ingress(certificate.law, limits)
    dual_document = ingress(certificate.dual, limits)
    bits = min(limits.input_integer_bits, 4096)

    def rat(value: Any) -> str:
        return _native_rational(value, bits)

    def text(value: Any) -> str:
        return _native_text(value)

    def strings(values: Any) -> str:
        return _native_strings(values)

    def interval(value: Any) -> str:
        return _native_interval(value, bits)

    def affine(value: Any) -> str:
        return _native_affine(value, bits)

    def quadratic(value: Any) -> str:
        require(type(value) is list and len(value) == 3, "UQ_NATIVE_LITERAL_QUADRATIC")
        return f"⟨{rat(value[0])},{rat(value[1])},{rat(value[2])}⟩"

    def moment(value: Any) -> str:
        require(type(value) is list and len(value) == 2, "UQ_NATIVE_LITERAL_AFFINE")
        # Wire order is [constant, linear]; Affine stores slope then intercept.
        return f"⟨{rat(value[1])},{rat(value[0])}⟩"

    profile = document["profile"]
    packet_literal = (
        f"⟨{_native_common_literals(document, bits)},"
        f"⟨{interval(profile['domain'])},{quadratic(profile['objective'])},"
        f"{moment(profile['moment'])},{affine(profile['dual'])},"
        f"{rat(profile['moment_target'])},{rat(profile['primal_point'])},"
        f"{rat(profile['feasible_value'])},{rat(profile['dual_bound'])},"
        f"{rat(profile['duality_gap'])},{rat(profile['end_to_end_upper'])},"
        f"{text(profile['dual_witness_digest'])}⟩⟩"
    )
    request_literal = (
        f"⟨{text(request['source'])},{rat(request['end_to_end_upper'])},"
        f"{rat(request['total_risk_upper'])}⟩"
    )
    law_projection = law_document["projection"]
    law_literal = (
        f"⟨{text(law_document['origin'])},{strings(law_document['assumptions'])},"
        f"{text(law_projection['family'])},{strings(law_projection['model_premises'])}⟩"
    )
    dual_projection = dual_document["projection"]
    dual_literal = (
        f"⟨{text(dual_document['origin'])},{strings(dual_document['assumptions'])},"
        f"{text(dual_projection['law_digest'])},{interval(dual_projection['domain'])},"
        f"{quadratic(dual_projection['objective'])},{moment(dual_projection['moment'])},"
        f"{affine(dual_projection['dual'])}⟩"
    )

    def checked(proposition: str) -> str:
        return kernel_decision(proposition, "UQ_ROBUST_NATIVE_CHECK_FALSE")

    source_digest = raw_digest(certificate.source)
    law_digest = raw_digest(certificate.law)
    dual_digest = raw_digest(certificate.dual)
    wire_bytes = min(limits.bytes, NATIVE_BYTE_CAP)
    return f'''import SciCert.UQ.RobustSource
set_option maxRecDepth 10000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SciCert.UQRobustInput
open MeasureTheory
open SciCert.UQ SciCert.UQ.RobustSource
open SciCert.UQ.ForwardSource (LawArtifact decodeLawArtifact)

def packet : Packet := {packet_literal}
def requested : Request := {request_literal}
def lawArtifact : LawArtifact := {law_literal}
def dualArtifact : DualArtifact := {dual_literal}
def sourceBytes : List UInt8 := {byte_source(certificate.source)}
def requestBytes : List UInt8 := {byte_source(certificate.request)}
def lawBytes : List UInt8 := {byte_source(certificate.law)}
def dualBytes : List UInt8 := {byte_source(certificate.dual)}
def sourceDigest : String := {text(source_digest)}
def lawDigest : String := {text(law_digest)}
def dualDigest : String := {text(dual_digest)}
def wireLimits : SciCert.Wire.Limits :=
  ⟨{wire_bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def reportedCombined : ℚ := {rat(certificate.combined_error)}
def reportedDual : ℚ := {rat(certificate.dual_bound)}
def reportedEnd : ℚ := {rat(certificate.end_to_end_upper)}
def reportedFeasible : ℚ := {rat(certificate.feasible_value)}
def reportedGap : ℚ := {rat(certificate.duality_gap)}

theorem source_packet : SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) sourceBytes wireLimits = some packet :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodePacket {bits}) sourceBytes wireLimits = some packet")}
theorem source_request : SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits = some requested :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodeRequest {bits}) requestBytes wireLimits = some requested")}
theorem source_law : SciCert.Wire.Fields.decodeBytes decodeLawArtifact lawBytes wireLimits = some lawArtifact :=
  {checked("SciCert.Wire.Fields.decodeBytes decodeLawArtifact lawBytes wireLimits = some lawArtifact")}
theorem source_dual : SciCert.Wire.Fields.decodeBytes (decodeDualArtifact {bits}) dualBytes wireLimits = some dualArtifact :=
  {checked(f"SciCert.Wire.Fields.decodeBytes (decodeDualArtifact {bits}) dualBytes wireLimits = some dualArtifact")}
theorem source_identities : requested.sourceDigest = sourceDigest ∧
    packet.law.sourceDigest = lawDigest ∧ packet.profile.dualWitnessDigest = dualDigest :=
  {checked("requested.sourceDigest = sourceDigest ∧ packet.law.sourceDigest = lawDigest ∧ packet.profile.dualWitnessDigest = dualDigest")}
theorem law_projection : LawProjection lawArtifact packet :=
  {checked("LawProjection lawArtifact packet")}
theorem dual_projection : dualArtifact.Projects packet :=
  {checked("dualArtifact.Projects packet")}
theorem numeric_witness : packet.Valid := {checked("packet.Valid")}
theorem request_accepts : requested.Accepts packet := {checked("requested.Accepts packet")}
theorem reported_combined : packet.channels.total = reportedCombined :=
  {checked("packet.channels.total = reportedCombined")}
theorem reported_dual : packet.profile.dual.intercept +
    packet.profile.dual.slope * packet.profile.momentTarget = reportedDual :=
  {checked("packet.profile.dual.intercept + packet.profile.dual.slope * packet.profile.momentTarget = reportedDual")}
theorem reported_end : packet.profile.endToEndUpper = reportedEnd :=
  {checked("packet.profile.endToEndUpper = reportedEnd")}
theorem reported_feasible : packet.profile.feasibleValue = reportedFeasible :=
  {checked("packet.profile.feasibleValue = reportedFeasible")}
theorem reported_gap : packet.profile.dualBound - packet.profile.feasibleValue = reportedGap :=
  {checked("packet.profile.dualBound - packet.profile.feasibleValue = reportedGap")}

def certificate : OriginalCertificate sourceBytes requestBytes lawBytes dualBytes wireLimits {bits}
    sourceDigest lawDigest dualDigest :=
  ⟨packet,requested,lawArtifact,dualArtifact,source_packet,source_request,source_law,source_dual,
    source_identities.1,source_identities.2.1,source_identities.2.2,law_projection,dual_projection,
    numeric_witness,request_accepts⟩
theorem original_meaning : Meaning sourceBytes requestBytes lawBytes dualBytes wireLimits {bits}
    sourceDigest lawDigest dualDigest := certificate.source_meaning
theorem conclusion : RobustConclusion packet := certificate.sound.2

#print axioms SciCert.UQRobustInput.source_packet
#print axioms SciCert.UQRobustInput.source_request
#print axioms SciCert.UQRobustInput.source_law
#print axioms SciCert.UQRobustInput.source_dual
#print axioms SciCert.UQRobustInput.source_identities
#print axioms SciCert.UQRobustInput.law_projection
#print axioms SciCert.UQRobustInput.dual_projection
#print axioms SciCert.UQRobustInput.numeric_witness
#print axioms SciCert.UQRobustInput.request_accepts
#print axioms SciCert.UQRobustInput.reported_combined
#print axioms SciCert.UQRobustInput.reported_dual
#print axioms SciCert.UQRobustInput.reported_end
#print axioms SciCert.UQRobustInput.reported_feasible
#print axioms SciCert.UQRobustInput.reported_gap
#print axioms SciCert.UQRobustInput.original_meaning
#print axioms SciCert.UQRobustInput.conclusion
end SciCert.UQRobustInput
'''


def replay_uq_robust_source(
        value: bytes, *, requested_claim: bytes,
        attachments: Mapping[str, bytes] | None = None,
        installation: LeanInstallation,
        proof_source: str | Path | None = None,
        budget: Budget | None = None) -> dict[str, Any]:
    """Owned per-input native replay for resolved robust-global-dual/v2 bytes."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    certificate = robust_source_certificate(
        value, requested_claim=requested_claim, attachments=attachments, budget=budget)
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-uq-robust-") as directory:
            return replay_uq_robust_source(
                value, requested_claim=requested_claim, attachments=attachments,
                installation=installation, proof_source=Path(directory) / "Certificate.lean",
                budget=budget)
    forward_path = PACKAGE / "proofs/SciCert/UQ/ForwardSource.lean"
    robust_path = PACKAGE / "proofs/SciCert/UQ/RobustSource.lean"
    transport_path = PACKAGE / "proofs/SciCert/UQ/Transport.lean"
    require(raw_digest(forward_path.read_bytes()) == FORWARD_SOURCE_DIGEST and
            raw_digest(robust_path.read_bytes()) == ROBUST_SOURCE_DIGEST and
            raw_digest(transport_path.read_bytes()) == TRANSPORT_DIGEST,
            "METHOD_SOURCE_CHANGED")
    generated = render_robust_source_certificate(certificate, budget.limits)
    evidence = check_owned_source(
        installation, ROBUST_NATIVE_MODULES, ROBUST_NATIVE_METHOD_AUDITS,
        ROBUST_NATIVE_INPUT_AUDITS, generated, proof_source, budget,
        helpers=[Path(__file__), PACKAGE / "core/lean_source.py", PACKAGE / "core/codec.py"])

    # Recheck every public identity and numeric output after native compilation.
    checked = robust_source_certificate(
        value, requested_claim=requested_claim, attachments=attachments, budget=budget)
    require(checked == certificate, "KERNEL_NUMERIC_BINDING")
    return {
        "format": ROBUST_REPLAY_FORMAT,
        **evidence,
        "source_result": certificate.result,
        "source_sha256": raw_digest(value),
        "request_sha256": raw_digest(requested_claim),
        "attachment_sha256": {
            "input-law/v2": raw_digest(certificate.law),
            "dual-witness/v2": raw_digest(certificate.dual),
        },
        "transport_source_sha256": TRANSPORT_DIGEST,
        "forward_source_sha256": FORWARD_SOURCE_DIGEST,
        "robust_source_sha256": ROBUST_SOURCE_DIGEST,
        "native_mode": "robust-global-dual/v2",
        "unsupported_native_modes": [],
        "native_original_byte_decoding_established": True,
        "native_declaration_projection_established": True,
        "native_raw_sha256_computed": False,
        "host_raw_sha256_binding_in_tcb": True,
        "native_unresolved_channel_coercion": False,
        "kernel_json_source_correspondence_established": True,
        "kernel_separate_request_correspondence_established": True,
        "kernel_scope": list(ROBUST_KERNEL_SCOPE),
        "source_mathematical_premises_established": False,
        "law_objective_integrability_established": False,
        "law_moment_integrability_established": False,
        "fixed_law_moment_established": False,
        "empirical_qualification": "NOT_ESTABLISHED",
        "physical_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
        "production_admitted": False,
        "primitive_input_capture_in_host_tcb": True,
        "json_parameter_interpretation_in_host_tcb": False,
    }
