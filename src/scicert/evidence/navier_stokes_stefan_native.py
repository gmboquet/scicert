"""Optional per-input Lean replay for the bounded W52 numerical slice.

The host has already validated the original candidate and W46 observation
correspondence before this bridge is called.  Lean receives owned sparse rational
literals, not producer-supplied proof source.  It recomputes polynomial/PDE
records, ensemble predictions, allowances and agreement; JSON/CSV decoding,
source authentication, scientific review and physical qualification remain
outside this native profile.  A kernel rejection is never replaced by a host
calculation.
"""
from __future__ import annotations

import inspect
from pathlib import Path
import tempfile
from typing import Any

from .._vendor.geolean.navier_stokes_stefan_renderer import render_input_certificate as render_input_certificate
from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.lean_bridge import LeanInstallation
from ..core.owned_kernel import check_owned_source
from ..numerics.navier_stokes_stefan_certificates import verify_navier_stokes_stefan


BASE_MODULE = "SciCert.Flooding.NavierStokesStefan"
NATIVE_MODULE = "SciCert.Flooding.NavierStokesStefanNative"
MODULES = [BASE_MODULE, NATIVE_MODULE]
METHOD_AUDITS = [
    BASE_MODULE + ".SystemCertificate.sound",
    BASE_MODULE + ".ObservationCertificate.sound",
    BASE_MODULE + ".AcceptanceCertificate.sound",
    NATIVE_MODULE + ".ReplayCertificate.sound",
]
INPUT_AUDITS = [
    "SciCert.NavierStokesStefanInput.native_input_valid",
    "SciCert.NavierStokesStefanInput.native_replay",
    "SciCert.NavierStokesStefanInput.native_empirical_agreement",
    "SciCert.NavierStokesStefanInput.conclusion",
]
NATIVE_PROFILE = "w52-normalized-unit-cell-polynomial-pde-ensemble-prediction/v1"
REPORT_FORMAT = "scicert-w52-navier-stokes-stefan-native-replay/0.1"
PYTHON_CHECKED_SCOPE = (
    "Original candidate JSON interpretation and SHA-256 binding; W46 original-byte "
    "CSV decoding and typed-observation correspondence; publisher/provenance and "
    "review-record checks; observation identity, origin, partition and QOI labels; "
    "physical qualification; independent external review; coverage, cross-pilot "
    "and full-portfolio authority. Lean does not establish universal "
    "Navier--Stokes/Stefan validity or original-byte JSON/CSV semantics."
)


def _expected(
    candidate: dict[str, Any], fresh: dict[str, Any], budget: Budget,
) -> list[dict[str, Any]]:
    numerical = []
    for scenario in candidate["uq"]["scenarios"]:
        record = verify_navier_stokes_stefan(scenario["candidate"], budget=budget)
        require(record["classical_solution_verified"] is True, "W52_NATIVE_PDE_REQUIRED")
        numerical.append(record)
    return numerical


def _native_text(value: str) -> str:
    text = value.encode("ascii", "backslashreplace").decode("ascii")
    return "".join(
        character if 32 <= ord(character) <= 126
        else character.encode("unicode_escape").decode("ascii")
        for character in text
    )


def _sanitize(value: Any) -> Any:
    volatile = {
        "elapsed_seconds", "compilation_origin", "freshly_compiled",
        "fresh_compilations", "origin",
    }
    if type(value) is dict:
        return {key: _sanitize(child) for key, child in value.items() if key not in volatile}
    if type(value) is list:
        return [_sanitize(child) for child in value]
    if type(value) is str:
        if "\n" in value or "\r" in value:
            return [_native_text(line) for line in value.splitlines()]
        return _native_text(value)
    require(value is None or type(value) in (bool, int), "W52_NATIVE_REPORT")
    return value


def replay_native(
    candidate_raw: bytes, candidate: dict[str, Any], fresh: dict[str, Any],
    installation: LeanInstallation, *, budget: Budget, proof_source: Any = None,
    expected_predictions: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Compile and audit a fresh per-input proof; never fall back after rejection."""
    require(type(installation) is LeanInstallation, "W52_NATIVE_BACKEND")
    require(type(candidate_raw) is bytes, "BYTE_INPUT_REQUIRED")
    numerical = _expected(candidate, fresh, budget)
    expected_fresh = fresh if expected_predictions is None else {
        **fresh, "predictions": expected_predictions,
    }
    generated = render_input_certificate(candidate, expected_fresh, numerical)
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-w52-native-") as folder:
            return replay_native(
                candidate_raw, candidate, fresh, installation, budget=budget,
                proof_source=Path(folder) / "Certificate.lean",
                expected_predictions=expected_predictions,
            )
    evidence = check_owned_source(
        installation, MODULES, METHOD_AUDITS, INPUT_AUDITS, generated,
        proof_source, budget, helpers=[
            Path(__file__), Path(inspect.getfile(render_input_certificate)),
            Path(inspect.getfile(verify_navier_stokes_stefan)),
        ],
    )
    require(
        evidence["accepted"] is True and evidence["kernel_checked"] is True
        and evidence["per_input_kernel_proof"] is True
        and set(evidence["input_audits"]) == set(INPUT_AUDITS)
        and set(evidence["method_audits"]) == set(METHOD_AUDITS)
        and all(
            row["passed"] is True and "sorryAx" not in row["axioms"]
            for audits in (evidence["input_audits"], evidence["method_audits"])
            for row in audits.values()
        ),
        "W52_NATIVE_REPLAY",
    )
    report = {
        "format": REPORT_FORMAT,
        **evidence,
        "native_profile": NATIVE_PROFILE,
        "candidate_sha256": raw_digest(candidate_raw),
        "candidate_set_sha256": fresh["candidate_set_sha256"],
        "retained_kernel_environment_sha256": candidate["kernel"]["environment_digest"],
        "native_proof_environment_sha256": evidence["proof_environment"]["manifest_sha256"],
        "environment_identity_required_to_match_retained": False,
        "candidate_set_native_replay_established": True,
        "native_polynomial_pde_replay_established": True,
        "native_prediction_uq_replay_established": True,
        "native_empirical_agreement_replay_established": True,
        "original_candidate_bytes_bound": True,
        "original_candidate_json_decoded_in_lean": False,
        "original_observation_csv_decoded_in_lean": False,
        "host_fallback_used": False,
        "environment_trust_used_as_evidence": False,
        "expected_numerical": numerical,
        "expected_predictions": expected_fresh["predictions"],
        "expected_empirical_agreement": fresh["empirical_agreement"],
        "scientific_acceptance_required_by_kernel": False,
        "physical_validation_established": False,
        "universal_navier_stokes_stefan_validity_established": False,
        "production_admitted": False,
        "python_checked_scope": PYTHON_CHECKED_SCOPE,
    }
    return decode(canonical(_sanitize(report), budget.limits), budget.limits)


__all__ = [
    "INPUT_AUDITS", "METHOD_AUDITS", "MODULES", "NATIVE_PROFILE",
    "PYTHON_CHECKED_SCOPE", "REPORT_FORMAT", "render_input_certificate", "replay_native",
]
