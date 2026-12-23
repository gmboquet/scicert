"""Release-candidate evidence checks; development success is not qualification."""
from __future__ import annotations

import re
from typing import Any

from ..core.errors import require


MANDATORY_NATIVE_SUITE = "mandatory-kernel-and-native-release"
_IDENTITY = re.compile(r"sha256:[0-9a-f]{64}")
REQUIRED_GENERAL_PROFILES = {
    "solver/v1", "fem-p1/v1", "dynamics/v1", "dynamics/v2", "dynamics/v3",
    "dynamics/v4", "dynamics/v5", "dynamics/v6", "dynamics/v7", "coupling/v1", "coupling/v2", "coupling/v3",
    "reduction/v1", "long-horizon/v1", "long-horizon/v2", "equilibrated-flux-p1/v1",
    "equilibrated-flux-p1-tensor/v1", "navier-stokes-stefan/v1",
    "navier-stokes-stefan-real/v1", "reviewed-real-validation/v1", "statistics/v1",
    "adaptive-statistical-composition/v1", "proxy-dependence/v1", "chronology-inference/v1", "historical-uq/v1", "chronology-observations/v1", "fossil-observations/v1", "historical-identification/v1", "scientific-chain/v1", "uq/v1", "uq-source/v2",
    "validation/v1", "real-validation/v1", "interval-validation/v1", "transport/v1",
    "public-target-transport/v1", "bounded-iid/v1", "proof-program/v1",
    "model-proof-program/v1", "fem-energy/v1", "fem-refinement/v1", "fem-transfer/v1",
    "fem-operator-transfer/v1", "fem-functional-transfer/v1", "fem-galerkin-transfer/v1",
    "fem-refinement-error/v1", "fem-refinement-family/v1",
}


def distribution_profile_digests(registry: Any) -> dict[str, str]:
    """Read the full profile-to-contract map from a release registry."""
    code = "DISTRIBUTION_PROFILE_CONTRACTS"
    require(type(registry) is dict, code)
    profiles = registry.get("general_profiles")
    contracts = registry.get("general_profile_contracts")
    components = registry.get("components")
    require(type(profiles) is dict and type(contracts) is dict and type(components) is dict
            and REQUIRED_GENERAL_PROFILES <= profiles.keys() and contracts.keys() == profiles.keys()
            and all(type(profile) is str and profile for profile in profiles),
            code)
    digests = {}
    for profile, resource in sorted(contracts.items()):
        require(type(resource) is str and resource in components, code, profile)
        identity = components[resource]
        require(type(identity) is str and _IDENTITY.fullmatch(identity), code, profile)
        digests[profile] = identity
    return digests


def distribution_candidate_identity(value: Any) -> dict[str, Any]:
    require(type(value) is dict and set(value) == {
        "source_digest", "build_digest", "registry_digest", "profile_digests",
    }, "DISTRIBUTION_CANDIDATE_FIELDS")
    for field in ("source_digest", "build_digest", "registry_digest"):
        require(type(value[field]) is str and _IDENTITY.fullmatch(value[field]), "DISTRIBUTION_CANDIDATE_IDENTITY")
    profiles = value["profile_digests"]
    require(type(profiles) is dict and profiles, "DISTRIBUTION_CANDIDATE_PROFILES")
    for name, identity in profiles.items():
        require(type(name) is str and name, "DISTRIBUTION_CANDIDATE_PROFILES")
        require(type(identity) is str and _IDENTITY.fullmatch(identity), "DISTRIBUTION_CANDIDATE_IDENTITY")
    return value


def evaluate_distribution(record: Any, expected_candidate: Any = None) -> dict[str, Any]:
    fields = {
        "wheel_reproducible", "sdist_reproducible", "installed_source_identity", "source_identity",
        "installed_registry_identity", "source_registry_identity", "installed_profiles",
        "installed_contract_receipt", "installed_explanation", "installed_replay",
        "installed_composed_routes", "installed_cli_routes", "suite_results",
        "platform_qualification", "kernel_qualification", "artifact_signing", "withdrawal_rehearsal",
    }
    require(type(record) is dict and set(record) == fields, "DISTRIBUTION_FIELDS")
    failures = []
    candidate = distribution_candidate_identity(expected_candidate) if expected_candidate is not None else None
    if record["wheel_reproducible"] is not True:
        failures.append("NONREPRODUCIBLE_WHEEL")
    if record["sdist_reproducible"] is not True:
        failures.append("NONREPRODUCIBLE_SDIST")
    if record["installed_source_identity"] != record["source_identity"]:
        failures.append("STALE_PACKAGE_IDENTITY")
    if record["installed_registry_identity"] != record["source_registry_identity"]:
        failures.append("STALE_REGISTRY_IDENTITY")
    profiles = record["installed_profiles"]
    require(type(profiles) is list and all(type(name) is str for name in profiles), "INSTALLED_PROFILES")
    require(len(set(profiles)) == len(profiles), "INSTALLED_PROFILES")
    missing = sorted(REQUIRED_GENERAL_PROFILES - set(profiles))
    if missing:
        failures.append("MISSING_GENERAL_PROFILES")
    if candidate is not None:
        if record["source_identity"] != candidate["source_digest"] or record["installed_source_identity"] != candidate["source_digest"]:
            failures.append("STALE_PACKAGE_IDENTITY")
        if record["source_identity"] != candidate["build_digest"]:
            failures.append("STALE_BUILD_IDENTITY")
        if record["source_registry_identity"] != candidate["registry_digest"] or record["installed_registry_identity"] != candidate["registry_digest"]:
            failures.append("STALE_REGISTRY_IDENTITY")
        if set(profiles) != set(candidate["profile_digests"]):
            failures.append("CANDIDATE_PROFILE_SET_MISMATCH")
    for field in (
        "installed_contract_receipt", "installed_explanation", "installed_replay",
        "installed_composed_routes", "installed_cli_routes",
    ):
        if record[field] is not True:
            failures.append(field.upper() + "_FAILED")
    suites = record["suite_results"]
    require(type(suites) is list and suites, "RELEASE_SUITES_REQUIRED")
    suite_names = set()
    for suite in suites:
        require(type(suite) is dict and set(suite) == {"name", "status", "failures", "skips"}, "RELEASE_SUITE_FIELDS")
        require(type(suite["name"]) is str and suite["name"] and suite["name"] not in suite_names, "RELEASE_SUITE_IDENTITY")
        suite_names.add(suite["name"])
        require(type(suite["status"]) is str, "RELEASE_SUITE_STATUS")
        require(all(type(suite[field]) is int and suite[field] >= 0 for field in ("failures", "skips")), "RELEASE_SUITE_COUNTS")
        if suite["status"] != "PASS" or suite["failures"] != 0 or suite["skips"] != 0:
            failures.append("MANDATORY_SUITE_NOT_PASSED:" + suite["name"])
    if MANDATORY_NATIVE_SUITE not in suite_names:
        failures.append("MANDATORY_SUITE_MISSING:" + MANDATORY_NATIVE_SUITE)
    for field in ("platform_qualification", "kernel_qualification", "artifact_signing", "withdrawal_rehearsal"):
        if record[field] is not True:
            failures.append(field.upper() + "_NOT_ESTABLISHED")
    candidate_failures = {
        "STALE_PACKAGE_IDENTITY", "STALE_BUILD_IDENTITY", "STALE_REGISTRY_IDENTITY", "CANDIDATE_PROFILE_SET_MISMATCH",
    }
    return {
        "candidate": candidate,
        "candidate_bound": candidate is not None and not candidate_failures.intersection(failures),
        "development_artifact_checks_passed": not any(code in {
            "NONREPRODUCIBLE_WHEEL", "NONREPRODUCIBLE_SDIST", "STALE_PACKAGE_IDENTITY",
            "STALE_BUILD_IDENTITY", "STALE_REGISTRY_IDENTITY", "MISSING_GENERAL_PROFILES",
            "CANDIDATE_PROFILE_SET_MISMATCH", "INSTALLED_CONTRACT_RECEIPT_FAILED",
            "INSTALLED_EXPLANATION_FAILED", "INSTALLED_REPLAY_FAILED",
            "INSTALLED_COMPOSED_ROUTES_FAILED", "INSTALLED_CLI_ROUTES_FAILED",
        } for code in failures),
        "missing_profiles": missing,
        "blockers": failures,
        "distribution_qualified": not failures,
        "qualification_status": "QUALIFIED" if not failures else "NOT_QUALIFIED",
    }


def replay_proxy_dependence_outcome(source, outcome, proof_backend, budget):
    """Bind the bounded native proxy replay to the complete host accounting.

    This adapter never rescues a native rejection with the host result. Native
    replay changes only the replay evidence; acquisition, empirical coverage and
    qualification remain unestablished for the synthetic source contract.
    """
    from ..core.codec import raw_digest
    from ..core.proxy_dependence_kernel import NATIVE_PROFILE, replay_proxy_dependence

    report = replay_proxy_dependence(source, proof_backend, budget=budget)
    require(report["source_sha256"] == raw_digest(source)
            and report["native_profile"] == NATIVE_PROFILE
            and report["host_fallback_used"] is False
            and report["actual_record_acquisition_established"] is False
            and report["actual_study_sampling_established"] is False
            and report["empirical_joint_law_established"] is False
            and report["empirical_coverage_established"] is False,
            "KERNEL_CLAIM_BINDING")
    fields = [
        "law_identity", "study_sampling", "record_count", "archive_count",
        "specimen_count", "effective_inference_units", "unique_bad_event_count",
        "risk_upper", "coverage_lower_bound", "inference_unit_results",
        "independence_assumed", "product_of_marginals_used",
        "duplicate_or_reencoded_records_add_no_weight", "event_premises_retained",
    ]
    require(all(report[key] == outcome[key] for key in fields), "KERNEL_NUMERIC_BINDING")
    result = dict(outcome)
    result.update(
        resolution="NATIVE_REPLAY_CHECKED",
        kernel_checked=True,
        kernel_evidence=report,
        native_profile_replay_established=True,
        source_to_parameter_binding="KERNEL_ORIGINAL_BYTE_DECODING",
        not_established=[entry for entry in outcome["not_established"]
                         if entry != "native_profile_replay"],
    )
    return result
