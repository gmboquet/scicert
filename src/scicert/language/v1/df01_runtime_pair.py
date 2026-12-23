"""Compare independently signed measurements of one author publication."""

import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_audit import audit
from scicert.evidence.geolean_handoff_common import LIMITS, authenticate, fields, original_reader
from scicert.evidence.workload_measurement import _digest
from scicert.policy.trust_snapshot import TrustSnapshot

from . import compiler
from .certificates import decode_diagnostic_document
from .df01_certificate import AUDITS, METHOD, _proof, _study_evidence
from .df01_publication import reopen_preparation, selected_certificate
from .df01_runtime import OBSERVATION, POLICY_LIMITS, bind_certificate_measurements, read_runtime_policy


SELECTION = "scicert-df06-author-observation-pair/1"
STATEMENT = "scicert-df06-author-observer-statement/1"
RESULT = "scicert-df06-author-observation-pair-result/1"
SELECTION_LIMITS = Limits(bytes=32_768, depth=12, nodes=256)
_CODE = "DF06_AUTHOR_PAIR"
_ROLES = ("primary", "replay")
_HOST_FIELDS = ("host_id", "operator_id", "issuer", "policy_sha256", "observation_sha256")
_FILES = ("runtime-policy.json", "certificate.json", "compiler-executions.json", "Certificate.lean", "Certificate.olean")
_COUNTERS = ("wall_nanoseconds", "user_cpu_nanoseconds", "system_cpu_nanoseconds", "peak_memory_bytes")
_ROW_FIELDS = ("sequence", "kind", "argv", "cwd", "environment", "compiler_sha256", "environment_sha256",
               "source_sha256", "object_sha256", "returncode", "timed_out", "timeout_nanoseconds",
               "diagnostics_sha256", "execution_sha256", *_COUNTERS)
_COMMON_POLICY = ("candidate", "publication_sha256", "compiler_sha256", "proof_environment_sha256", "limits")


def author_observer_statement(publication_sha256, role, host, predecessor_attestation_sha256=None):
    """Prepare the detached signing body for one retained capture."""
    return {"format": STATEMENT, "publication_sha256": publication_sha256, "role": role,
            "predecessor_attestation_sha256": predecessor_attestation_sha256,
            **{name: host[name] for name in _HOST_FIELDS}}


def _read_capture(host, expected, proof_source, *, publication_pin, predecessor, read, occupied, restricted):
    policy_pin, observation_pin = (host[name] for name in ("policy_sha256", "observation_sha256"))
    policy = read_runtime_policy(read(policy_pin, POLICY_LIMITS.bytes), policy_pin)
    require(policy["publication_sha256"] == publication_pin
            and policy["retained_certificate_sha256"] == predecessor, _CODE + "_LINEAGE")
    require(restricted.isdisjoint({policy["compiler_sha256"], policy["proof_environment_sha256"],
                                   *policy["candidate"].values()}), _CODE + "_RESTRICTED")
    observed = decode(read(observation_pin, LIMITS.bytes), LIMITS)
    require(type(observed) is dict and observed.get("format") == OBSERVATION
            and observed.get("status") == "SCOPED_CERTIFICATE_MEASURED" and observed.get("phase") == "TERMINAL"
            and "diagnostic" in observed and observed["diagnostic"] is None
            and observed.get("runtime_policy_sha256") == policy_pin and observed.get("limits_exceeded") == []
            and observed.get("source_to_certificate") == expected
            and observed.get("independent_host_reference_established") is False
            and observed.get("physical_qualification_established") is False
            and all(name in observed and observed[name] == policy[name]
                    for name in (*_COMMON_POLICY, "retained_certificate_sha256")), _CODE + "_OBSERVATION")
    originals = fields(observed.get("originals"), _FILES, _CODE + "_ORIGINALS")
    require(all(map(_digest, originals.values())) and originals["runtime-policy.json"] == policy_pin
            and len(set(originals.values())) == len(originals)
            and set(originals.values()).isdisjoint(occupied - {policy_pin}), _CODE + "_ORIGINALS")
    certificate_pin = originals["certificate.json"]
    artifact = decode_diagnostic_document(read(certificate_pin, LIMITS.bytes))
    certificate = selected_certificate(artifact, publication_pin)
    require(certificate.get("status") == "CHECKED" and certificate.get("evidence") == expected, _CODE + "_CERTIFICATE")
    proof = certificate.get("verification")
    proof_fields = {"accepted", "kernel_checked", "per_input_kernel_proof", "checker_build", "registry",
                    "proof_source_sha256", "proof_object_sha256", "owned_library", "compiler_execution_sha256",
                    "method_audits", "input_audits", "input_diagnostics", "method_compilations", "proof_environment",
                    "method_sources", "helper_sources"}
    require(type(proof) is dict and proof_fields <= proof.keys()
            and proof["accepted"] is proof["kernel_checked"] is proof["per_input_kernel_proof"] is True
            and type(proof["owned_library"]) is dict and "compiler_execution_sha256s" in proof["owned_library"]
            and type(proof["proof_environment"]) is dict
            and proof["proof_environment"].get("manifest_sha256") == policy["proof_environment_sha256"],
            _CODE + "_CERTIFICATE")
    source_maps = (proof["method_sources"], proof["helper_sources"])
    require(all(type(pins) is dict and pins and all(map(_digest, pins.values())) for pins in source_maps)
            and _digest(proof["owned_library"].get("manifest_sha256")), _CODE + "_CERTIFICATE")
    require(restricted.isdisjoint({proof["owned_library"]["manifest_sha256"],
                                   *(pin for pins in source_maps for pin in pins.values())}), _CODE + "_RESTRICTED")
    require(proof["proof_source_sha256"] == originals["Certificate.lean"]
            and proof["proof_object_sha256"] == originals["Certificate.olean"]
            and read(originals["Certificate.lean"], LIMITS.bytes) == proof_source, _CODE + "_PROOF_BYTES")
    read(originals["Certificate.olean"], LIMITS.bytes)
    methods = proof["method_compilations"]
    require(type(proof["input_diagnostics"]) is str and type(methods) is list and methods
            and all(type(row) is dict and type(row.get("diagnostics")) is str for row in methods), _CODE + "_AUDITS")
    input_audits = audit(proof["input_diagnostics"], AUDITS)
    method_audits = audit("\n".join(row["diagnostics"] for row in methods), [METHOD + ".selected_pair_sound"])
    require(proof["input_audits"] == input_audits and proof["method_audits"] == method_audits
            and all(row["printed"] and row["passed"] for row in (*input_audits.values(), *method_audits.values())),
            _CODE + "_AUDITS")

    commands = decode(read(originals["compiler-executions.json"], LIMITS.bytes), LIMITS)
    require(type(commands) is list and commands, _CODE + "_COMMAND")
    for entry in commands:
        row = fields(entry, _ROW_FIELDS, _CODE + "_COMMAND")
        require(all(type(row[key]) is int and row[key] >= 0 for key in (*_COUNTERS, "sequence", "timeout_nanoseconds"))
                and type(row["returncode"]) is int and type(row["kind"]) is str,
                _CODE + "_COMMAND")
    roots = bind_certificate_measurements(artifact, commands, policy)
    require(observed.get("compiler_execution_sha256s") == observed.get("certificate_bound_execution_sha256s") == roots
            and commands[-1]["diagnostics_sha256"] == raw_digest(proof["input_diagnostics"].encode("utf-8")),
            _CODE + "_COMMAND")
    counters = fields(observed.get("measurements"), ("wall_ns", "compiler_cpu_ns", "compiler_peak_rss_bytes"),
                      _CODE + "_LIMITS")
    require(all(type(value) is int and value >= 0 for value in counters.values())
            and 0 < counters["wall_ns"] <= policy["limits"]["wall_seconds"] * 1_000_000_000
            and sum(row["wall_nanoseconds"] for row in commands) <= counters["wall_ns"]
            and counters["compiler_cpu_ns"] == sum(row["user_cpu_nanoseconds"] + row["system_cpu_nanoseconds"]
                                                   for row in commands)
            and counters["compiler_peak_rss_bytes"] == max(row["peak_memory_bytes"] for row in commands)
            and all(counters[key] <= policy["limits"][key] for key in ("compiler_cpu_ns", "compiler_peak_rss_bytes")),
            _CODE + "_LIMITS")
    return policy, {"certificate_sha256": certificate_pin, "measurements": counters, "originals": originals,
                    "compiler_execution_sha256s": roots, "proof_audits": {**method_audits, **input_audits}}


def review_author_observation_pair(publication, selection, *, expected_selection_sha256, original, trust, now, max_age):
    """Authenticate both observers and compare one installed author certificate and its replay."""
    require(type(selection) is bytes and 0 < len(selection) <= SELECTION_LIMITS.bytes
            and raw_digest(selection) == expected_selection_sha256, _CODE + "_SELECTION")
    selected = fields(decode(selection, SELECTION_LIMITS), ("format", "publication_sha256", "hosts"), _CODE + "_SELECTION")
    publication_pin = selected["publication_sha256"]
    require(selected["format"] == SELECTION and _digest(publication_pin), _CODE + "_SELECTION")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _CODE + "_TRUST")
    hosts = fields(selected["hosts"], _ROLES, _CODE + "_INDEPENDENCE")
    issuers = trust.issuers
    blocked = trust.withdrawn | trust.advisories
    pins = [expected_selection_sha256, publication_pin, trust.identity()]
    for host in hosts.values():
        fields(host, (*_HOST_FIELDS, "attestation_sha256"), _CODE + "_INDEPENDENCE")
        require(all(type(host[key]) is str and re.fullmatch(r"[A-Za-z0-9_.:@-]{1,128}", host[key])
                    for key in _HOST_FIELDS[:3]) and host["issuer"] in issuers, _CODE + "_INDEPENDENCE")
        pins.extend(host[key] for key in (*_HOST_FIELDS[3:], "attestation_sha256"))
        require(blocked.isdisjoint({host["host_id"], host["operator_id"]}), _CODE + "_RESTRICTED")
    primary, replay = (hosts[role] for role in _ROLES)
    operators = {host[key].casefold() for host in hosts.values() for key in ("operator_id", "issuer")}
    require(len(operators) == 4 and primary["host_id"].casefold() != replay["host_id"].casefold()
            and issuers[primary["issuer"]]["public_key"] != issuers[replay["issuer"]]["public_key"], _CODE + "_INDEPENDENCE")
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins), _CODE + "_ALIASES")
    occupied = set(pins)
    require(blocked.isdisjoint(occupied), _CODE + "_RESTRICTED")
    read = original_reader(original, blocked, prefix=_CODE)
    signings = {}
    prior_attestation = None
    for role in _ROLES:
        host = hosts[role]
        pin = host["attestation_sha256"]
        signed_at, roots = authenticate(pin, author_observer_statement(publication_pin, role, host, prior_attestation),
                                        signer=host["issuer"], purpose="origin", subject=host["observation_sha256"],
                                        trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE)
        signings[role] = {"signed_at": signed_at, **roots}
        prior_attestation = pin
    require(signings["primary"]["signed_at"] <= signings["replay"]["signed_at"], _CODE + "_LINEAGE")

    arguments, options = reopen_preparation(publication, publication_sha256=publication_pin,
                                            restricted=blocked | (occupied - {publication_pin}))
    preparation = compiler.decode_json(options["preparation_original"])
    roots = {options["approved_preparation_sha256"], *(raw_digest(raw) for raw in arguments), *options["originals"]}
    require(blocked.isdisjoint(roots) and roots.isdisjoint(occupied), _CODE + "_RESTRICTED")
    occupied.update(roots)
    expected = _study_evidence(preparation, options["approved_preparation_sha256"])
    proof_source = _proof(*arguments[:2], expected["statement"]["proposition"]).encode("utf-8")
    first_policy, first = _read_capture(primary, expected, proof_source, publication_pin=publication_pin,
                                        predecessor=None, read=read, occupied=occupied, restricted=blocked)
    second_policy, second = _read_capture(replay, expected, proof_source, publication_pin=publication_pin,
                                          predecessor=first["certificate_sha256"], read=read, occupied=occupied,
                                          restricted=blocked)
    require(all(first_policy[key] == second_policy[key] for key in _COMMON_POLICY), _CODE + "_POLICY_MISMATCH")
    return {"format": RESULT, "status": "SCOPED_SIGNED_AUTHOR_REPLAY_COMPARED",
            "selection_sha256": expected_selection_sha256, "trust_snapshot": trust.identity(),
            **{key: first_policy[key] for key in _COMMON_POLICY}, "source_to_certificate": expected,
            "hosts": {role: {**hosts[role], **signings[role], **receipt}
                      for role, receipt in zip(_ROLES, (first, second), strict=True)},
            "independent_signed_observations_compared": True,
            "clean_installation_qualified": False, "process_tree_resources_established": False,
            "physical_qualification_established": False}
