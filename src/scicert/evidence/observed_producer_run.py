"""Bind an independent execution observation to an admitted producer run."""

from collections.abc import Mapping

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..policy.trust_snapshot import TrustSnapshot
from .attestations import require_independent_reviewer
from .code_qualification import evaluate_producer_run
from .geolean_handoff_common import authenticate, fields, original_reader


REGISTRATION = "scicert-producer-execution-registration/1"
OBSERVATION = "scicert-producer-execution-observation/1"
ORIGIN = "scicert-producer-execution-origin/1"
RESULT = "scicert-observed-producer-run-result/1"
OUTPUT_REGISTRATION = "scicert-producer-execution-registration/2"
OUTPUT_OBSERVATION = "scicert-producer-execution-observation/2"
OUTPUT_RESULT = "scicert-observed-producer-run-result/2"
_PREFIX = "OBSERVED_PRODUCER_RUN"
_CONTEXT_ROLES = ("model_sha256", "law_sha256", "inputs_sha256", "configuration_sha256",
                  "command_sha256", "environment_sha256")


def evaluate_observed_producer_run(
    registration, observation, *, adopted_registration_sha256, expected_run_sha256,
    observer_attestation_sha256, attachments, registry, trust, now, max_age,
    expected_output_sha256=None, limits=None,
):
    """Verify exact original custody and witness structure under current host approval."""
    limits = limits or Limits()
    require(isinstance(attachments, Mapping) and all(
        type(raw) is bytes and 0 < len(raw) <= limits.bytes for raw in (registration, observation)
    ), _PREFIX + "_INPUT")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    registration_pin, observation_pin = map(raw_digest, (registration, observation))
    require(registration_pin == adopted_registration_sha256, _PREFIX + "_REGISTRATION")
    blocked = trust.withdrawn | trust.advisories
    require(blocked.isdisjoint({registration_pin, observation_pin}), _PREFIX + "_RESTRICTED")
    registered = decode(registration, limits)
    with_output = type(registered) is dict and registered.get("format") == OUTPUT_REGISTRATION
    context_roles = (*_CONTEXT_ROLES, "output_schema_sha256") if with_output else _CONTEXT_ROLES
    fields(registered, ("format", "binding", "observer", "registered_at", *context_roles),
           _PREFIX + "_REGISTRATION")
    require(registered["format"] == (OUTPUT_REGISTRATION if with_output else REGISTRATION),
            _PREFIX + "_REGISTRATION")
    observation_fields = ("format", "registration_sha256", "run_sha256", "witness_sha256",
                          "started_at", "finished_at", "exit_code")
    if with_output:
        observation_fields += ("output_sha256",)
    observed = fields(decode(observation, limits), observation_fields, _PREFIX + "_OBSERVATION")
    require(observed["format"] == (OUTPUT_OBSERVATION if with_output else OBSERVATION)
            and observed["registration_sha256"] == registration_pin
            and observed["run_sha256"] == expected_run_sha256, _PREFIX + "_OBSERVATION")
    if expected_output_sha256 is not None:
        require(with_output and observed["output_sha256"] == expected_output_sha256, _PREFIX + "_OUTPUT")
    start, finish, registered_at = observed["started_at"], observed["finished_at"], registered["registered_at"]
    require(all(type(t) is int for t in (registered_at, start, finish)) and 0 <= registered_at < start <= finish,
            _PREFIX + "_CHRONOLOGY")
    require(type(observed["exit_code"]) is int and observed["exit_code"] == 0, _PREFIX + "_INCOMPLETE")

    read = original_reader(attachments.__getitem__, blocked, prefix=_PREFIX)
    run_pin, witness_pin = observed["run_sha256"], observed["witness_sha256"]
    run = decode(read(run_pin, limits.bytes), limits)
    outcome = evaluate_producer_run(
        run, registry, registered["binding"], trust, expected_model=registered["model_sha256"],
        expected_law=registered["law_sha256"], now=now, max_age=max_age,
    )
    require(outcome.get("witness_structure_verified") is True, _PREFIX + "_OWNED_WITNESS_REQUIRED")
    witness = decode(read(witness_pin, limits.bytes), limits)
    require(raw_digest(canonical(witness, limits)) == outcome["witness_digest"], _PREFIX + "_WITNESS")
    originals = {role: registered[role] for role in context_roles}
    originals.update(source_sha256=run["source"], build_sha256=run["build"])
    for pin in originals.values():
        read(pin, limits.bytes)

    issuers, observer = trust.issuers, registered["observer"]
    require(type(observer) is str and observer in issuers, _PREFIX + "_OBSERVER")
    require_independent_reviewer(issuers, observer, run["producer"])
    read(observer_attestation_sha256, limits.bytes)
    roots = {registration_pin, observation_pin, run_pin, witness_pin, observer_attestation_sha256}
    require(len(roots) == 5 and roots.isdisjoint(originals.values()), _PREFIX + "_ALIAS")
    output = {}
    if with_output:
        output_pin = observed["output_sha256"]
        require(type(output_pin) is str and witness["payload"].get("output_sha256") == output_pin,
                _PREFIX + "_OUTPUT_WITNESS")
        require(output_pin not in roots | set(originals.values()), _PREFIX + "_ALIAS")
        roots.add(output_pin)
        output["output_sha256"] = output_pin
    issued_at, signature = authenticate(
        observer_attestation_sha256,
        {"format": ORIGIN, "registration_sha256": registration_pin, "observation_sha256": observation_pin},
        signer=observer, purpose="origin", subject=observation_pin, trust=trust,
        now=now, max_age=max_age, read=read, occupied=roots | set(originals.values()), prefix=_PREFIX,
    )
    require(finish <= issued_at, _PREFIX + "_CHRONOLOGY")
    if with_output:
        read(output_pin)
    return {
        "format": OUTPUT_RESULT if with_output else RESULT,
        **output,
        "status": "OBSERVER_ATTESTED_EXECUTION_BOUND",
        "registration_sha256": registration_pin,
        "observation_sha256": observation_pin,
        "run_sha256": run_pin,
        "witness_sha256": witness_pin,
        "producer_run": outcome,
        "execution_originals": originals,
        "execution_interval": {"registered_at": registered_at, "started_at": start, "finished_at": finish},
        "observer": {"issuer": observer, "issued_at": issued_at, **signature},
        "trust_snapshot_sha256": trust.identity(),
        "execution_reproduced": False,
        "independent_timestamp_established": False,
        "qualification_status": "NOT_QUALIFIED",
    }
