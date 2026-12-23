"""Versioned evaluator programs activated by an independently signed generation review.

A proposal is inert until TrainingLineage authenticates a reviewer other than
the evaluator. Reward policy bytes omit exactly generation_id to avoid signing
a self-referential digest. Admission binds the populated contract to the
resulting signed generation. Changing a semantic input creates a new proposal.
"""
from dataclasses import asdict
from importlib.resources import files
import re
import hashlib
import platform
import sys

from scicert import _INITIAL_SCIENTIFIC_BUILD
from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.identity import build_identity, registry_identity
from scicert.policy.training import _contract
from scicert.policy import native_scalar_training as scalar
from scicert.policy import observed_training as observed
from scicert.policy import routed_interval_training as routed
from scicert.policy.trust_snapshot import TrustSnapshot
from .database import audit_chain
from .lineage import (
    GENERATION_FORMAT, GOVERNED_GENERATION_FORMAT, TrainingLineage, _generation_authority,
)


FORMAT = "scicert-evaluator-generation/1"
PROFILE = "scientific-chain/v1"
EMPIRICAL_CREDIT = "empirical-scientific/v1"
EMPIRICAL_BACKEND = "strict-lean/approved-native"
EMPIRICAL_KERNEL_SCOPE = "FULL_NATIVE_SCIENTIFIC_CHAIN"
EMPIRICAL_AUTHORITY_SCOPE = "host-empirical-adjudication-under-frozen-generation"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
FIT_PARTITIONS = frozenset({"fit", "train", "training", "synthetic-fit"})
ROSTER_FORMAT = "scicert-evaluator-generation/2"


def _hash(document):
    return raw_digest(canonical(document))


def _digest(value):
    require(type(value) is str and _DIGEST.fullmatch(value), "GENERATION_MANIFEST_DIGEST")
    return value


def _runtime():
    checker = build_identity()
    require(checker == _INITIAL_SCIENTIFIC_BUILD, "GENERATION_CHECKER_CHANGED")
    runtime = hashlib.sha256()
    with open(sys.executable, "rb") as executable:
        for block in iter(lambda: executable.read(1024 * 1024), b""):
            runtime.update(block)
    source = files("scicert.evidence").joinpath("scientific_chain.py").read_bytes()
    return {
        "checker_build": checker, "registry": registry_identity(),
        "evaluator": {"entry_point": "scicert.evidence.scientific_chain.verify_scientific_chain",
                      "implementation": raw_digest(source)},
        "producer_interfaces": {"proof_source": "scicert-scientific-chain/0.1",
                                "observation": "scicert-training-observation/1",
                                "execution": "scicert-execution-observation/0.1",
                                "record": "scicert-training-record/0.1"},
        "proof_environment": {"backend": "host-python/exact-rational", "kernel_scope": "HOST_COMPOSITION_ONLY",
                              "native_proof_environment": None, "implementation": checker,
                              "python": platform.python_implementation(), "version": platform.python_version(),
                              "executable": "sha256:" + runtime.hexdigest()},
        "verifier_limits": asdict(Limits()),
    }


def reward_template(contract: bytes) -> dict:
    value = _contract(decode(contract))
    return {key: item for key, item in value.items() if key != "generation_id"}


def _profile(reward, request):
    profile = reward["required_profile"]
    credit_scope = "mathematical-task/v1"
    if reward["credit_scope"] == EMPIRICAL_CREDIT:
        require(profile == PROFILE and request.get("study_sampling") == "actual", "GENERATION_EMPIRICAL_TASK")
        backend, scope, credit_scope = EMPIRICAL_BACKEND, EMPIRICAL_KERNEL_SCOPE, EMPIRICAL_CREDIT
    elif profile == scalar.PROFILE:
        scalar.validate_request(request)
        require(reward["root_digest"] == reward["source_digest"] == request["source_digest"]
                and not reward["permitted_assumptions"], "GENERATION_NATIVE_SCALAR_TASK")
        backend, scope = scalar.BACKEND, scalar.KERNEL_SCOPE
    elif profile == routed.PROFILE:
        routed.validate_request(request)
        require(reward["root_digest"] == reward["source_digest"] == request["source_digest"], "GENERATION_ROUTED_TASK")
        backend, scope, credit_scope = routed.BACKEND, routed.KERNEL_SCOPE, routed.CREDIT_SCOPE
    elif profile == observed.PROFILE:
        observed.validate_request(request)
        require(reward["root_digest"] == reward["source_digest"] == request["source_digest"] and
                reward["permitted_assumptions"] == observed.ASSUMPTIONS, "GENERATION_OBSERVED_TASK")
        backend, scope, credit_scope = observed.BACKEND, observed.KERNEL_SCOPE, observed.CREDIT_SCOPE
    else:
        require(profile == PROFILE, "GENERATION_MANIFEST_PROFILE")
        backend, scope = "host-python/exact-rational", "HOST_COMPOSITION_ONLY"
    require(reward["required_backend"] == backend and reward["required_kernel_scope"] == scope and
            reward["credit_scope"] == credit_scope, "GENERATION_MANIFEST_PROFILE")
    return profile


def _native_runtime(configuration, request):
    # The manifest references the independently pinned Lean installation. Its
    # inventory is measured by LeanInstallation on each proof session.
    configuration["proof_environment"].update(backend=scalar.BACKEND, kernel_scope=scalar.KERNEL_SCOPE,
                                              native_proof_environment=request["environment_manifest"])
    source = files("scicert.policy").joinpath("native_scalar_training.py").read_bytes()
    configuration["evaluator"] = {"entry_point": "scicert.policy.native_scalar_training.verify_native_scalar",
                                  "implementation": raw_digest(source)}
    configuration["producer_interfaces"]["proof_source"] = "scicert-language-v1/closed-exact-result"
    configuration["producer_interfaces"]["request"] = request["format"]
    return configuration


def _observed_roles(trust, publisher, evaluator, reviewer=None):
    issuers = trust.issuers
    roles = [publisher, evaluator] if reviewer is None else [publisher, evaluator, reviewer]
    require(all(r in issuers for r in roles) and "origin" in issuers[publisher]["purposes"]
            and len({issuers[r]["public_key"] for r in roles}) == len(roles), "OBSERVED_ROLE_SEPARATION")
    return {raw_digest(bytes.fromhex(issuers[r]["public_key"])) for r in roles}


def propose_generation(*, evaluator, request: bytes, contract: bytes, trust: TrustSnapshot,
                       max_trust_age: int, partitions, predecessor=None, evaluator_admission=None,
                       empirical_environment_sha256=None) -> bytes:
    """Prepare a canonical proposal for independent host adoption, before signing."""
    require(type(trust) is TrustSnapshot and type(max_trust_age) is int and max_trust_age >= 0,
            "GENERATION_TRUST_POLICY")
    require(type(evaluator) is str and evaluator in trust.issuers, "GENERATION_MANIFEST_EVALUATOR")
    if predecessor is not None:
        _digest(predecessor)
    q, reward = decode(request), reward_template(contract)
    require(type(q) is dict and reward["request_digest"] == _hash(q)
            and reward["task_id"] == q.get("request_id"), "GENERATION_TASK_POLICY")
    profile = _profile(reward, q)
    empirical = reward["credit_scope"] == EMPIRICAL_CREDIT
    allowed = {"withheld"} if empirical else FIT_PARTITIONS
    require(type(partitions) in (list, tuple) and bool(partitions)
            and all(type(item) is str and item in allowed for item in partitions)
            and len(set(partitions)) == len(partitions), "GENERATION_PARTITION_POLICY")
    require(empirical or empirical_environment_sha256 is None, "GENERATION_EMPIRICAL_ENVIRONMENT")
    runtime = _runtime()
    if empirical:
        environment = _digest(empirical_environment_sha256)
        require(environment not in trust.withdrawn | trust.advisories, "GENERATION_EMPIRICAL_ENVIRONMENT")
        runtime["proof_environment"].update(backend=EMPIRICAL_BACKEND, kernel_scope=EMPIRICAL_KERNEL_SCOPE,
                                             native_proof_environment=environment)
        source = files("scicert.policy").joinpath("empirical_generation_member.py").read_bytes()
        runtime["evaluator"] = {"entry_point": "scicert.policy.empirical_generation_member.adjudicate_empirical_generation_member",
                                "implementation": raw_digest(source)}
        runtime["producer_interfaces"].update(adjudication="scicert-empirical-generation-adjudication/1",
                                              record="scicert-empirical-generation-adjudication-result/1")
    elif profile == scalar.PROFILE:
        runtime = _native_runtime(runtime, q)
    elif profile == routed.PROFILE:
        require(set(partitions) == {"fit"}, "GENERATION_ROUTED_FIT_ONLY")
        runtime["proof_environment"].update(backend=routed.BACKEND, kernel_scope=routed.KERNEL_SCOPE)
        runtime["evaluator"] = {"entry_point": "scicert.policy.routed_interval_training.reconstruct",
                                "implementation": raw_digest(files("scicert.policy").joinpath("routed_interval_training.py").read_bytes())}
        runtime["producer_interfaces"].update(proof_source="scicert-language-v1/routed-inventory", request=q["format"],
                                             numerical_criterion="scicert-numerical-use-criterion/1", record="scicert-training-record/0.2")
    elif profile == observed.PROFILE:
        require(set(partitions) == {"fit"}, "GENERATION_OBSERVED_FIT_ONLY")
        _observed_roles(trust, q["publisher"], evaluator)
        runtime["proof_environment"].update(backend=observed.BACKEND, kernel_scope=observed.KERNEL_SCOPE)
        runtime["evaluator"] = {"entry_point": "scicert.policy.observed_training.verify_observed_scalar",
                                "implementation": raw_digest(files("scicert.policy").joinpath("observed_training.py").read_bytes())}
        runtime["producer_interfaces"].update(proof_source="original-fit-csv/1", request=q["format"],
                                             measurement_origin=observed.origin_statement(q)["format"])
    manifest = {
        "format": FORMAT, "version": 1, "predecessor": predecessor,
        "evaluator_id": evaluator, **runtime, "eligible_profiles": [profile],
        "task_policy": {"request_bytes": raw_digest(request), "request": q},
        "reward_policy": reward, "execution_resource_policy": reward["resource_budget"],
        "exposure_policy": {"partitions": sorted(partitions),
                            "purpose": "empirical-heldout-adjudication" if empirical else "training-fit",
                            "authenticated_local_custody_required_for_release": True,
                            "reserved_source_families_and_descendants_excluded": True},
        "trust_policy": {"issuer_registry": _hash(trust.issuers), "maximum_age": max_trust_age,
                         "independent_review_required": True, "current_withdrawals_override": True},
    }
    if evaluator_admission is not None:
        manifest["evaluator_admission"] = _digest(evaluator_admission)
    return canonical(manifest)


def _roster_policies(entries):
    require(type(entries) is list and entries, "GENERATION_TASK_ROSTER")
    requests, rewards, events, bound_tasks = {}, {}, set(), set()
    profiles = set()
    for entry in entries:
        require(type(entry) is dict and set(entry) == {"task_policy", "reward_policy"}, "GENERATION_TASK_ROSTER")
        task, template = entry["task_policy"], entry["reward_policy"]
        require(type(task) is dict and set(task) == {"request", "request_bytes"} and type(task["request"]) is dict
                and type(template) is dict and "generation_id" not in template, "GENERATION_TASK_ROSTER")
        _digest(task["request_bytes"])
        reward = _contract({**template, "generation_id": "pending-activation"})
        require(reward["credit_scope"] != EMPIRICAL_CREDIT, "GENERATION_EMPIRICAL_SINGLE_TASK")
        event = reward["reward_event_id"]
        require(reward["request_digest"] == _hash(task["request"]) and reward["task_id"] == task["request"].get("request_id"),
                "GENERATION_TASK_POLICY")
        profile = _profile(reward, task["request"])
        if profile == scalar.PROFILE:
            q = task["request"]
            profiles.add((profile, q["environment_manifest"]))
        else:
            profiles.add((profile, None))
        require(len(profiles) == 1, "GENERATION_ROSTER_PROOF_ENVIRONMENT")
        binding = (reward["task_id"], reward["request_digest"], reward["root_digest"])
        require(event not in events and binding not in bound_tasks, "GENERATION_DUPLICATE_TASK")
        events.add(event)
        bound_tasks.add(binding)
        requests[event], rewards[event] = task, template
    return requests, rewards


def _roster_manifest(runtime, requests, rewards):
    interfaces = dict(runtime["producer_interfaces"])
    profile = runtime["eligible_profiles"][0]
    if profile in (scalar.PROFILE, observed.PROFILE):
        formats = sorted({r["request"]["format"] for r in requests.values()})
        interfaces["request"] = formats[0] if len(formats) == 1 else formats
        if profile == observed.PROFILE and len(formats) > 1:
            interfaces["measurement_origin"] = ["scicert-observed-fit-origin/1", "scicert-observed-fit-origin/2"]
    return canonical({**runtime, "format": ROSTER_FORMAT, "version": 2, "producer_interfaces": interfaces,
                      "task_policy": requests, "reward_policy": rewards,
                      "execution_resource_policy": {i: reward["resource_budget"] for i, reward in rewards.items()}})


def propose_task_roster(*, tasks, **configuration) -> bytes:
    """Freeze one finite collection of request/reward pairs under a common checker and authority."""
    require(type(tasks) in (list, tuple) and tasks, "GENERATION_TASK_ROSTER")
    entries = []
    for pair in tasks:
        require(type(pair) in (list, tuple) and len(pair) == 2 and all(type(raw) is bytes for raw in pair),
                "GENERATION_TASK_ROSTER")
        request, contract = pair
        entries.append({"task_policy": {"request_bytes": raw_digest(request), "request": decode(request)},
                        "reward_policy": reward_template(contract)})
    requests, rewards = _roster_policies(entries)
    source = decode(propose_generation(request=tasks[0][0], contract=tasks[0][1], **configuration))
    return _roster_manifest(source, requests, rewards)


def generation_declaration(proposal: bytes) -> dict:
    """The exact declaration submitted to TrainingLineage.activate_generation."""
    manifest = decode(proposal)
    require(type(manifest) is dict and type(manifest.get("version")) is int
            and (manifest.get("format"), manifest["version"]) in ((FORMAT, 1), (ROSTER_FORMAT, 2))
            and type(manifest.get("evaluator_id")) is str
            and type(manifest.get("task_policy")) is dict and type(manifest.get("reward_policy")) is dict,
            "GENERATION_MANIFEST_FORMAT")
    require(proposal == canonical(manifest), "GENERATION_MANIFEST_CANONICAL")
    declaration = {"format": GENERATION_FORMAT, "evaluator": manifest["evaluator_id"],
                   "proposal": raw_digest(proposal), "task_policy": _hash(manifest["task_policy"]),
                   "reward_policy": _hash(manifest["reward_policy"])}
    if "evaluator_admission" in manifest:
        evaluator = manifest.get("evaluator")
        require(type(evaluator) is dict, "GENERATION_MANIFEST_EVALUATOR")
        declaration.update(format=GOVERNED_GENERATION_FORMAT,
                           evaluator_admission=_digest(manifest["evaluator_admission"]),
                           evaluator_program=_digest(evaluator.get("implementation")))
    return declaration


def _authority(ledger, con, generation, trust):
    declaration, attestation = ledger._generation(con, generation, trust)
    authorities = set().union(*_generation_authority(generation, declaration, attestation).values())
    require(not authorities.intersection(trust.withdrawn), "GENERATION_MANIFEST_WITHDRAWN")
    return declaration, attestation, authorities


def verify_generation(proposal: bytes, *, ledger, generation, trust, now, max_age,
                      request: bytes, contract: bytes, partition: str) -> dict:
    """Read current stored signatures, remeasure code, and resolve the frozen operation."""
    require(type(ledger) is TrainingLineage and type(trust) is TrustSnapshot, "GENERATION_TRUST_POLICY")
    _digest(generation)
    TrainingLineage._fresh(trust, now, max_age)
    declaration = generation_declaration(proposal)
    require(_hash(declaration) == generation, "GENERATION_MANIFEST_ACTIVATION")
    manifest = decode(proposal)
    require(type(manifest.get("exposure_policy")) is dict and type(manifest.get("trust_policy")) is dict,
            "GENERATION_MANIFEST_FORMAT")
    contract_value = _contract(decode(contract))
    require(contract_value["generation_id"] == generation, "GENERATION_CONTRACT_GENERATION")
    empirical = contract_value["credit_scope"] == EMPIRICAL_CREDIT
    proof_environment = manifest.get("proof_environment")
    require(not empirical or type(proof_environment) is dict, "GENERATION_EMPIRICAL_ENVIRONMENT")
    frozen_age = manifest["trust_policy"].get("maximum_age")
    require(type(frozen_age) is int and 0 <= max_age <= frozen_age, "GENERATION_TRUST_POLICY")
    # Reconstruct the whole manifest. This binds the actual request and reward
    # contract plus all required executable interfaces and policy fields.
    reconstructed = propose_generation(evaluator=declaration["evaluator"], request=request, contract=contract,
                                       trust=trust, max_trust_age=frozen_age,
                                       partitions=manifest["exposure_policy"].get("partitions"),
                                       predecessor=manifest.get("predecessor"),
                                       evaluator_admission=manifest.get("evaluator_admission"),
                                       empirical_environment_sha256=(proof_environment.get("native_proof_environment")
                                                                     if empirical else None))
    selected = decode(reconstructed)
    if manifest["version"] == 2:
        tasks, rewards = manifest["task_policy"], manifest["reward_policy"]
        require(set(tasks) == set(rewards), "GENERATION_TASK_ROSTER")
        checked_tasks, checked_rewards = _roster_policies([{"task_policy": tasks[i], "reward_policy": rewards[i]}
                                                           for i in tasks])
        require(checked_tasks == tasks and checked_rewards == rewards, "GENERATION_TASK_ROSTER")
        event = selected["reward_policy"]["reward_event_id"]
        require(tasks.get(event) == selected["task_policy"] and rewards[event] == selected["reward_policy"],
                "GENERATION_ROSTER_MEMBER_REQUIRED")
        reconstructed = _roster_manifest(selected, tasks, rewards)
    require(reconstructed == proposal, "GENERATION_MANIFEST_SEMANTICS")
    require(partition in manifest["exposure_policy"]["partitions"], "GENERATION_PARTITION_POLICY")
    with ledger.connect() as con:
        con.execute("BEGIN")
        audit_chain(con)
        signed, attestation, authorities = _authority(ledger, con, generation, trust)
        require(signed == declaration, "GENERATION_MANIFEST_ACTIVATION")
        previous = manifest["predecessor"]
        if previous is not None:
            # Fetch the historical signed predecessor. Its withdrawal can retire
            # old work without barring an independently reviewed replacement.
            prior, _ = ledger._generation(con, previous, trust)
            require(previous != generation, "GENERATION_SUCCESSOR_IDENTITY")
            require("evaluator_admission" not in prior or "evaluator_admission" in signed,
                    "GENERATION_EVALUATOR_ADMISSION_REQUIRED")
        evaluator_authority = TrainingLineage._evaluator_authority(ledger, signed, trust)
    frozen = {
        "generation_manifest": raw_digest(proposal), "checker": manifest["checker_build"],
        "registry": manifest["registry"], "evaluator_program": manifest["evaluator"]["implementation"],
        "task_policy": signed["task_policy"], "reward_policy": signed["reward_policy"],
        "execution_resource_policy": _hash(manifest["execution_resource_policy"]),
        "verifier_limits": _hash(manifest["verifier_limits"]),
        "trust_policy": _hash(manifest["trust_policy"]), "exposure_policy": _hash(manifest["exposure_policy"]),
        "producer_interfaces": _hash(manifest["producer_interfaces"]),
        "proof_environment": _hash(manifest["proof_environment"]),
    }
    reward = selected["reward_policy"]
    external = {manifest["proof_environment"]["executable"], _hash(decode(contract)), _hash(reward),
                raw_digest(request), reward["request_digest"], reward["source_digest"], reward["root_digest"]}
    native_environment = manifest["proof_environment"]["native_proof_environment"]
    if native_environment is not None:
        external.add(native_environment)
    authority_scope = "host-mathematical-task-under-frozen-generation"
    if empirical:
        authority_scope = EMPIRICAL_AUTHORITY_SCOPE
    if reward["required_profile"] == routed.PROFILE:
        q = selected["task_policy"]["request"]
        external.update((q["registered_id"], q["claim"], q["intended_use"]))
        authority_scope = "host-model-conditional-interval-supervision-under-frozen-generation"
    if reward["required_profile"] == observed.PROFILE:
        publisher = selected["task_policy"]["request"]["publisher"]
        keys = _observed_roles(trust, publisher, signed["evaluator"], attestation["signer_id"])
        external.update(keys | {publisher})
        authority_scope = "host-publisher-reported-measurement-under-frozen-generation"
    require(not (set(frozen.values()) | external).intersection(trust.withdrawn), "GENERATION_MANIFEST_WITHDRAWN")
    frozen["external_generation_inputs"] = sorted(external)
    if evaluator_authority:
        frozen["evaluator_governance"] = sorted(evaluator_authority)
    return {"format": "scicert-activated-evaluator-generation/1", "generation_id": generation,
            "authenticated_reward_policy": True, "eligible_profiles": manifest["eligible_profiles"],
            "reviewer": attestation["signer_id"], "predecessor": manifest["predecessor"],
            "contract_digest": _hash(decode(contract)), "template_digest": _hash(reward),
            "reward_event_id": reward["reward_event_id"],
            "dependencies": {**frozen, "generation_signatures": sorted(authorities)},
            "authority_scope": authority_scope,
            **({"empirical_environment_sha256": native_environment, "activated_at": attestation["issued_at"]}
               if empirical else {})}


def open_successor(previous_proposal: bytes, **configuration) -> bytes:
    """Create a changed proposal linked to its signed predecessor, awaiting review."""
    previous = generation_declaration(previous_proposal)
    manifest = decode(previous_proposal)
    propose = propose_task_roster if "tasks" in configuration else propose_generation
    constructed = propose(predecessor=_hash(previous), **configuration)
    candidate = decode(constructed)
    require("evaluator_admission" not in manifest or "evaluator_admission" in candidate,
            "GENERATION_EVALUATOR_ADMISSION_REQUIRED")
    require(candidate.keys() != manifest.keys() or any(
        candidate[key] != value for key, value in manifest.items() if key != "predecessor"
    ), "GENERATION_SUCCESSOR_UNCHANGED")
    return constructed
