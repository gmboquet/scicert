"""Review an exact empirical companion to an activated scientific-chain generation."""

from collections.abc import Mapping
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path

from ..campaign.generation_manifest import EMPIRICAL_AUTHORITY_SCOPE, EMPIRICAL_CREDIT, PROFILE, verify_generation
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.store import ContentStore
from ..evidence.attestations import require_independent_reviewer
from ..evidence.geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, authenticate, fields, original_reader
from ..evidence.scientific_chain_handoff import NATIVE_SELECTION as NATIVE_FORMAL_SELECTION
from ..evidence.scientific_chain_handoff import SELECTION as FORMAL_SELECTION
from ..evidence.scientific_chain_handoff import (
    _review_handoff, preflight_empirical_proof_return, prepare_empirical_proof_request, review_handoff,
)
from ..evidence.scientific_chain_local_replay import (
    EmpiricalScientificChainGeoLeanInstallation, ScientificChainGeoLeanInstallation, empirical_proposition_approval,
)
from ..evidence.workload_measurement import _digest
from ..numerics.rational import interval, rational
from . import empirical_generation_adjudication as assessment
from .empirical_generation_policy import review_adopted_member_policy
from .empirical_generation_resources import FULL_SCOPE_FORMAT, full_scope_type_result, review_full_scope_resources, review_member_resources
from .empirical_generation_tree import SHARED_POLICY_ORIGINALS
from .training import _contract
from .trust_snapshot import read_trust_snapshot


SELECTION = "scicert-empirical-generation-member-selection/1"
MEASURED_SELECTION = "scicert-empirical-generation-member-selection/2"
TREE_MEASURED_SELECTION = "scicert-empirical-generation-member-selection/3"
FULL_SCOPE_RESOURCE_SELECTION = "scicert-empirical-full-scope-resource-selection/1"
DESIGN = "scicert-empirical-generation-study-design/1"
ADOPTED_DESIGN = "scicert-empirical-generation-study-design/2"
RELEASE = "scicert-empirical-generation-acquisition-release/1"
REVIEW = "scicert-empirical-generation-member-review/1"
RESULT = "scicert-empirical-generation-member-no-update/1"
_PREFIX = "EMPIRICAL_GENERATION_MEMBER"
_SCOPE = "WITHHELD_SCIENTIFIC_ASSESSMENT_NO_UPDATE"
_PRIMARY_ROLES = ("dated-chronology", "fossil-observations")
_SELECTED = (
    "generation", "proposal", "reward_contract", "task_request", "design", "design_attestation",
    "release", "release_attestation", "review", "review_attestation", "formal_selection",
)
_RESOURCES = ("resource_observation", "resource_attestation", "resource_job_implementation")
_FULL_RESOURCES = (*_RESOURCES, "resource_tree_policy")
_ROSTER_FIELDS = ("role", "record_id", "partition")
_ACQUISITION_FIELDS = (*_ROSTER_FIELDS, "content_digests", "measurement_replayed")


def _roster(rows, *, released):
    code = _PREFIX + "_ROSTER"
    require(type(rows) is list and 0 < len(rows) <= 32, code)
    index, content = {}, {}
    wanted = _ACQUISITION_FIELDS if released else _ROSTER_FIELDS
    for row in rows:
        fields(row, wanted, code)
        role, name, partition = (row[key] for key in _ROSTER_FIELDS)
        require(role in _PRIMARY_ROLES and type(name) is str and bool(name)
                and partition in ("calibration", "withheld") and (role, name) not in index, code)
        index[(role, name)] = partition
        if released:
            pins = row["content_digests"]
            # Source and canonical identities are equal for already-canonical input.
            require(type(pins) is list and len(pins) in (1, 2) and all(map(_digest, pins))
                    and len(set(pins)) == len(pins) and row["measurement_replayed"] is True, code)
            for pin in pins:
                require(content.setdefault(pin, (role, name)) == (role, name), code)
    require(set(index.values()) == {"calibration", "withheld"} and {key[0] for key in index} == set(_PRIMARY_ROLES),
            code)
    return index


def member_statement(role, document_sha256):
    """Signing body for an independently retained design, release or review."""
    require(role in ("design", "release", "review") and _digest(document_sha256), _PREFIX + "_SIGNATURE")
    return {"format": "scicert-empirical-generation-member-statement/1",
            "role": role, "document_sha256": document_sha256}


def _signed_statement(role, pin, attestation, *, purpose, trust, now, read, occupied):
    code = _PREFIX + "_SIGNATURE"
    signer = fields(decode(read(attestation, LIMITS.bytes), LIMITS),
                    ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"), code)["signer_id"]
    require(type(signer) is str and signer in trust.issuers, code)
    issued, refs = authenticate(
        attestation, member_statement(role, pin), signer=signer, purpose=purpose, subject=pin,
        trust=trust, now=now, max_age=None, read=read, occupied=occupied, prefix=_PREFIX,
    )
    return issued, signer, refs


def _project_member(formal, report, design, release, review):
    """Join the checked report and exact released acquisitions without escalating authority."""
    code = _PREFIX + "_BINDING"
    roles = formal["original_roles"]
    require(formal["publication_sha256"] == release["publication_sha256"]
            and roles["source"] == release["source_sha256"]
            and roles["request"] == release["claim_sha256"]
            and roles["packet"] == release["packet_sha256"]
            and formal["scientific_sha256"] == review["scientific_sha256"]
            and formal["proof_report_sha256"] == review["proof_report_sha256"]
            and formal["handoff_sha256"] == review["formal_handoff_sha256"], code)
    require(formal["remaining_premises"] == design["conditional_premises"], _PREFIX + "_PREMISES")
    expected_rows = release["acquisitions"]
    checked_rows = report["acquisitions"]
    release_index = _roster(expected_rows, released=True)
    require(release_index == _roster(checked_rows, released=True)
            and sorted(expected_rows, key=lambda row: (row["role"], row["record_id"]))
            == sorted(checked_rows, key=lambda row: (row["role"], row["record_id"])), _PREFIX + "_ACQUISITIONS")
    require({row["sha256"] for row in formal["observations"]}
            == {row["content_digests"][0] for row in expected_rows}, _PREFIX + "_ACQUISITIONS")
    target = design["target"]
    require((report["request_id"], report["study_sampling"], report["target_id"], report["horizon_id"],
             report["horizon"], report["maximum_useful_width"])
            == (design["task_id"], design["study_sampling"], target["id"], target["horizon_id"],
                target["horizon"], target["maximum_useful_width"]), _PREFIX + "_TARGET")
    enclosure = report["target_enclosure"]
    useful = False
    if enclosure is not None:
        lower, upper = interval(enclosure)
        useful = upper - lower <= rational(target["maximum_useful_width"])
        require(upper - lower == rational(report["target_width"]), _PREFIX + "_TARGET")
    expected = "EMPTY" if enclosure is None else "WITHIN_LIMIT" if useful else "OVER_WIDE"
    require(report["target_usefulness"] == expected, _PREFIX + "_TARGET")
    reasons = []
    if not useful or report["unmet_obligations"]:
        reasons.append("TARGET_UNRESOLVED_OR_OUTSIDE_ADOPTED_USEFULNESS")
    if review["disposition"] != "ACCEPT_SCOPED_NO_UPDATE":
        reasons.append("INDEPENDENT_REVIEW_DECLINED")
    if design["study_sampling"] != "actual":
        reasons.append("NON_ACTUAL_ACQUISITION")
    return {"target": target, "target_enclosure": enclosure, "target_width": report["target_width"],
            "target_usefulness": expected, "study_sampling": report["study_sampling"],
            "acquisitions": expected_rows, "unmet_obligations": report["unmet_obligations"],
            "usable_for_no_update_assessment": not reasons, "reasons": reasons}


def review_empirical_generation_member(
    selection, *, adopted_selection_sha256, originals, protected_originals, ledger,
    publication_path, trust_raw, trust_sha256, now, max_age, local_verifier,
):
    """Check the original lineage, custody and native result with no training mutation."""
    return _review_member(selection, adopted_selection_sha256=adopted_selection_sha256, originals=originals,
                          protected_originals=protected_originals, ledger=ledger, publication_path=publication_path,
                          trust_raw=trust_raw, trust_sha256=trust_sha256, now=now, max_age=max_age,
                          local_verifier=local_verifier)


def adjudicate_empirical_generation_member(
    selection, *, adjudication, adopted_adjudication_sha256, empirical_proof_return_sha256=None, **context,
):
    """Authenticate an independent decision under the separate native held-out authority."""
    return _review_member(selection, adjudication=(adjudication, adopted_adjudication_sha256),
                          empirical_proof_return_sha256=empirical_proof_return_sha256, **context)


def _empirical_proof_companion(request, selection_pin, *, read, trust_raw, trust_sha256, now, max_age,
                               earliest, issuers, scientific_reviewer):
    companion = preflight_empirical_proof_return(
        request, read(selection_pin, LIMITS.bytes), expected_request_sha256=raw_digest(request),
        expected_selection_sha256=selection_pin, original=read, trust_raw=trust_raw, trust_sha256=trust_sha256,
        now=now, max_age=max_age,
    )
    require(earliest <= companion["origin"]["issued_at"], _PREFIX + "_EMPIRICAL_PROOF_CHRONOLOGY")
    require_independent_reviewer(issuers, scientific_reviewer, companion["origin"]["issuer"], companion["review"]["issuer"])
    return {**companion, "selection_sha256": selection_pin}


@dataclass(frozen=True)
class EmpiricalProofReplaySelection:
    verifier: EmpiricalScientificChainGeoLeanInstallation
    proposition_approval_sha256: str
    artifacts: Path


def _replay_empirical_proof(request, companion, prepared, selection, *, read, blocked):
    approval_pin = selection.proposition_approval_sha256
    approval = read(approval_pin, LIMITS.bytes)
    empirical_proposition_approval(approval, approval_pin, environment=companion["proof_environment_sha256"], blocked=blocked)
    capture = selection.verifier.execute(
        request, companion, prepared, discharge_original=read, blocked=blocked, artifact_directory=selection.artifacts,
    )
    store = ContentStore(selection.artifacts)
    checked = selection.verifier.verify_theorem_types(
        request, companion, capture_sha256=capture["capture_sha256"], proposition_approval=approval,
        adopted_proposition_approval_sha256=approval_pin, blocked=blocked,
        original=lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
    )
    require(checked["status"] == "VERIFIER_OWNED_EMPIRICAL_THEOREM_TYPES_CHECKED"
            and checked["capture_sha256"] == capture["capture_sha256"]
            and checked["request_sha256"] == raw_digest(request)
            and checked["return_sha256"] == companion["return_sha256"]
            and checked["proposition_approval_sha256"] == approval_pin
            and checked["local_kernel_replay_established"] is True
            and checked["training_credit_authorized"] is False, _PREFIX + "_EMPIRICAL_PROOF_REPLAY")
    return checked


def _review_empirical_full_scope_resources(selection_pin, request, companion, replay, *, conditional_resources,
                                           read, occupied, selected, **context):
    code = _PREFIX + "_FULL_SCOPE_RESOURCE"
    approval = fields(decode(read(selection_pin, LIMITS.bytes), LIMITS), ("format", *_FULL_RESOURCES), code + "_SELECTION")
    pins = [approval[role] for role in _FULL_RESOURCES]
    require(approval["format"] == FULL_SCOPE_RESOURCE_SELECTION and all(map(_digest, pins))
            and len(set(pins)) == len(pins) and occupied.isdisjoint(pins), code + "_SELECTION")
    occupied.update(pins)
    observation, attestation = approval["resource_observation"], approval["resource_attestation"]
    observed = decode(read(observation, LIMITS.bytes), LIMITS)
    require(type(observed) is dict and observed.get("format") == FULL_SCOPE_FORMAT, code + "_OBSERVATION")
    scope = observed.get("full_scope")
    require(type(scope) is dict and (scope.get("request_sha256"), scope.get("return_sha256"),
            scope.get("proposition_approval_sha256"))
            == (raw_digest(request), companion["return_sha256"], replay.proposition_approval_sha256), code + "_BINDING")
    outputs = [scope.get(role) for role in ("proof_capture_sha256", "type_receipt_sha256", "type_result_sha256")]
    require(all(map(_digest, outputs)) and occupied.isdisjoint(outputs), code + "_BINDING")
    previous_policy = decode(read(conditional_resources["tree_policy_sha256"], LIMITS.bytes), LIMITS)
    shared = {role: previous_policy[role] for role in SHARED_POLICY_ORIGINALS}
    reviewed = review_full_scope_resources(
        observation, attestation, binding=scope, read=read, occupied=occupied, verifier=replay.verifier,
        selected={**selected, **{role: approval[role] for role in _FULL_RESOURCES}},
        shared_tree_inputs=shared, proof_environment=companion["proof_environment_sha256"], **context,
    )
    return {**reviewed, "selection_sha256": selection_pin}


def _bind_empirical_full_scope_resource_result(resource, verified):
    require(resource["recorded_full_scope"]["type_result_sha256"] == raw_digest(full_scope_type_result(verified)),
            _PREFIX + "_FULL_SCOPE_RESOURCE_TYPE_RESULT")
    return {**resource, "current_type_result_matched": True}


def _review_member(
    selection, *, adopted_selection_sha256, originals, protected_originals, ledger,
    publication_path, trust_raw, trust_sha256, now, max_age, local_verifier, adjudication=None,
    empirical_proof_return_sha256=None, empirical_proof_replay=None, empirical_resource_selection_sha256=None,
    empirical_decision_selection_sha256=None,
):
    code = _PREFIX + "_SELECTION"
    require(type(selection) is bytes and raw_digest(selection) == adopted_selection_sha256
            and isinstance(originals, Mapping) and type(local_verifier) is ScientificChainGeoLeanInstallation, code)
    selected = decode(selection, LIMITS)
    require(type(selected) is dict and selected.get("format") in (SELECTION, MEASURED_SELECTION, TREE_MEASURED_SELECTION), code)
    measured = selected["format"] in (MEASURED_SELECTION, TREE_MEASURED_SELECTION)
    tree_measured = selected["format"] == TREE_MEASURED_SELECTION
    selected_roles = (*_SELECTED, *_RESOURCES) if measured else _SELECTED
    if tree_measured:
        selected_roles += ("resource_tree_policy",)
    fields(selected, ("format", *selected_roles), code)
    require(all(_digest(selected[key]) for key in selected_roles), code)
    require(type(trust_raw) is bytes and 0 < len(trust_raw) <= LIMITS.bytes
            and raw_digest(trust_raw) == trust_sha256, _PREFIX + "_TRUST")
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_PREFIX + "_TRUST")
    require(trust.fresh(now, max_age), _PREFIX + "_TRUST")
    protected = protected_originals
    require(type(protected) is frozenset and bool(protected) and all(map(_digest, protected)), _PREFIX + "_PROTECTED")
    occupied = {adopted_selection_sha256, trust_sha256, trust.identity(), *(selected[key] for key in selected_roles)}
    require(len(occupied) == 3 + len(selected_roles), code + "_ALIASES")
    blocked = trust.withdrawn | trust.advisories
    require(occupied.isdisjoint(blocked | protected), _PREFIX + "_RESTRICTED")
    read = original_reader(originals.__getitem__, blocked | protected, prefix=_PREFIX)
    selected_adjudication = None
    if adjudication is not None:
        raw, pin = adjudication
        require(tree_measured and type(raw) is bytes and raw_digest(raw) == pin
                and pin not in occupied | blocked | protected, _PREFIX + "_ADJUDICATION_SELECTION")
        selected_adjudication = fields(decode(raw, LIMITS), ("format", *assessment.PINS),
                                      _PREFIX + "_ADJUDICATION_SELECTION")
        require(selected_adjudication["format"] == assessment.SELECTION
                and selected_adjudication["member_selection_sha256"] == adopted_selection_sha256,
                _PREFIX + "_ADJUDICATION_SELECTION")
        occupied.add(pin)
    if empirical_proof_return_sha256 is not None:
        require(selected_adjudication is not None and _digest(empirical_proof_return_sha256)
                and empirical_proof_return_sha256 not in occupied | blocked | protected,
                _PREFIX + "_EMPIRICAL_PROOF_SELECTION")
        occupied.add(empirical_proof_return_sha256)
    if empirical_proof_replay is not None:
        require(empirical_proof_return_sha256 is not None
                and type(empirical_proof_replay) is EmpiricalProofReplaySelection
                and type(empirical_proof_replay.verifier) is EmpiricalScientificChainGeoLeanInstallation
                and isinstance(empirical_proof_replay.artifacts, Path)
                and _digest(empirical_proof_replay.proposition_approval_sha256)
                and empirical_proof_replay.proposition_approval_sha256 not in occupied | blocked | protected,
                _PREFIX + "_EMPIRICAL_PROOF_REPLAY_SELECTION")
        occupied.add(empirical_proof_replay.proposition_approval_sha256)
    if empirical_resource_selection_sha256 is not None:
        require(empirical_proof_replay is not None and _digest(empirical_resource_selection_sha256)
                and empirical_resource_selection_sha256 not in occupied | blocked | protected,
                _PREFIX + "_FULL_SCOPE_RESOURCE_SELECTION")
        occupied.add(empirical_resource_selection_sha256)
    if empirical_decision_selection_sha256 is not None:
        require(empirical_resource_selection_sha256 is not None and _digest(empirical_decision_selection_sha256)
                and empirical_decision_selection_sha256 not in occupied | blocked | protected,
                _PREFIX + "_FULL_SCOPE_DECISION_SELECTION")
        occupied.add(empirical_decision_selection_sha256)

    def document(role, keys):
        return fields(decode(read(selected[role], LIMITS.bytes), LIMITS), keys, _PREFIX + "_" + role.upper())

    design = document("design", ("format", "scope", "task_id", "target", "study_sampling", "acquisition_law_sha256",
                                  "intended_use_sha256", "conditional_premises", "roster"))
    target = fields(design["target"], ("id", "horizon_id", "horizon", "maximum_useful_width"), _PREFIX + "_TARGET")
    fields(target["horizon"], ("start", "end"), _PREFIX + "_TARGET")
    require(design["format"] in (DESIGN, ADOPTED_DESIGN) and design["scope"] == _SCOPE
            and design["study_sampling"] in ("actual", "hypothetical", "synthetic")
            and all(type(value) is str and value for value in (design["task_id"], target["id"], target["horizon_id"]))
            and rational(target["horizon"]["start"]) < rational(target["horizon"]["end"])
            and rational(target["maximum_useful_width"]) >= 0, _PREFIX + "_DESIGN")
    premises = design["conditional_premises"]
    require(type(premises) is list and bool(premises) and all(type(item) is str and item for item in premises)
            and len(set(premises)) == len(premises), _PREFIX + "_PREMISES")
    policy_pins = [design["acquisition_law_sha256"], design["intended_use_sha256"]]
    require(all(map(_digest, policy_pins)) and len(set(policy_pins)) == len(policy_pins)
            and occupied.isdisjoint(policy_pins), _PREFIX + "_POLICY")
    occupied.update(policy_pins)
    law_raw, intent_raw = (read(pin, LIMITS.bytes) for pin in policy_pins)
    design_index = _roster(design["roster"], released=False)

    release = document("release", ("format", "design_sha256", "publication_sha256", "source_sha256", "claim_sha256",
                                    "packet_sha256", "acquisition_started_at", "acquisition_finished_at",
                                    "acquisitions"))
    require(release["format"] == RELEASE and release["design_sha256"] == selected["design"]
            and _roster(release["acquisitions"], released=True) == design_index, _PREFIX + "_RELEASE")
    released = {row["content_digests"][0] for row in release["acquisitions"] if row["partition"] == "withheld"}
    require(released == protected, _PREFIX + "_PROTECTED")
    data_pins = {pin for row in release["acquisitions"] for pin in row["content_digests"]}
    release_pins = {release[key] for key in ("publication_sha256", "source_sha256", "claim_sha256", "packet_sha256")}
    require(len(release_pins) == 4 and all(map(_digest, release_pins))
            and (release_pins | data_pins).isdisjoint(occupied | blocked)
            and release_pins.isdisjoint(data_pins), _PREFIX + "_RELEASE_ALIASES")
    occupied.update(release_pins | data_pins)

    review = document("review", ("format", "scope", "generation", "reward_contract_sha256", "reward_event_id",
                                  "design_sha256", "release_sha256", "formal_selection_sha256", "formal_handoff_sha256",
                                  "proof_report_sha256", "scientific_sha256", "disposition"))
    require((review["format"], review["scope"], review["generation"], review["reward_contract_sha256"],
             review["design_sha256"], review["release_sha256"], review["formal_selection_sha256"])
            == (REVIEW, _SCOPE, selected["generation"], selected["reward_contract"], selected["design"],
                selected["release"], selected["formal_selection"])
            and review["disposition"] in ("ACCEPT_SCOPED_NO_UPDATE", "DECLINE"), _PREFIX + "_REVIEW")
    checked_pins = {review[key] for key in ("formal_handoff_sha256", "proof_report_sha256", "scientific_sha256")}
    require(len(checked_pins) == 3 and all(map(_digest, checked_pins))
            and occupied.isdisjoint(checked_pins) and checked_pins.isdisjoint(blocked), _PREFIX + "_REVIEW_ALIASES")
    occupied.update(checked_pins)

    signers, evidence, timestamps = [], {}, {}
    for role, purpose in (("design", "protocol-commitment"), ("release", "origin"), ("review", "review")):
        clock, signer, refs = _signed_statement(
            role, selected[role], selected[role + "_attestation"], purpose=purpose, trust=trust, now=now,
            read=read, occupied=occupied,
        )
        timestamps[role] = clock
        evidence[role] = {"issuer": signer, "issued_at": clock, **refs}
        signers.append(signer)
    started, finished = release["acquisition_started_at"], release["acquisition_finished_at"]
    require(type(started) is type(finished) is int
            and timestamps["design"] < started <= finished <= timestamps["release"] <= timestamps["review"],
            _PREFIX + "_CHRONOLOGY")

    proposal = read(selected["proposal"], LIMITS.bytes)
    reward_raw = read(selected["reward_contract"], LIMITS.bytes)
    request = read(selected["task_request"], LIMITS.bytes)
    reward = _contract(decode(reward_raw, LIMITS))
    empirical = reward["credit_scope"] == EMPIRICAL_CREDIT
    require(empirical == (selected_adjudication is not None), _PREFIX + "_CREDIT_AUTHORITY")
    request_doc = decode(request, LIMITS)
    require(type(request_doc) is dict and type(request_doc.get("target_horizon")) is dict,
            _PREFIX + "_GENERATION_TASK")
    horizon = request_doc["target_horizon"]
    require((reward["task_id"], reward["reward_event_id"], reward["source_digest"], reward["root_digest"],
             reward["required_profile"], reward["permitted_assumptions"])
            == (design["task_id"], review["reward_event_id"], release["source_sha256"], release["packet_sha256"],
                PROFILE, premises)
            and reward["ceilings"] == {"identified_target_width": target["maximum_useful_width"]}
            and (request_doc.get("request_id"), request_doc.get("target_id"), request_doc.get("study_sampling"),
                 request_doc.get("maximum_useful_width"), horizon.get("horizon_id"),
                 {key: horizon.get(key) for key in ("start", "end")})
            == (design["task_id"], target["id"], design["study_sampling"], target["maximum_useful_width"],
                target["horizon_id"], target["horizon"]), _PREFIX + "_GENERATION_TASK")
    generation = verify_generation(proposal, ledger=ledger, generation=selected["generation"],
                                   trust=trust, now=now, max_age=max_age, request=request, contract=reward_raw,
                                   partition="withheld" if empirical else "fit")
    deps = set()
    for item in generation["dependencies"].values():
        deps.update((item,) if type(item) is str else item)
    require(deps.isdisjoint(blocked), _PREFIX + "_GENERATION_RESTRICTED")
    parties = (*signers, generation["reviewer"], decode(proposal, LIMITS)["evaluator_id"])
    issuers = trust.issuers
    require(all(name in issuers and issuers[name]["valid_from"] <= now <= issuers[name]["valid_until"]
                for name in parties), _PREFIX + "_ROLE_AUTHORITY")
    keys = {raw_digest(bytes.fromhex(issuers[name]["public_key"])) for name in parties}
    require(len(keys) == len(parties) and (set(parties) | keys).isdisjoint(blocked), _PREFIX + "_ROLE_INDEPENDENCE")
    # Only the separately approved formal-publication consumer may open
    # the released measurement originals after the signed custody preflight.
    formal_selection = read(selected["formal_selection"], LIMITS.bytes)
    formal_request = decode(formal_selection, LIMITS)
    require(type(formal_request) is dict
            and formal_request.get("format") == (NATIVE_FORMAL_SELECTION if empirical else FORMAL_SELECTION)
            and (formal_request.get("publication_sha256"), formal_request.get("handoff_sha256"),
                 formal_request.get("proof_report_sha256")) ==
            (release["publication_sha256"], review["formal_handoff_sha256"], review["proof_report_sha256"]),
            _PREFIX + "_FORMAL_SELECTION")
    if empirical:
        require(generation["authority_scope"] == EMPIRICAL_AUTHORITY_SCOPE
                and generation["empirical_environment_sha256"] == formal_request.get("proof_environment_sha256")
                and design["format"] == ADOPTED_DESIGN, _PREFIX + "_EMPIRICAL_GENERATION")
    resources = None
    if measured:
        resources = review_member_resources(
            selected["resource_observation"], selected["resource_attestation"], read=read, trust=trust,
            now=now, max_age=max_age, occupied=occupied, parties=parties, selected=selected, release=release,
            review=review, reward=reward, verifier=local_verifier, earliest=timestamps["release"],
            proof_environment=formal_request.get("proof_environment_sha256"),
        )
    original_claim = decode(read(release["claim_sha256"], LIMITS.bytes), LIMITS)
    require(type(original_claim) is dict and original_claim.get("source") == release["source_sha256"]
            and original_claim.get("claim") == request_doc, _PREFIX + "_GENERATION_TASK")
    adopted_policy = None
    if design["format"] == ADOPTED_DESIGN:
        adopted_policy = review_adopted_member_policy(
            law_raw, intent_raw, source_raw=read(release["source_sha256"], LIMITS.bytes), design=design,
            design_roster=design_index, reward=reward, unavailable=blocked | protected,
        )
    adjudication_review = None
    if empirical:
        prospective = {
            "generation": selected["generation"], "reward_contract_sha256": selected["reward_contract"],
            "reward_event_id": reward["reward_event_id"], "task_request_sha256": selected["task_request"],
            "design_sha256": selected["design"], "acquisition_law_sha256": design["acquisition_law_sha256"],
            "intended_use_sha256": design["intended_use_sha256"], "target": target,
        }
        acquired = {
            "release_sha256": selected["release"], "formal_selection_sha256": selected["formal_selection"],
            "formal_handoff_sha256": review["formal_handoff_sha256"], "proof_report_sha256": review["proof_report_sha256"],
            "scientific_sha256": review["scientific_sha256"], "packet_sha256": release["packet_sha256"],
            "resource_observation_sha256": resources["observation_sha256"],
            "resource_attestation_sha256": resources["attestation_sha256"],
            "release_acquisitions_sha256": raw_digest(canonical(release["acquisitions"], LIMITS)),
        }
        adjudication_review = assessment.prepare_adjudication(
            selected_adjudication, prospective=prospective, acquired=acquired,
            parties=(*parties, resources["observer"]), owner=evidence["design"]["issuer"],
            activated_at=generation["activated_at"], acquisition_started_at=started,
            reviewed_at=max(timestamps["review"], resources["issued_at"]), trust=trust, now=now, max_age=max_age,
            read=read, occupied=occupied,
        )
    formal_context = dict(
        adopted_digest=selected["formal_selection"], publication_path=publication_path,
        trust_raw=trust_raw, trust_sha256=trust_sha256, original=read, now=now, max_age=max_age,
        local_verifier=local_verifier,
    )
    prepared = None
    if empirical_proof_replay is None:
        formal = review_handoff(formal_selection, **formal_context)
    else:
        formal, _, prepared = _review_handoff(formal_selection, **formal_context)
    require(formal["local_kernel_replay_established"] is True
            and timestamps["release"] <= formal["started_at"] <= formal["review"]["issued_at"] <= timestamps["review"],
            _PREFIX + "_FORMAL_REPLAY")
    report_raw = read(review["proof_report_sha256"], LIMITS.bytes)
    report = decode(report_raw, LIMITS)
    projection = _project_member(formal, report, design, release, review)
    if adopted_policy is None:
        projection["usable_for_no_update_assessment"] = False
        projection["reasons"].append("TYPED_ACQUISITION_LAW_AND_INTENDED_USE_REQUIRED")
    receipt = {
        "format": RESULT, "status": "OPEN", "scope": _SCOPE, "selection_sha256": adopted_selection_sha256,
        "generation_id": selected["generation"], "reward_event_id": review["reward_event_id"],
        "generation_dependencies": generation["dependencies"], "signed_originals": evidence,
        "acquisition_law_sha256": policy_pins[0], "intended_use_sha256": policy_pins[1],
        "publication_sha256": release["publication_sha256"], "scientific_sha256": review["scientific_sha256"],
        "proof_report_sha256": review["proof_report_sha256"], "native_result": formal["local_conditional_replay"],
        "conditional_premises": premises, "received_decision": review["disposition"], **projection,
        **({"adopted_policy": adopted_policy} if adopted_policy is not None else {}),
        **({"observed_verifier_resources": resources} if measured else {}),
        "resource_budget": reward["resource_budget"], "resource_budget_established": False,
        "empirical_qualification_established": False, "training_credit_granted": False,
        "reward_event_consumed": False, "weight_update_authorized": False, "promotion_authorized": False,
    }
    if adjudication_review is None:
        return receipt
    require_independent_reviewer(issuers, adjudication_review["decision_authority"]["signer"],
                                 formal["origin"]["issuer"], formal["review"]["issuer"])
    require(formal["local_conditional_replay"].get("status") == "VERIFIER_OWNED_CONDITIONAL_REPLAY_CHECKED",
            _PREFIX + "_NATIVE_OUTCOME")
    result = assessment.adjudicated_result(adjudication_review, projection, resources, member_receipt=receipt,
                                            received_native_outcome="CONDITIONAL")
    require(empirical_proof_return_sha256 is None or projection["target_usefulness"] == "WITHIN_LIMIT",
            _PREFIX + "_EMPIRICAL_PROOF_REQUEST_UNAVAILABLE")
    if projection["target_usefulness"] == "WITHIN_LIMIT":
        proof_request = prepare_empirical_proof_request(
            request, report_raw, generation=selected["generation"], release_sha256=selected["release"],
            formal=formal, target=target,
        )
        result["empirical_proof_request"] = decode(proof_request, LIMITS)
        result["empirical_proof_request_sha256"] = raw_digest(proof_request)
        if empirical_proof_return_sha256 is not None:
            result["empirical_proof_companion"] = _empirical_proof_companion(
                proof_request, empirical_proof_return_sha256, read=read, trust_raw=trust_raw,
                trust_sha256=trust_sha256, now=now, max_age=max_age, earliest=formal["review"]["issued_at"],
                issuers=issuers, scientific_reviewer=adjudication_review["decision_authority"]["signer"],
            )
            if empirical_proof_replay is not None:
                companion = result["empirical_proof_companion"]
                observed = None
                if empirical_resource_selection_sha256 is not None:
                    scientific_reviewer = adjudication_review["decision_authority"]
                    observed = _review_empirical_full_scope_resources(
                        empirical_resource_selection_sha256, proof_request, companion, empirical_proof_replay,
                        conditional_resources=resources, read=read, occupied=occupied, selected=selected,
                        trust=trust, now=now, max_age=max_age, release=release, review=review, reward=reward,
                        parties=(*parties, formal["origin"]["issuer"], formal["review"]["issuer"],
                                 companion["origin"]["issuer"], companion["review"]["issuer"], scientific_reviewer["signer"]),
                        earliest=max(companion["review"]["issued_at"], scientific_reviewer["issued_at"]),
                    )
                verified = _replay_empirical_proof(proof_request, companion, prepared, empirical_proof_replay,
                                                    read=read, blocked=blocked)
                result["empirical_full_scope_replay"] = verified
                if observed is None:
                    result["reasons"].append("FULL_SCOPE_PROCESS_TREE_OBSERVATION_REQUIRED")
                else:
                    result["empirical_full_scope_resources"] = _bind_empirical_full_scope_resource_result(observed, verified)
                    if observed["resource_budget_established"] is not True:
                        result["reasons"].append("FULL_SCOPE_PROCESS_TREE_BUDGET_UNESTABLISHED")
                if empirical_decision_selection_sha256 is None:
                    result["reasons"].append("FULL_SCOPE_EMPIRICAL_DECISION_REQUIRED")
                else:
                    decision = assessment.review_full_scope_decision(
                        empirical_decision_selection_sha256, conditional=adjudication_review, projection=projection,
                        resource=result["empirical_full_scope_resources"],
                        parties=(*parties, resources["observer"], formal["origin"]["issuer"], formal["review"]["issuer"],
                                 companion["origin"]["issuer"], companion["review"]["issuer"]),
                        trust=trust, now=now, max_age=max_age, read=read, occupied=occupied,
                    )
                    result["empirical_full_scope_decision"] = decision
                    result["conditional_adjudication"] = {key: result[key] for key in (
                        "received_native_outcome", "received_scientific_disposition", "decision_sha256", "reasons",
                    )}
                    full_resources = result["empirical_full_scope_resources"]
                    reasons = assessment.full_scope_reward_reasons(verified, full_resources, decision)
                    result.update(eligibility="REFUSED" if reasons else "ELIGIBLE", reasons=reasons,
                                  received_native_outcome=("OPEN" if "FULL_SCOPE_NATIVE_PROOF_UNESTABLISHED" in reasons else "PROVED"),
                                  received_scientific_disposition=decision["received_scientific_disposition"],
                                  scoped_empirical_support=decision["scoped_empirical_support"])
    if result["eligibility"] == "ELIGIBLE":
        decision = result["empirical_full_scope_decision"]
        observed = result["empirical_full_scope_resources"]
        companion = result["empirical_proof_companion"]
        # Use the independently observed originals for retry identity. A fresh
        # local replay checks the same types with a distinct capture.
        result["settlement_binding"] = {
            "generation": selected["generation"], "proposal_sha256": selected["proposal"],
            "task_request_sha256": selected["task_request"], "reward_contract_sha256": selected["reward_contract"],
            "reward_event_id": reward["reward_event_id"], "member_selection_sha256": adopted_selection_sha256,
            "adjudication_selection_sha256": adjudication[1], "protocol_sha256": result["protocol_sha256"],
            "decision_sha256": decision["decision_sha256"], "release_sha256": selected["release"],
            "formal_handoff_sha256": review["formal_handoff_sha256"],
            "proof_report_sha256": review["proof_report_sha256"], "scientific_sha256": review["scientific_sha256"],
            "full_scope": {**observed["recorded_full_scope"], "proof_selection_sha256": companion["selection_sha256"],
                           "decision_selection_sha256": decision["selection_sha256"],
                           "decision_attestation_sha256": decision["decision_authority"]["attestation_sha256"],
                           "calculation_sha256": decision["calculation_sha256"],
                           "resource_selection_sha256": observed["selection_sha256"],
                           "conditional_decision_sha256": result["conditional_adjudication"]["decision_sha256"],
                           **{"resource_" + role: observed[role] for role in (
                               "observation_sha256", "attestation_sha256", "workload_report_sha256", "tree_policy_sha256",
                               "tree_start_sha256", "tree_session_sha256", "tree_terminal_sha256",
                           )}},
        }
        authority_records = (resources, result["decision_authority"], formal["origin"], formal["review"],
                             companion["origin"], companion["review"], observed, decision["decision_authority"])
        signatures = {authority[role] for authority in authority_records
                      for role in ("attestation_sha256", "payload_sha256", "signature_sha256")}
        artifacts = set(result["empirical_full_scope_replay"]["outputs"].values()) | set(companion["proof_artifacts"].values())
        result["settlement_authority"] = {
            "generation_dependencies": sorted(occupied | deps | signatures | artifacts),
            "activation_authority": generation["dependencies"]["generation_signatures"],
            "issuers": sorted({*parties, *(authority.get("observer") or authority.get("issuer") or authority["signer"]
                                          for authority in authority_records)}),
            "fresh_signatures": [authority["issued_at"] for authority in authority_records],
        }
    return {**result, "adjudication_selection_sha256": adjudication[1], "trust_sha256": trust_sha256}
