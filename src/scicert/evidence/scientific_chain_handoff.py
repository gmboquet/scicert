"""Authenticate the GeoLean return for an exact published scientific chain."""

import argparse
from dataclasses import replace
from io import BytesIO
from pathlib import Path
import re
from time import time

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.lean_audit import ALLOWED
from ..core.store import ContentStore
from ..numerics.rational import interval, rational
from ..policy.trust_snapshot import read_trust_snapshot
from . import scientific_chain_publication as publication
from .attestations import require_independent_reviewer
from .geolean_handoff_common import (
    LIMITS, MAX_ORIGINAL_BYTES, authenticate, claim_statement_pins, fields, named_axiom_audits,
    original_reader, proof_artifacts,
)
from .host_originals import HostOriginals
from .scientific_chain_local_replay import ROLE_THEOREMS, THEOREM
from .scientific_chain_replay import NATIVE_SCOPE, REQUEST_FORMAT, _premise_digests, _replay_budget
from .scientific_chain_semantic import (
    ALL_MEASUREMENTS, ALL_MEASUREMENTS_WITH_CLIMATE_PROXY, DISCOVERY_LIMITS, evaluate_scientific_chain_source,
)
from .workload_measurement import _digest


SELECTION = "scicert-scientific-chain-geolean-handoff-selection/1"
NATIVE_SELECTION = "scicert-scientific-chain-geolean-handoff-selection/2"
HANDOFF = "scicert-scientific-chain-geolean-handoff/1"
NATIVE_HANDOFF = "scicert-scientific-chain-geolean-handoff/2"
REPLAY = "scicert-scientific-chain-geolean-checked-replay/1"
NATIVE_REPLAY = "scicert-scientific-chain-geolean-checked-replay/2"
IMPORTS = "scicert-scientific-chain-geolean-imports/1"
OBJECTS = "scicert-scientific-chain-geolean-objects/1"
FIXTURE = "scicert-scientific-chain-geolean-fixture/1"
ROLE_STATEMENT = "scicert-scientific-chain-geolean-role-statement/1"
COMMAND = "scicert-scientific-chain-geolean-command/1"
ORIGIN = "scicert-scientific-chain-geolean-origin/1"
REVIEW = "scicert-scientific-chain-geolean-review/1"
RESULT = "scicert-scientific-chain-geolean-intake/1"
AFFINE_RESULT = "scicert-scientific-chain-installed-affine-replay/1"
NATIVE_RESULT = "scicert-scientific-chain-installed-measured-replay/1"
EMPIRICAL_PROOF_REQUEST = "scicert-scientific-chain-empirical-proof-request/1"
EMPIRICAL_PROOF_SELECTION = "scicert-scientific-chain-empirical-proof-return-selection/1"
EMPIRICAL_PROOF_RETURN = "scicert-scientific-chain-empirical-proof-return/1"
EMPIRICAL_PROOF_STATEMENT = "scicert-scientific-chain-empirical-proof-statement/1"
EMPIRICAL_PROOF_ATTESTATION = "scicert-scientific-chain-empirical-proof-attestation/1"
EMPIRICAL_PROOF_THEOREM = "ScientificChainEmpirical.originalsTargetEnclosure"
AFFINE_SCOPE = "NATIVE_PUBLISHED_AFFINE_CONDITIONAL_REPORT"
AFFINE_OBLIGATION = "APPLICABLE_ORIGINAL_BYTE_NATIVE_CLOSURE_REQUIRED"
TASK = "GL-W48-SCI01-HANDOFF"
INTAKE = "GEOLEAN-IN-W48-SCI01"
UPSTREAM = ("GL-W39-A04-HANDOFF", "GL-W41-A01-HANDOFF", "GL-W44-A01-HANDOFF")
PROOF_PINS = ("compiler_sha256", "proof_source_sha256", "import_inventory_sha256",
              "proof_object_sha256", "axiom_log_sha256", "fixture_sha256", "command_sha256")
_CODE = "SCIENTIFIC_CHAIN_GEOLEAN"
_INSTALLED_LIMITS = replace(DISCOVERY_LIMITS, bytes=DISCOVERY_LIMITS.bytes + LIMITS.bytes,
                            nodes=DISCOVERY_LIMITS.nodes + LIMITS.nodes, depth=DISCOVERY_LIMITS.depth + 1)
_EMPIRICAL_ARTIFACTS = ("proof_source_sha256", "proof_object_sha256", "axiom_log_sha256")


def origin_statement(handoff_sha256, publication_sha256, replay_sha256):
    return {"format": ORIGIN, "handoff_sha256": handoff_sha256,
            "publication_sha256": publication_sha256, "replay_sha256": replay_sha256}


def review_statement(handoff_sha256, publication_sha256, replay_sha256, origin_attestation_sha256):
    return {**origin_statement(handoff_sha256, publication_sha256, replay_sha256), "format": REVIEW,
            "origin_attestation_sha256": origin_attestation_sha256}


def fixture_statement(context):
    return {"format": FIXTURE, **context}


def role_statement(role, context, branch_sha256):
    """Describe the exact original branch and report selected for a named proof."""
    return {
        "format": ROLE_STATEMENT, "role": role, "declaration": ROLE_THEOREMS[role],
        "publication_sha256": context["publication_sha256"], "candidate": context["candidate"],
        "geolean_revision": context["geolean_revision"],
        "proof_environment_sha256": context["proof_environment_sha256"],
        "proof_report_sha256": context["proof_report_sha256"],
        "original_roles": context["original_roles"], "observations": context["observations"],
        "branch_sha256": branch_sha256,
    }


def prepare_empirical_proof_request(request_raw, report_raw, *, generation, release_sha256, formal, target):
    """Pin one original scientific claim for a separate proof that discharges its premises."""
    code = _CODE + "_EMPIRICAL_REQUEST"
    request = decode(request_raw, DISCOVERY_LIMITS)
    fields(target, ("id", "horizon_id", "horizon", "maximum_useful_width"), code)
    fields(target["horizon"], ("start", "end"), code)
    require(type(request) is dict and type(request.get("request_id")) is str and bool(request["request_id"])
            and type(request.get("target_horizon")) is dict and request.get("study_sampling") == "actual", code)
    horizon = request["target_horizon"]
    require((request.get("target_id"), request.get("maximum_useful_width"), horizon.get("horizon_id"),
             horizon.get("start"), horizon.get("end"))
            == (target["id"], target["maximum_useful_width"], target["horizon_id"],
                target["horizon"]["start"], target["horizon"]["end"]), code + "_TARGET")
    require(type(report_raw) is bytes and raw_digest(report_raw) == formal["proof_report_sha256"], code + "_REPORT")
    report = decode(report_raw, LIMITS)
    require(type(report) is dict and (report.get("request_id"), report.get("study_sampling"), report.get("target_id"),
                                      report.get("horizon_id"), report.get("horizon"), report.get("maximum_useful_width"))
            == (request["request_id"], "actual", target["id"], target["horizon_id"], target["horizon"],
                target["maximum_useful_width"]), code + "_REPORT")
    enclosure = report["target_enclosure"]
    lower, upper = interval(enclosure)
    require(upper - lower <= rational(target["maximum_useful_width"]), code + "_USEFULNESS")
    require(formal["local_kernel_replay_established"] is True
            and formal["local_conditional_replay"]["status"] == "VERIFIER_OWNED_CONDITIONAL_REPLAY_CHECKED", code)
    originals = {key: formal[key] for key in (
        "publication_sha256", "handoff_sha256", "proof_report_sha256", "scientific_sha256", "proof_environment_sha256",
    )}
    require(all(map(_digest, (*originals.values(), generation, release_sha256))), code + "_ORIGINALS")
    roles, observations = formal["original_roles"], formal["observations"]
    require(type(roles) is dict and {"packet", "request", "source"} <= roles.keys()
            and all(map(_digest, roles.values())) and type(observations) is list and bool(observations), code + "_ORIGINALS")
    premises = formal["remaining_premises"]
    require(type(premises) is list and bool(premises) and all(type(premise) is str and premise.strip() for premise in premises)
            and len(set(premises)) == len(premises), code + "_PREMISES")
    request_pin = raw_digest(request_raw)
    return canonical({
        "format": EMPIRICAL_PROOF_REQUEST,
        "generation": generation, "release_sha256": release_sha256, "task_request_sha256": request_pin,
        "statement": {"scope": "original-admitted-world-target-enclosure", "request_id": request["request_id"],
                      "target": target, "enclosure": enclosure},
        "source_closure": {**originals, "original_roles": roles, "observations": observations,
                           "proof_originals": proof_originals(formal)},
        "required_premise_discharges": [
            {"ordinal": index, "premise_sha256": raw_digest(canonical(premise, LIMITS)), "premise": premise}
            for index, premise in enumerate(premises)
        ],
    }, LIMITS)


def object_inventory(imports, imports_sha256):
    return {
        "format": OBJECTS, "proof_environment_sha256": imports["proof_environment_sha256"],
        "import_inventory_sha256": imports_sha256,
        "modules": {name: entry["object_sha256"] for name, entry in imports["modules"].items()},
    }


def proof_originals(intake):
    """Project the exact archived proof originals selected for installed replay."""
    code = _CODE + "_PROOF_ORIGINALS"
    keys = {
        "environment_sha256": "proof_environment_sha256", "compiler_sha256": "compiler_sha256",
        "imports_sha256": "import_inventory_sha256", "objects_sha256": "objects_sha256",
        "proof_source_sha256": "proof_source_sha256", "proof_object_sha256": "proof_object_sha256",
    }
    require(type(intake) is dict, code)
    origins = {role: intake.get(name) for role, name in keys.items()}
    require(all(map(_digest, origins.values())) and len(set(origins.values())) == len(origins), code)
    return origins


def empirical_proof_attestation(request_sha256, return_sha256, *, origin_attestation_sha256=None):
    """Signing body for the producer or the independent reviewer of the exact return."""
    body = {"format": EMPIRICAL_PROOF_ATTESTATION, "request_sha256": request_sha256, "return_sha256": return_sha256}
    if origin_attestation_sha256 is not None:
        body["origin_attestation_sha256"] = origin_attestation_sha256
    return body


def _empirical_return_claims(request, request_pin, returned, code):
    target = {"format": EMPIRICAL_PROOF_STATEMENT, "request_sha256": request_pin,
              "declaration": EMPIRICAL_PROOF_THEOREM, "statement": request["statement"]}
    statements = {"target": target}
    discharges = returned["premise_discharges"]
    required = request["required_premise_discharges"]
    require(type(required) is list and required and type(discharges) is list and len(discharges) == len(required),
            code + "_PREMISES")
    for index, (premise, discharge) in enumerate(zip(required, discharges, strict=True)):
        fields(premise, ("ordinal", "premise_sha256", "premise"), code + "_PREMISES")
        fields(discharge, ("ordinal", "premise_sha256", "original_sha256"), code + "_PREMISES")
        require(type(premise["ordinal"]) is type(discharge["ordinal"]) is int
                and premise["ordinal"] == discharge["ordinal"] == index
                and type(premise["premise"]) is str and premise["premise"].strip()
                and discharge["premise_sha256"] == premise["premise_sha256"]
                == raw_digest(canonical(premise["premise"], LIMITS))
                and _digest(discharge["original_sha256"]), code + "_PREMISES")
        statements[f"premise-{index}"] = {
            "format": EMPIRICAL_PROOF_STATEMENT, "request_sha256": request_pin,
            "declaration": f"ScientificChainEmpirical.dischargePremise{index}", "statement": discharge,
        }
    claims = {role: {"declaration": statement["declaration"],
                     "statement_sha256": raw_digest(canonical(statement, LIMITS))}
              for role, statement in statements.items()}
    require(returned["claims"] == claims, code + "_CLAIM")
    return claims


def preflight_empirical_proof_return(
    request_raw, selection_raw, *, expected_request_sha256, expected_selection_sha256,
    original, trust_raw, trust_sha256, now, max_age,
):
    """Authenticate original full-scope proof materials without granting native or field authority."""
    code = _CODE + "_EMPIRICAL_RETURN"
    for raw, pin in ((request_raw, expected_request_sha256), (selection_raw, expected_selection_sha256),
                     (trust_raw, trust_sha256)):
        require(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == pin, code + "_SELECTION")
    request = fields(decode(request_raw, LIMITS), (
        "format", "generation", "release_sha256", "task_request_sha256", "statement", "source_closure",
        "required_premise_discharges",
    ), code + "_REQUEST")
    selection = fields(decode(selection_raw, LIMITS), (
        "format", "request_sha256", "return_sha256", "origin_attestation_sha256", "review_attestation_sha256",
    ), code + "_SELECTION")
    require(request["format"] == EMPIRICAL_PROOF_REQUEST and request_raw == canonical(request, LIMITS)
            and selection["format"] == EMPIRICAL_PROOF_SELECTION
            and selection["request_sha256"] == expected_request_sha256, code + "_REQUEST")
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=code + "_TRUST")
    require(trust.fresh(now, max_age), code + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    read = original_reader(original, blocked, prefix=code)
    closure = fields(request["source_closure"], (
        "publication_sha256", "handoff_sha256", "proof_report_sha256", "scientific_sha256", "proof_environment_sha256",
        "original_roles", "observations", "proof_originals",
    ), code + "_REQUEST")
    roles, observations = closure["original_roles"], closure["observations"]
    require(type(roles) is dict and {"source", "request", "packet"} <= roles.keys()
            and type(observations) is list and all(type(row) is dict and _digest(row.get("sha256"))
                                                   for row in observations), code + "_REQUEST")
    prior = fields(closure["proof_originals"], (
        "environment_sha256", "compiler_sha256", "imports_sha256", "objects_sha256", "proof_source_sha256",
        "proof_object_sha256",
    ), code + "_REQUEST")
    original_pins = (
        request["generation"], request["release_sha256"], request["task_request_sha256"],
        *(closure[role] for role in ("publication_sha256", "handoff_sha256", "proof_report_sha256",
                                     "scientific_sha256", "proof_environment_sha256")),
        *roles.values(), *(row["sha256"] for row in observations), *prior.values(),
    )
    require(all(map(_digest, original_pins)) and prior["environment_sha256"] == closure["proof_environment_sha256"],
            code + "_REQUEST")
    return_pin = selection["return_sha256"]
    origin_pin, review_pin = selection["origin_attestation_sha256"], selection["review_attestation_sha256"]
    selected_pins = (expected_request_sha256, expected_selection_sha256, trust_sha256, return_pin, origin_pin, review_pin)
    require(all(map(_digest, selected_pins)) and len(set(selected_pins)) == len(selected_pins)
            and set(selected_pins).isdisjoint(original_pins), code + "_ALIAS")
    occupied = {trust.identity(), *original_pins, *selected_pins}
    require(occupied.isdisjoint(blocked), code + "_RESTRICTED")
    returned = fields(decode(read(return_pin, LIMITS.bytes), LIMITS), (
        "format", "request_sha256", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256",
        *_EMPIRICAL_ARTIFACTS, "claims", "premise_discharges", "named_axiom_audits", "origin_issuer", "review_issuer",
    ), code)
    require(returned["format"] == EMPIRICAL_PROOF_RETURN and returned["request_sha256"] == expected_request_sha256
            and returned["proof_environment_sha256"] == prior["environment_sha256"]
            and returned["compiler_sha256"] == prior["compiler_sha256"], code + "_BINDING")
    claims = _empirical_return_claims(request, expected_request_sha256, returned, code)
    claim_pins = [claim["statement_sha256"] for claim in claims.values()]
    premise_originals = [row["original_sha256"] for row in returned["premise_discharges"]]
    fresh_pins = [*(returned[role] for role in _EMPIRICAL_ARTIFACTS), *claim_pins, *premise_originals]
    imports = returned["import_inventory_sha256"]
    require(_digest(imports) and (imports == prior["imports_sha256"] or imports not in occupied)
            and all(map(_digest, fresh_pins)) and len(set(fresh_pins)) == len(fresh_pins)
            and set(fresh_pins).isdisjoint(occupied | {imports}), code + "_ALIAS")
    occupied.update((*fresh_pins, imports))
    require(occupied.isdisjoint(blocked), code + "_RESTRICTED")

    origin, reviewer = returned["origin_issuer"], returned["review_issuer"]
    issuers = trust.issuers
    require(all(type(name) is str and name in issuers and issuers[name]["valid_from"] <= now <= issuers[name]["valid_until"]
                for name in (origin, reviewer)), code + "_ISSUER")
    require_independent_reviewer(issuers, reviewer, origin)
    auth = dict(subject=return_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=code)
    originated, origin_refs = authenticate(origin_pin, empirical_proof_attestation(expected_request_sha256, return_pin),
                                          signer=origin, purpose="origin", **auth)
    reviewed, review_refs = authenticate(
        review_pin, empirical_proof_attestation(expected_request_sha256, return_pin, origin_attestation_sha256=origin_pin),
        signer=reviewer, purpose="review", **auth,
    )
    require(originated <= reviewed <= now, code + "_CHRONOLOGY")
    audits = named_axiom_audits(returned["axiom_log_sha256"], returned["named_axiom_audits"], claims, read, prefix=code)
    compiler, count = proof_artifacts(returned, set(claim_pins), read, reserved=occupied, blocked=blocked,
                                     imports_format=IMPORTS, prefix=code)
    for pin in premise_originals:
        read(pin)
    return {"status": "AUTHENTICATED_EMPIRICAL_PROOF_RETURN", "request_sha256": expected_request_sha256,
            "return_sha256": return_pin, "proof_environment_sha256": returned["proof_environment_sha256"],
            "proof_artifacts": {key: returned[key] for key in ("compiler_sha256", "import_inventory_sha256",
                                                               *_EMPIRICAL_ARTIFACTS)},
            "claims": claims, "named_axiom_audits": audits, "premise_discharges": returned["premise_discharges"],
            "compiler_version": compiler, "import_count": count,
            "origin": {"issuer": origin, "issued_at": originated, **origin_refs},
            "review": {"issuer": reviewer, "issued_at": reviewed, **review_refs},
            "local_kernel_replay_established": False, "empirical_validation_established": False,
            "training_credit_authorized": False}


def _require_measured_native(request, report, observations, expected):
    code = _CODE + "_NATIVE_APPLICABILITY"
    binding = request.get("measurement_binding")
    require(binding in (ALL_MEASUREMENTS, ALL_MEASUREMENTS_WITH_CLIMATE_PROXY)
            and _digest(expected) and report["affine_accuracy_checked"] is True, code)
    roles = {"dated-chronology", "fossil-observations"}
    if binding == ALL_MEASUREMENTS_WITH_CLIMATE_PROXY:
        roles.add("climate-proxy")
    records = report["acquisitions"]
    require({row["role"] for row in records} == roles
            and all(row["measurement_replayed"] is True and row["content_digests"] for row in records)
            and {row["content_digests"][0] for row in records} == {row["sha256"] for row in observations}
            and len(records) == len(observations), code)
    require({"coupled_physics_accuracy", "original_measurement_binding",
             "discriminator_bounds_over_propagated_forcing_domain"}.isdisjoint(report["unmet_obligations"]), code)


def _role_coverage(local, signed_audits, claims, branches):
    code = _CODE + "_ROLE_AUDITS"
    audits = fields(local.get("role_axiom_audits"), ROLE_THEOREMS, code)
    roles = ("conditional_report", *ROLE_THEOREMS)
    fields(signed_audits, roles, code)
    fields(branches, ROLE_THEOREMS, code)
    main_audit = fields(local.get("axiom_audit"), ("printed", "passed", "axioms"), code)
    require(local.get("theorem") == THEOREM and main_audit["printed"] is main_audit["passed"] is True
            and all(map(_digest, branches.values())), code)
    claim_statement_pins(claims, roles, prefix=_CODE)
    for role, theorem in ROLE_THEOREMS.items():
        require(claims[role]["declaration"] == theorem, code, path=role)
        for evidence in (signed_audits[role], audits[role]):
            audit = fields(evidence, ("declaration", "printed", "passed", "axioms"), code)
            axioms = audit["axioms"]
            require(audit["declaration"] == theorem and audit["printed"] is audit["passed"] is True
                    and type(axioms) is list and all(type(name) is str and name in ALLOWED for name in axioms)
                    and axioms == sorted(set(axioms)), code, path=role)
    return {
        role: {
            "branch_sha256": branches[role], "statement_sha256": claims[role]["statement_sha256"],
            "archived_axiom_audit": signed_audits[role], "fresh_axiom_audit": audits[role],
        }
        for role in ROLE_THEOREMS
    }


def review_handoff(selection_raw, *, adopted_digest, publication_path, trust_raw, trust_sha256,
                   original, now, max_age, local_verifier=None):
    """Authenticate completed external evidence for its published original packet."""
    intake, _, _ = _review_handoff(
        selection_raw, adopted_digest=adopted_digest, publication_path=publication_path, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, local_verifier=local_verifier,
    )
    return intake


def replay_published_affine(packet_raw, replay_selection_raw, selection_raw, *, adopted_digest, publication_path,
                            trust_raw, trust_sha256, original, now, max_age, local_verifier, budget=None):
    """Replay an installed packet with the exact independently selected proof scope."""
    from .scientific_chain_local_replay import ScientificChainGeoLeanInstallation

    require(type(local_verifier) is ScientificChainGeoLeanInstallation, _CODE + "_LOCAL_VERIFIER")
    code = _CODE + "_INSTALLED_SELECTION"
    require(all(type(raw) is bytes and 0 < len(raw) <= DISCOVERY_LIMITS.bytes
                for raw in (packet_raw, replay_selection_raw)), code)
    packet_pin = raw_digest(packet_raw)
    selected = fields(decode(replay_selection_raw, DISCOVERY_LIMITS),
                      ("format", "packet_sha256", "scope", "expected_scientific_sha256"), code)
    expected = selected["expected_scientific_sha256"]
    require(selected["format"] == REQUEST_FORMAT and selected["packet_sha256"] == packet_pin
            and selected["scope"] == NATIVE_SCOPE and (expected is None or _digest(expected)), code)
    intake, scientific, _ = _review_handoff(
        selection_raw, adopted_digest=adopted_digest, publication_path=publication_path, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, local_verifier=local_verifier,
        selected_replay=(packet_raw, replay_selection_raw), budget=budget,
    )
    candidate, roles = intake["candidate"], intake["original_roles"]
    require(intake["local_kernel_replay_established"] is True, _CODE + "_LOCAL_VERIFIER")
    require(candidate == {"checker_build": build_identity(), "registry_digest": registry_identity()},
            _CODE + "_INSTALLED_CANDIDATE")
    role_proofs = intake.get("original_branch_proofs")
    native = "objects_sha256" in intake
    coverage = {"original_branch_proofs": role_proofs} if role_proofs is not None else None
    if native:
        require(coverage is not None, _CODE + "_ROLE_AUDITS")
        coverage["proof_originals"] = proof_originals(intake)
    return {
        "format": NATIVE_RESULT if native else AFFINE_RESULT, "status": "OPEN",
        "scope": NATIVE_SCOPE if native else AFFINE_SCOPE,
        "resolution": ("PUBLISHED_MEASURED_SCIENTIFIC_CHAIN_KERNEL_CHECKED" if native
                       else "PUBLISHED_AFFINE_CONDITIONAL_REPORT_KERNEL_CHECKED"),
        "packet_sha256": packet_pin, "request_digest": roles["replay_selection"],
        "original_source_sha256": roles["source"], "original_claim_sha256": roles["request"],
        "observations": intake["observations"], **candidate,
        "scientific_sha256": intake["scientific_sha256"], "scientific_result": scientific,
        "expected_scientific_digest_matched": expected is not None,
        "kernel_checked": True, "native_profile_replay_established": native,
        "empirical_validation_established": False, "training_credit_authorized": False,
        "qualification_status": "NOT_QUALIFIED", "geolean_intake": intake, "requested_scope": NATIVE_SCOPE,
        "training_readiness_established": False, "task_useful_accuracy_met": False,
        "unmet_obligations": [] if native else [AFFINE_OBLIGATION],
        **({"proof_coverage": coverage} if coverage is not None else {}),
    }


def _review_handoff(selection_raw, *, adopted_digest, publication_path, trust_raw, trust_sha256,
                    original, now, max_age, local_verifier, selected_replay=None, budget=None):
    require(type(selection_raw) is bytes and raw_digest(selection_raw) == adopted_digest, _CODE + "_SELECTION")
    selection = decode(selection_raw, LIMITS)
    require(type(selection) is dict and selection.get("format") in (SELECTION, NATIVE_SELECTION), _CODE + "_SELECTION")
    native = selection["format"] == NATIVE_SELECTION
    closure_fields = ("objects_sha256",) if native else ()
    fields(selection, (
        "format", "publication_sha256", "handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256",
        "geolean_revision", "proof_environment_sha256", "claims", "upstream", "proof_report_sha256", *closure_fields,
    ), _CODE + "_SELECTION")
    require(type(selection["geolean_revision"]) is str
            and re.fullmatch(r"[0-9a-f]{40}", selection["geolean_revision"]), _CODE + "_SELECTION")
    selected_pins = {key: selection[key] for key in (
        "publication_sha256", "handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256",
        "proof_environment_sha256", "proof_report_sha256", *closure_fields,
    )}
    require(all(map(_digest, selected_pins.values())), _CODE + "_SELECTION")
    require(type(trust_raw) is bytes and 0 < len(trust_raw) <= LIMITS.bytes
            and raw_digest(trust_raw) == trust_sha256, _CODE + "_TRUST")
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
    require(trust.fresh(now, max_age), _CODE + "_TRUST")
    upstream = fields(selection["upstream"], UPSTREAM, _CODE + "_UPSTREAM")
    require(all(map(_digest, upstream.values())), _CODE + "_UPSTREAM")
    claims = selection["claims"]
    require(type(claims) is dict, _CODE + "_CLAIMS")
    claim_roles = ("conditional_report",) if claims.keys() == {"conditional_report"} else (
        "conditional_report", *ROLE_THEOREMS,
    )
    statements = claim_statement_pins(claims, claim_roles, prefix=_CODE)
    expanded = len(claim_roles) > 1
    require(not native or expanded, _CODE + "_CLAIMS")
    if expanded:
        require(claims["conditional_report"]["declaration"] == THEOREM and all(
            claims[role]["declaration"] == theorem for role, theorem in ROLE_THEOREMS.items()
        ), _CODE + "_CLAIMS")
    pins = [adopted_digest, *selected_pins.values(), *upstream.values(), *statements]
    blocked = trust.withdrawn | trust.advisories
    require({*pins, trust.identity(), trust_sha256}.isdisjoint(blocked), _CODE + "_RESTRICTED")
    prepared = publication.open_geolean_inputs(
        publication_path, publication_sha256=selected_pins["publication_sha256"], trust_raw=trust_raw,
        trust_sha256=trust_sha256, now=now, max_age=max_age, selected_replay=selected_replay,
    )
    manifest, candidate = prepared["manifest"], prepared["candidate"]
    require(len(set(pins)) == len(pins) and set(pins).isdisjoint(manifest["files"]), _CODE + "_ALIAS")
    occupied = {*pins, *manifest["files"], *candidate.values(), trust.identity(), manifest["trust_snapshot_sha256"]}
    read = original_reader(original, blocked, prefix=_CODE)
    selected_context = {
        **{key: selection[key] for key in (
            "publication_sha256", "geolean_revision", "proof_environment_sha256", "claims", "proof_report_sha256",
            *closure_fields,
        )},
        "upstream": upstream, "candidate": candidate, "original_roles": manifest["roles"],
        "observations": manifest["observations"], "expected_scientific_sha256": manifest["expected_scientific_sha256"],
    }
    code = _CODE + "_HANDOFF"
    handoff_pin = selected_pins["handoff_sha256"]
    handoff = fields(decode(read(handoff_pin, LIMITS.bytes), LIMITS), (
        "format", "task_id", "status", *selected_context, *PROOF_PINS,
        "replay_sha256", "origin_issuer", "review_issuer", "remaining_premises",
    ), code)
    require(handoff["format"] == (NATIVE_HANDOFF if native else HANDOFF) and handoff["task_id"] == TASK
            and handoff["status"] == "COMPLETED"
            and all(handoff[key] == value for key, value in selected_context.items()), code)
    premises = handoff["remaining_premises"]
    require(type(premises) is list and bool(premises) and all(type(row) is str and row.strip() for row in premises)
            and len(set(premises)) == len(premises), _CODE + "_PREMISES")
    binding = {**selected_context, **{key: handoff[key] for key in PROOF_PINS}}
    replay_pin = handoff["replay_sha256"]
    proof_pins = (replay_pin, *(binding[key] for key in PROOF_PINS))
    require(all(map(_digest, proof_pins)) and len(set(proof_pins)) == len(proof_pins)
            and occupied.isdisjoint(proof_pins), _CODE + "_ALIAS")
    occupied.update(proof_pins)
    require(occupied.isdisjoint(blocked), _CODE + "_RESTRICTED")
    origin, reviewer = handoff["origin_issuer"], handoff["review_issuer"]
    require(all(type(name) is str and name in trust.issuers for name in (origin, reviewer)), _CODE + "_ISSUER")
    require_independent_reviewer(trust.issuers, reviewer, origin)
    auth = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE)
    pub_pin, origin_pin = selection["publication_sha256"], selection["origin_attestation_sha256"]
    originated, origin_refs = authenticate(
        origin_pin, origin_statement(handoff_pin, pub_pin, replay_pin), signer=origin, purpose="origin", **auth,
    )
    reviewed, review_refs = authenticate(
        selection["review_attestation_sha256"], review_statement(handoff_pin, pub_pin, replay_pin, origin_pin),
        signer=reviewer, purpose="review", **auth,
    )
    code = _CODE + "_REPLAY"
    result = fields(decode(read(replay_pin, LIMITS.bytes), LIMITS), (
        "format", "status", *binding, "exit_code", "started_at", "finished_at", "named_axiom_audits",
    ), code)
    started, finished = result["started_at"], result["finished_at"]
    require(result["format"] == (NATIVE_REPLAY if native else REPLAY) and result["status"] == "COMPLETED"
            and type(result["exit_code"]) is int and result["exit_code"] == 0
            and all(result[key] == value for key, value in binding.items())
            and type(started) is type(finished) is int
            and manifest["evaluation_time"] <= started <= finished <= originated <= reviewed <= now, code)
    require(read(binding["fixture_sha256"], LIMITS.bytes) == canonical(fixture_statement(selected_context), LIMITS),
            _CODE + "_FIXTURE")
    command_keys = ("fixture_sha256", "proof_environment_sha256", "compiler_sha256", "proof_source_sha256",
                    "proof_object_sha256")
    command = fields(decode(read(binding["command_sha256"], LIMITS.bytes), LIMITS),
                     ("format", *command_keys, "argv"), _CODE + "_COMMAND")
    require(command["format"] == COMMAND and all(command[key] == binding[key] for key in command_keys)
            and type(command["argv"]) is list and 0 < len(command["argv"]) <= 256
            and all(type(arg) is str and 0 < len(arg) <= 4096 and arg.isprintable() for arg in command["argv"]),
            _CODE + "_COMMAND")
    audits = named_axiom_audits(binding["axiom_log_sha256"], result["named_axiom_audits"],
                              selection["claims"], read, prefix=_CODE)
    compiler, imports = proof_artifacts(binding, statements, read, reserved=occupied, blocked=blocked,
                                       imports_format=IMPORTS, prefix=_CODE)
    approved_imports = None
    if native:
        imports_pin = binding["import_inventory_sha256"]
        imports_document = decode(read(imports_pin, LIMITS.bytes), LIMITS)
        require(read(binding["objects_sha256"], LIMITS.bytes)
                == canonical(object_inventory(imports_document, imports_pin), LIMITS), _CODE + "_OBJECTS")
        approved_imports = imports_document["modules"]
    for task, pin in upstream.items():
        upstream_record = decode(read(pin, LIMITS.bytes), LIMITS)
        require(type(upstream_record) is dict and upstream_record.get("task", upstream_record.get("task_id")) == task,
                _CODE + "_UPSTREAM", task)
    proof_report = decode(read(selection["proof_report_sha256"], LIMITS.bytes), LIMITS)
    require(type(proof_report) is dict and bool(proof_report), _CODE + "_PROOF_REPORT")
    branches = None
    if expanded:
        code = _CODE + "_ROLE_STATEMENT"
        branches = fields(proof_report.get("branch_digests"), ROLE_THEOREMS, code)
        for role, branch in branches.items():
            require(_digest(branch) and read(claims[role]["statement_sha256"], LIMITS.bytes)
                    == canonical(role_statement(role, selected_context, branch), LIMITS), code, path=role)
    inputs = prepared["inputs"]
    scientific_budget = None if budget is None else _replay_budget(budget)
    comparison = evaluate_scientific_chain_source(
        inputs["source"], inputs["request"], attachments=prepared["attachments"],
        geolean_report=proof_report, budget=scientific_budget,
    )
    if budget is not None:
        budget.steps = scientific_budget.steps
    scientific = comparison["outcome"]
    if scientific is None:
        diagnostic = comparison["diagnostic"]
        raise VerificationError(diagnostic["code"], diagnostic["message"], diagnostic["path"])
    stable = {key: value for key, value in scientific.items() if key != "resource_use"}
    scientific_pin = raw_digest(canonical(stable, DISCOVERY_LIMITS))
    expected = selected_context["expected_scientific_sha256"]
    require(expected is None or expected == scientific_pin, _CODE + "_SCIENTIFIC_RESULT")
    require({scientific_pin, *_premise_digests(scientific, proof_report)}.isdisjoint(blocked), _CODE + "_RESTRICTED")
    if native:
        _require_measured_native(decode(inputs["request"], DISCOVERY_LIMITS), proof_report,
                                 manifest["observations"], expected)
    intake = {
        "format": RESULT, "status": "AUTHENTICATED_EXTERNAL_GEOLEAN_HANDOFF", "task_id": TASK, "consumer_task": INTAKE,
        **binding, "handoff_sha256": handoff_pin, "replay_sha256": replay_pin, "trust_snapshot_sha256": trust.identity(),
        "scientific_sha256": scientific_pin, "conditional_report_matches_installed_composition": True,
        "compiler_version": compiler, "import_count": imports, "started_at": started, "finished_at": finished,
        "named_axiom_audits": audits, "remaining_premises": premises,
        "origin": {"issuer": origin, "issued_at": originated, **origin_refs},
        "review": {"issuer": reviewer, "issued_at": reviewed, **review_refs},
        "local_kernel_replay_established": False, "empirical_validation_established": False,
        "training_credit_authorized": False,
    }
    if local_verifier is not None:
        from .scientific_chain_local_replay import ScientificChainGeoLeanInstallation

        require(type(local_verifier) is ScientificChainGeoLeanInstallation, _CODE + "_LOCAL_VERIFIER")
        if scientific_budget is not None:
            scientific_budget.tick()
            budget.steps = scientific_budget.steps
            # The host composition cap applies to the scientific calculation.
            # The native checker shares the caller's overall verification budget.
            remaining = budget.remaining_seconds()
            if remaining is not None:
                require(remaining >= 2, "TIME_LIMIT")
                local_verifier = replace(local_verifier, seconds=min(local_verifier.seconds, int(remaining)))
        local_context = intake if approved_imports is None else {**intake, "approved_imports": approved_imports}
        local = local_verifier.replay(prepared, local_context, proof_report, blocked=blocked)
        intake.update(local_kernel_replay_established=True, local_conditional_replay=local)
        if branches is not None:
            intake["original_branch_proofs"] = _role_coverage(local, audits, claims, branches)
    return intake, stable, prepared


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("selection", "publication", "formal-store", "trust"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("selection-sha256", "trust-sha256"):
        parser.add_argument("--" + name, required=True)
    for name in ("packet", "replay-selection"):
        parser.add_argument("--" + name, type=Path)
        parser.add_argument("--" + name + "-sha256")
    parser.add_argument("--max-age", required=True, type=int)
    for name in ("local-geolean", "local-geolean-bundle", "local-proof-store"):
        parser.add_argument("--" + name, type=Path)
    for name in ("local-geolean-sha256", "local-checker-sha256", "local-registry-sha256"):
        parser.add_argument("--" + name)
    parser.add_argument("--local-replay-seconds", type=int, default=240)
    args = parser.parse_args(argv)
    selection = (args.local_geolean, args.local_geolean_sha256, args.local_checker_sha256, args.local_registry_sha256,
                 args.local_geolean_bundle, args.local_proof_store)
    local_verifier = None
    if any(value is not None for value in selection):
        if any(value is None for value in selection):
            parser.error("The local replay requires the approved executable, checker, registry, bundle and proof store")
        from .scientific_chain_local_replay import ScientificChainGeoLeanInstallation

        local_verifier = ScientificChainGeoLeanInstallation(*selection, seconds=args.local_replay_seconds)
    installed = (args.packet, args.packet_sha256, args.replay_selection, args.replay_selection_sha256)
    compose_affine = any(value is not None for value in installed)
    if compose_affine and (any(value is None for value in installed) or local_verifier is None):
        parser.error("The installed affine replay requires a pinned packet, replay selection and local GeoLean verifier")
    try:
        reader = HostOriginals(args.selection.parent, diagnostic_prefix=_CODE)
        selection = reader.read({"path": args.selection.name, "sha256": args.selection_sha256}, limit=LIMITS.bytes)
        trust_reader = HostOriginals(args.trust.parent, diagnostic_prefix=_CODE)
        trust_raw = trust_reader.read({"path": args.trust.name, "sha256": args.trust_sha256}, limit=LIMITS.bytes)
        store = ContentStore(args.formal_store)
        context = dict(
            adopted_digest=args.selection_sha256, publication_path=args.publication,
            trust_raw=trust_raw, trust_sha256=args.trust_sha256,
            original=lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
            now=int(time()), max_age=args.max_age, local_verifier=local_verifier,
        )
        if compose_affine:
            packet, replay_selection = (
                HostOriginals(path.parent, diagnostic_prefix=_CODE).read(
                    {"path": path.name, "sha256": pin}, limit=DISCOVERY_LIMITS.bytes,
                ) for path, pin in ((args.packet, args.packet_sha256),
                                    (args.replay_selection, args.replay_selection_sha256))
            )
            result = replay_published_affine(packet, replay_selection, selection, **context)
        else:
            result = review_handoff(selection, **context)
        encoded = canonical(result, _INSTALLED_LIMITS if compose_affine else LIMITS)
    except (OSError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(encoded.decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
