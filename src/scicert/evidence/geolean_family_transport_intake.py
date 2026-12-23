"""Authenticate the selected GeoLean return for an original competing-history family."""

import re
from pathlib import Path

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from ..policy.trust_snapshot import TrustSnapshot
from . import geolean_family_transport as family
from .attestations import require_independent_reviewer
from .geolean_handoff_common import (
    LIMITS, MAX_ORIGINAL_BYTES, MAX_TOTAL_BYTES, authenticate, claim_statement_pins, fields, named_axiom_audits,
    original_reader, proof_artifacts,
)
from .published_originals import validate_file_inventory, write_publication
from .workload_measurement import _digest


_PREFIX = "HISTORY_TRANSPORT_INTAKE"
_WIRE = "scicert-geolean-history-transport"
SELECTION = f"{_WIRE}-selection/1"
HANDOFF = f"{_WIRE}-handoff/1"
RECEIPT = f"{_WIRE}-handoff-receipt/1"
MANIFEST = "history-transport-proof-inputs.json"
METHOD = "GeoLean.UQ.FamilyHistoryEvidence.Certificate.requested_upper"
_PREMISES = (
    "Every selected physical execution realizes its registered path on the corresponding moment law.",
    "The original increments satisfy the independently warranted radii on that same law.",
    "Adopted weights over the selected members are nonnegative and sum to one.",
)
_ROOTS = ("handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256", "proof_environment_sha256")
_PROOF_ROOTS = ("proof_source_sha256", "proof_object_sha256", "compiler_sha256", "import_inventory_sha256",
                "axiom_log_sha256", "command_sha256", "replay_sha256")
_METHOD_MODULES = {"GeoLean.UQ.FamilyHistoryEvidence", "GeoLean.UQ.FamilyHistorySource"}


def _kind(role):
    return f"{_WIRE}-{role}/1"


def _upstream(value):
    code = _PREFIX + "_UPSTREAM"
    fields(value, family.UPSTREAM, code)
    roots = []
    for task in family.UPSTREAM:
        ref = fields(value[task], ("handoff_sha256", "proof_root_sha256"), code)
        roots.extend(ref.values())
    require(all(map(_digest, roots)) and len(set(roots)) == len(roots), code)
    return set(roots)


def _selection(raw, pin):
    code = _PREFIX + "_SELECTION"
    require(type(raw) is bytes and raw_digest(raw) == pin, code)
    value = fields(decode(raw, LIMITS), (
        "format", "adoption_sha256", "registered_at", "geolean_revision", "claim_declaration",
        "origin_issuer", "review_issuer", "upstream", *_ROOTS,
    ), code)
    require(value["format"] == SELECTION and all(_digest(value[name]) for name in ("adoption_sha256", *_ROOTS))
            and type(value["geolean_revision"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["geolean_revision"])
            and type(value["registered_at"]) is int and value["registered_at"] >= 0, code)
    require(type(value["claim_declaration"]) is str and value["claim_declaration"] != METHOD, code)
    return value


def return_material(adoption_raw, adopted_digest, original, *, declaration, unavailable=()):
    """Return deterministic proof input, statement and scoped result byte contracts."""
    require(type(declaration) is str and declaration != METHOD, _PREFIX + "_CLAIMS")
    prepared = family.prepare(adoption_raw, adopted_digest, original, unavailable=unavailable)
    proof_inputs = canonical(prepared, LIMITS)
    read = original_reader(original, frozenset(unavailable), prefix=_PREFIX)
    request = prepared["original_request"]
    maximum = format_q(rational(decode(read(request["sha256"], request["bytes"]), LIMITS)["maximum_upper"], 256))
    scope = {
        "task_id": family.TASK,
        "proof_input_sha256": raw_digest(proof_inputs),
        "adoption_sha256": adopted_digest,
        "original_target": prepared["original_target"],
        "original_request": request,
        "original_report": prepared["original_report"],
        "member_executions": prepared["member_executions"],
        "reported_family_upper": prepared["reported_family_upper"],
        "approved_expectation_ceiling": maximum,
    }
    statement = canonical({
        "format": _kind("claim-statement"), **scope, "declaration": declaration,
        "method": METHOD, "claim": "weighted-family-expectation-at-most-approved-ceiling",
        "premises": list(_PREMISES),
    }, LIMITS)
    claims = {"requested_upper": {"declaration": declaration, "statement_sha256": raw_digest(statement)}}
    claim_statement_pins(claims, ("requested_upper",), prefix=_PREFIX)
    result = canonical({
        "format": _kind("checked-result"), **scope, "claims": claims,
        "status": "CONDITIONAL_EXPECTATION_BOUND", "remaining_premises": list(_PREMISES),
    }, LIMITS)
    return {
        "scope": scope, "claims": claims, "result_sha256": raw_digest(result),
        "original_science_pins": set(prepared["originals"]),
        "required_originals": {raw_digest(raw): raw for raw in (proof_inputs, statement, result)},
    }


def publish_return_material(adoption_raw, adopted_digest, original, *, declaration, output):
    """Retain the admitted input bytes and exact contracts for the formal producer."""
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _PREFIX + "_OUTPUT_EXISTS")
    read = original_reader(original, (), prefix=_PREFIX)
    material = return_material(adoption_raw, adopted_digest, read, declaration=declaration)
    science = material["original_science_pins"]
    expected = material["required_originals"]
    require(adopted_digest not in science and (science | {adopted_digest}).isdisjoint(expected),
            _PREFIX + "_ALIAS")
    originals = {**{pin: read(pin) for pin in sorted(science)}, adopted_digest: adoption_raw, **expected}
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)}
             for pin, raw in sorted(originals.items())}
    validate_file_inventory(files, max_files=LIMITS.nodes, max_file_bytes=MAX_ORIGINAL_BYTES,
                            total_limit=MAX_TOTAL_BYTES, diagnostic_prefix=_PREFIX)
    manifest = {
        "format": _kind("proof-input-publication"), **material["scope"], "claims": material["claims"],
        "expected_result_sha256": material["result_sha256"], "files": files,
        "formal_handoff_authenticated": False,
    }
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), originals, files)
    return manifest


def origin_statement(handoff_pin, proof_input_pin, replay_pin):
    return {"format": _kind("handoff-origin"), "handoff_sha256": handoff_pin,
            "proof_input_sha256": proof_input_pin, "replay_sha256": replay_pin}


def review_statement(handoff_pin, proof_input_pin, replay_pin, origin_pin):
    return {**origin_statement(handoff_pin, proof_input_pin, replay_pin), "format": _kind("handoff-review"),
            "origin_attestation_sha256": origin_pin}


def _command(read, binding):
    pins = ("proof_input_sha256", "proof_environment_sha256", "compiler_sha256",
            "proof_source_sha256", "proof_object_sha256", "result_sha256")
    code = _PREFIX + "_COMMAND"
    command = fields(decode(read(binding["command_sha256"], LIMITS.bytes), LIMITS), ("format", "argv", *pins), code)
    argv = command["argv"]
    require(command["format"] == _kind("command") and all(command[key] == binding[key] for key in pins)
            and type(argv) is list and 0 < len(argv) <= 256 and type(argv[0]) is str and bool(argv[0].strip())
            and all(type(arg) is str and len(arg) <= 4096 and (not arg or arg.isprintable()) for arg in argv), code)


def _matches(document, binding):
    return canonical({key: document[key] for key in binding}, LIMITS) == canonical(binding, LIMITS)


def review(adoption_raw, selection_raw, selection_digest, original, *, trust, now, max_age):
    """Accept an independently selected, externally replayed conditional bound for intake."""
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age) and callable(original), _PREFIX + "_TRUST")
    selection = _selection(selection_raw, selection_digest)
    upstream = _upstream(selection["upstream"])
    issuers = trust.issuers
    origin, reviewer = selection["origin_issuer"], selection["review_issuer"]
    require(all(type(actor) is str and actor in issuers and purpose in issuers[actor]["purposes"]
                for actor, purpose in ((origin, "origin"), (reviewer, "review"))), _PREFIX + "_ISSUER")
    require_independent_reviewer(issuers, reviewer, origin)
    blocked = trust.withdrawn | trust.advisories
    read = original_reader(original, blocked, prefix=_PREFIX)
    material = return_material(
        adoption_raw, selection["adoption_sha256"], read,
        declaration=selection["claim_declaration"], unavailable=blocked,
    )
    roots = material["required_originals"]
    science = {selection_digest, selection["adoption_sha256"], trust.identity(), *material["original_science_pins"]}
    selected = {selection[field] for field in _ROOTS}
    require(len(selected) == len(_ROOTS) and len(roots) == 3 and
            science.isdisjoint(roots.keys() | upstream | selected) and
            roots.keys().isdisjoint(upstream | selected) and upstream.isdisjoint(selected),
            _PREFIX + "_ALIAS")
    occupied = science | roots.keys() | upstream | selected
    require(occupied.isdisjoint(blocked), _PREFIX + "_RESTRICTED")
    for pin, expected in roots.items():
        require(read(pin, LIMITS.bytes) == expected, _PREFIX + "_ORIGINAL_BINDING", path=pin)
    for pin in sorted(upstream):
        read(pin)
    context = {
        **material["scope"], "claims": material["claims"], "result_sha256": material["result_sha256"],
        **{field: selection[field] for field in ("registered_at", "geolean_revision", "proof_environment_sha256", "upstream")},
    }
    handoff_pin = selection["handoff_sha256"]
    code = _PREFIX + "_HANDOFF"
    handoff = fields(decode(read(handoff_pin, LIMITS.bytes), LIMITS), (
        "format", "status", *context, *_PROOF_ROOTS, "remaining_premises", "origin_issuer", "review_issuer",
    ), code)
    require((handoff["format"], handoff["status"], handoff["origin_issuer"], handoff["review_issuer"])
            == (HANDOFF, "COMPLETED", origin, reviewer)
            and _matches(handoff, context)
            and handoff["remaining_premises"] == list(_PREMISES), code)
    pins = {field: handoff[field] for field in _PROOF_ROOTS}
    artifact_roots = tuple(pins.values())
    require(all(map(_digest, artifact_roots)) and len(set(artifact_roots)) == len(artifact_roots)
            and occupied.isdisjoint(artifact_roots), _PREFIX + "_ALIAS")
    require(blocked.isdisjoint(artifact_roots), _PREFIX + "_RESTRICTED")
    occupied.update(artifact_roots)

    replay_pin = pins["replay_sha256"]
    proof_input = context["proof_input_sha256"]
    origin_pin, review_pin = (selection[name] for name in _ROOTS[1:3])
    options = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_PREFIX)
    originated, origin_refs = authenticate(
        origin_pin, origin_statement(handoff_pin, proof_input, replay_pin), signer=origin, purpose="origin", **options,
    )
    reviewed, review_refs = authenticate(
        review_pin, review_statement(handoff_pin, proof_input, replay_pin, origin_pin),
        signer=reviewer, purpose="review", **options,
    )
    binding = {**context, **{field: pin for field, pin in pins.items() if field != "replay_sha256"}}
    code = _PREFIX + "_REPLAY"
    replay = fields(decode(read(replay_pin, LIMITS.bytes), LIMITS), (
        "format", "status", *binding, "exit_code", "started_at", "finished_at", "named_axiom_audits",
    ), code)
    require((replay["format"], replay["status"]) == (_kind("checked-replay"), "COMPLETED")
            and type(replay["exit_code"]) is int and replay["exit_code"] == 0
            and _matches(replay, binding), code)
    start, finish = replay["started_at"], replay["finished_at"]
    require(type(start) is int and type(finish) is int
            and selection["registered_at"] <= start <= finish <= originated <= reviewed <= now, _PREFIX + "_TIME")
    _command(read, binding)
    claims = context["claims"]
    audits = named_axiom_audits(pins["axiom_log_sha256"], replay["named_axiom_audits"], claims, read, prefix=_PREFIX)
    imports = decode(read(pins["import_inventory_sha256"], LIMITS.bytes), LIMITS)
    require(type(imports) is dict and type(imports.get("modules")) is dict
            and _METHOD_MODULES <= imports["modules"].keys(), _PREFIX + "_IMPORTS")
    version, import_count = proof_artifacts(
        binding, {claim["statement_sha256"] for claim in claims.values()}, read,
        reserved=occupied, blocked=blocked, imports_format=_kind("imports"), prefix=_PREFIX,
        upstream_objects={row["proof_root_sha256"] for row in selection["upstream"].values()},
    )
    return {
        "format": RECEIPT, "status": "AUTHENTICATED_EXTERNAL_GEOLEAN_HANDOFF", **binding,
        "selection_sha256": selection_digest, "handoff_sha256": handoff_pin, "replay_sha256": replay_pin,
        "compiler_version": version, "import_count": import_count, "named_axiom_audits": audits,
        "reviewed_at": reviewed, "trust_snapshot_sha256": trust.identity(), "remaining_premises": list(_PREMISES),
        "origin": {"issuer": origin, "issued_at": originated, **origin_refs},
        "review": {"issuer": reviewer, "issued_at": reviewed, **review_refs},
        "formal_handoff_authenticated": True, "external_geolean_replay_authenticated": True,
        "local_kernel_replay_established": False, "upstream_proof_replay_established": False,
        "scientific_acceptance_established": False, "independent_physical_warrants_established": False,
    }
