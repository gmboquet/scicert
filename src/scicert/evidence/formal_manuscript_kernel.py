"""Prepare the exact source and named kernel checks for an adopted bounded manuscript."""

import re

from ..core import proof_environment
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .formal_manuscript_adoption import RESULT as PREPARATION, prepare_manuscript_target
from .formal_target_preparation import _definition_order, _name
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, authenticate, fields
from .statistical_decision_review import _host_context, _reserve, _signers
from .workload_measurement import _digest


SELECTION = "scicert-formal-manuscript-kernel-selection/1"
APPROVAL = "scicert-formal-manuscript-kernel-approval/1"
STATEMENT = "scicert-formal-manuscript-kernel-approval-statement/1"
PLAN = "scicert-formal-manuscript-kernel-plan/1"
RESULT = "scicert-formal-manuscript-kernel-preparation/1"
_CODE = "FORMAL_MANUSCRIPT_KERNEL"
_INPUTS = ("manuscript_selection_sha256", "preparation_sha256", "kernel_approval_sha256", "kernel_attestation_sha256")
_ENVIRONMENT = ("proof_environment_sha256", "compiler_sha256", "toolchain_selection_sha256")
_TOOLCHAIN = re.compile(rb"leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.-]+)?)\n?")


def approval_statement(approval_sha256):
    return {"format": STATEMENT, "approval_sha256": approval_sha256}


def _exact_type(target):
    function = f"_root_.{target['function']}"
    if target["shape"] == "boolean-evaluation":
        flag = "true" if target["input"] else "false"
        return f"_root_.Eq ({function} _root_.Bool.{flag}) ({target['value']} : _root_.Nat)"
    return f"forall flag : _root_.Bool, _root_.Nat.le ({function} flag) ({target['bound']} : _root_.Nat)"


def _source_index(pin, read):
    return {"sha256": pin, "bytes": len(read(pin, LIMITS.bytes))}


def _plan(prepared, pins, approval, read, blocked):
    control = prepared["challenge"]
    claims = prepared["claims"]
    challenge = {"candidate_declaration": control["declaration"],
                 "comparison_declaration": prepared["independent_challenge_comparison"],
                 "target": control["target"]}
    mappings = {
        name: {"candidate_declaration": claim["declaration"],
               "comparison_declaration": claim["independent_comparison_declaration"],
               "target": claim["target"], "line_sha256": claim["line_sha256"]}
        for name, claim in claims.items() if claim["kind"] == "formal"
    }
    comparisons = (challenge, *mappings.values())
    for row in comparisons:
        row["expected_type"] = _exact_type(row["target"])

    definitions = prepared["dependency_sources"]
    ordered = _definition_order(
        {name: {key: entry[key] for key in ("source", "requires")} for name, entry in definitions.items()},
        {row["target"]["function"] for row in comparisons},
    )
    declarations = [*ordered, *(row[key] for row in comparisons
                                for key in ("candidate_declaration", "comparison_declaration"))]
    require(all(map(_name, declarations)) and len(declarations) == len(set(declarations))
            and approval["named_axiom_audits"] == sorted(declarations), _CODE + "_AUDIT_ROSTER")
    original_sources = [
        {"declaration": name, "requires": definitions[name]["requires"],
         "source": _source_index(definitions[name]["source_sha256"], read)}
        for name in ordered
    ]
    require(all(row["source"] == definitions[row["declaration"]]["source"] for row in original_sources),
            _CODE + "_SOURCE")

    env_pin, compiler_pin, toolchain_pin = (approval[key] for key in _ENVIRONMENT)
    env_raw = read(env_pin, proof_environment.MAX_MANIFEST)
    environment = decode(env_raw)
    proof_environment._metadata(environment)
    require(env_raw == proof_environment.canonical(environment), _CODE + "_ENVIRONMENT")
    compiler = environment["compiler"]
    entry = environment["inventory"][compiler["relative_path"]]
    require(entry["sha256"] == compiler_pin and not ({env_pin, compiler_pin, toolchain_pin} & blocked),
            _CODE + "_ENVIRONMENT")
    require(0 < entry["bytes"] <= MAX_ORIGINAL_BYTES and len(read(compiler_pin, entry["bytes"])) == entry["bytes"],
            _CODE + "_COMPILER_ORIGINAL")
    toolchain = _TOOLCHAIN.fullmatch(read(toolchain_pin, 256))
    require(toolchain is not None
            and compiler["version"].startswith(f"Lean (version {toolchain.group(1).decode('ascii')},"),
            _CODE + "_TOOLCHAIN")
    return {
        "format": PLAN, "preparation_sha256": pins["preparation_sha256"],
        "manuscript_selection_sha256": pins["manuscript_selection_sha256"],
        **{key: approval[key] for key in _ENVIRONMENT},
        "compiler_version": compiler["version"], "compiler_bytes": entry["bytes"],
        "foundation_sha256": prepared["foundation_sha256"],
        "definition_sources": original_sources,
        "candidate_source": _source_index(prepared["proof_source_sha256"], read),
        "independent_comparison_source": _source_index(prepared["independent_comparison_source_sha256"], read),
        "challenge": challenge, "claims": mappings,
        "unresolved_claims": sorted(set(claims) - mappings.keys()),
        "named_axiom_audits": approval["named_axiom_audits"], "allowed_axioms": prepared["allowed_axioms"],
    }


def prepare_manuscript_kernel(selection, *, adopted_digest, trust_raw, trust_sha256, original, now, max_age):
    """Select exact inputs for later fresh verification while preserving the pending verdict."""
    chosen, trust, read, occupied = _host_context(
        selection, SELECTION, (*_INPUTS, "kernel_reviewer"), adopted_digest=adopted_digest,
        trust_raw=trust_raw, trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_CODE,
    )
    _reserve([chosen[key] for key in _INPUTS], occupied, _CODE)
    manuscript, preparation, approval_pin, signature = (chosen[key] for key in _INPUTS)
    approval = fields(decode(read(approval_pin, LIMITS.bytes), LIMITS), (
        "format", "candidate", "manuscript_selection_sha256", "preparation_sha256", *_ENVIRONMENT,
        "named_axiom_audits",
    ), _CODE + "_APPROVAL")
    require(approval["format"] == APPROVAL and all(approval[key] == chosen[key] for key in (
        "candidate", "manuscript_selection_sha256", "preparation_sha256",
    )), _CODE + "_APPROVAL")
    _reserve([approval[key] for key in _ENVIRONMENT], occupied, _CODE)
    blocked = trust.withdrawn | trust.advisories
    require(occupied.isdisjoint(blocked), _CODE + "_RESTRICTED")

    manuscript_raw = read(manuscript, LIMITS.bytes)
    manuscript_selection = decode(manuscript_raw, LIMITS)
    require(type(manuscript_selection) is dict and "submitter" in manuscript_selection, _CODE + "_MANUSCRIPT")
    reviewer = chosen["kernel_reviewer"]
    _signers(trust, [manuscript_selection["submitter"]], [reviewer], _CODE)
    authority = trust.issuers[reviewer]
    require(authority["valid_from"] <= now <= authority["valid_until"], _CODE + "_ISSUER")
    approved_at, signed = authenticate(
        signature, approval_statement(approval_pin), signer=reviewer, purpose="review", subject=approval_pin,
        trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE,
    )
    checked = prepare_manuscript_target(
        manuscript_raw, adopted_digest=manuscript, trust_raw=trust_raw, trust_sha256=trust_sha256,
        original=read, now=now, max_age=max_age,
    )
    require(checked["submission"]["issued_at"] <= approved_at, _CODE + "_CHRONOLOGY")
    archived_raw = read(preparation, LIMITS.bytes)
    archived = fields(decode(archived_raw, LIMITS), checked, _CODE + "_PREPARATION")
    require(archived["format"] == PREPARATION and archived_raw == canonical(archived, LIMITS)
            and _digest(archived["trust_sha256"]) and archived["trust_sha256"] not in blocked
            and canonical({**archived, "trust_sha256": trust_sha256}, LIMITS) == canonical(checked, LIMITS),
            _CODE + "_PREPARATION")
    require(approval["toolchain_selection_sha256"] == checked["toolchain_selection_sha256"], _CODE + "_TOOLCHAIN")
    plan = _plan(checked, chosen, approval, read, blocked)
    return {
        "format": RESULT, "status": "ORIGINAL_KERNEL_COMPARISON_PREPARED", "selection_sha256": adopted_digest,
        "candidate": chosen["candidate"], "trust_sha256": trust_sha256, "approval_sha256": approval_pin,
        "approval": {"issuer": reviewer, "issued_at": approved_at, **signed},
        "plan": plan, "plan_sha256": raw_digest(canonical(plan, LIMITS)),
        "kernel_checked": False, "independent_native_comparison_established": False,
        "empirical_validation_established": False, "scientific_use_authorized": False,
    }
