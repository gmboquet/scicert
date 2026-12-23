"""Inspect an independently selected method proposal without admitting its claims."""

from collections.abc import Mapping
from graphlib import CycleError, TopologicalSorter
from pathlib import PurePosixPath
import re

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.method_governance import method_charter_identity
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

PLAN = "scicert-extension-preparation-plan/1"
PROPOSAL = "scicert-extension-proposal/1"
REPORT = "scicert-extension-preparation-report/1"
_PREFIX = "EXTENSION_PREPARATION"
_NAME = re.compile(r"[a-z][a-z0-9_.-]{0,63}")
_PATH_PART = re.compile(r"[A-Za-z][A-Za-z0-9_.-]{0,63}")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_ROLES = ("use", "domain", "premise")
_INPUTS = ("charter", "source", "interface", "semantics", *_ROLES)
_KINDS = {
    "route": ("existing-software-route/v1", "scicert-public-admission/v1"),
    "mechanism": ("discrete-network-mechanism/v1", "scicert-public-admission/v1"),
}


def _name(value):
    return type(value) is str and _NAME.fullmatch(value) is not None


def _digest(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _path(value, code):
    require(type(value) is str and 0 < len(value) <= 320, code)
    parts = value.split("/")
    require(all(_PATH_PART.fullmatch(part) and not part.endswith(".") for part in parts), code)
    return PurePosixPath(*parts)


def _reservation_rows(plan, budget):
    code = _PREFIX + "_RESERVATION"
    reservations = plan["reservations"]
    require(type(reservations) is dict and 0 < len(reservations) <= 64, code)
    root = _path(plan["output_root"], code)
    outputs, dependencies = {}, {}
    for name, row in reservations.items():
        budget.tick()
        require(_name(name), code)
        fields(row, ("kind", "owner", "output", "proposal_sha256", "acceptance_requires"), code)
        require(type(row["kind"]) is str and row["kind"] in _KINDS and _name(row["owner"])
                and _digest(row["proposal_sha256"]), code, name)
        output = _path(row["output"], code)
        require(root / row["owner"] in output.parents, code, name)
        portable = PurePosixPath(str(output).lower())
        require(all(path != portable and path not in portable.parents and portable not in path.parents
                    for path in outputs.values()), _PREFIX + "_PATH_OVERLAP", name)
        outputs[name] = portable
        parents = row["acceptance_requires"]
        require(type(parents) is list and all(_name(parent) and parent in reservations for parent in parents)
                and len(set(parents)) == len(parents), _PREFIX + "_DEPENDENCY", name)
        dependencies[name] = parents
    try:
        tuple(TopologicalSorter(dependencies).static_order())
    except CycleError as error:
        raise VerificationError(_PREFIX + "_DEPENDENCY_CYCLE") from error
    return reservations


def _resources(value, ceiling, code):
    fields(value, ceiling, code)
    require(all(type(value[key]) is int and 0 < value[key] <= upper for key, upper in ceiling.items()), code)
    return value


def prepare_extension_shard(plan_raw, proposal_raw, originals, *, adopted_plan_sha256, budget=None):
    """Prepare one owned lane from its source originals; leave every admission decision open."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_SELECTION"
    require(type(plan_raw) is bytes and type(proposal_raw) is bytes and isinstance(originals, Mapping), code)
    require(len(plan_raw) + len(proposal_raw) <= limits.bytes, "BYTE_LIMIT")
    plan_sha, proposal_sha = raw_digest(plan_raw), raw_digest(proposal_raw)
    require(plan_sha == adopted_plan_sha256, code)
    plan = fields(decode(plan_raw, limits),
                  ("format", "method", "output_root", "reservations", "authorities", "resources"), code)
    require(plan["format"] == PLAN and _digest(plan["method"]), code)
    reservations = _reservation_rows(plan, budget)
    selected_resources = _resources(
        plan["resources"], {"bytes": limits.bytes, "steps": limits.steps, "seconds": limits.seconds},
        _PREFIX + "_RESOURCE",
    )
    code = _PREFIX + "_PROPOSAL"
    proposal = fields(decode(proposal_raw, limits), (
        "format", "id", "interface_kind", "effect", "evidence_consumer", "authority",
        "prepare_requires", "acceptance_requires", "resources", "originals",
    ), code)
    name = proposal["id"]
    require(proposal["format"] == PROPOSAL and _name(name) and name in reservations, code)
    row = reservations[name]
    require(row["proposal_sha256"] == proposal_sha, _PREFIX + "_PROPOSAL_SELECTION", name)
    require((proposal["interface_kind"], proposal["evidence_consumer"]) == _KINDS[row["kind"]]
            and proposal["effect"] == "data-only", _PREFIX + "_INTERFACE", name)
    require(proposal["authority"] == "inspect-only", _PREFIX + "_AUTHORITY", name)
    require(proposal["prepare_requires"] == [], _PREFIX + "_START_BARRIER", name)
    require(proposal["acceptance_requires"] == row["acceptance_requires"], _PREFIX + "_DEPENDENCY", name)
    requested = _resources(proposal["resources"], selected_resources, _PREFIX + "_RESOURCE")
    refs = fields(proposal["originals"], _INPUTS, _PREFIX + "_ORIGINALS")
    authority_sets = fields(plan["authorities"], reservations, _PREFIX + "_AUTHORITY_ORIGINALS")
    selected_authorities = fields(authority_sets[name], _ROLES, _PREFIX + "_AUTHORITY_ORIGINALS")
    for role in _INPUTS:
        fields(refs[role], ("sha256", "bytes"), _PREFIX + "_SOURCE_INDEX")
        require(type(refs[role]["bytes"]) is int and refs[role]["bytes"] > 0, _PREFIX + "_SOURCE_INDEX")
    require(len(plan_raw) + len(proposal_raw) + sum(ref["bytes"] for ref in refs.values()) <= requested["bytes"],
            _PREFIX + "_RESOURCE")

    read = original_reader(originals.__getitem__, {plan_sha, proposal_sha}, prefix=_PREFIX)
    roots = {role: verify_source_index(refs[role], read, budget, prefix=_PREFIX) for role in _INPUTS}
    require(len(set(roots.values())) == len(roots), _PREFIX + "_ORIGINAL_ALIAS")
    require(all(roots[role] == selected_authorities[role] for role in _ROLES),
            _PREFIX + "_AUTHORITY_SELECTION")
    charter = decode(read(roots["charter"]), limits)
    require(method_charter_identity(charter) == plan["method"], _PREFIX + "_METHOD")
    interface = fields(decode(read(roots["interface"]), limits),
                       ("kind", "representation", "applicable_aspects", "effect"), _PREFIX + "_INTERFACE")
    aspects = interface["applicable_aspects"]
    require(interface["kind"] == proposal["interface_kind"] and interface["effect"] == proposal["effect"]
            and _name(interface["representation"]) and type(aspects) is list and bool(aspects)
            and all(_name(aspect) for aspect in aspects) and len(set(aspects)) == len(aspects),
            _PREFIX + "_INTERFACE")
    code = _PREFIX + "_SEMANTICS"
    semantics = fields(decode(read(roots["semantics"]), limits), ("format", "shard", "method", "rule", "scope"), code)
    require((semantics["format"], semantics["shard"], semantics["method"])
            == ("scicert-extension-semantics-witness-request/1", name, plan["method"])
            and all(type(semantics[key]) is str and semantics[key].strip() for key in ("rule", "scope")), code)
    issuers = {charter["producer"]}
    authority_scope = {}
    for role in _ROLES:
        code = _PREFIX + "_AUTHORITY_SCOPE"
        authority = fields(decode(read(roots[role]), limits), ("role", "shard", "method", "issuer", "statement"), code)
        require((authority["role"], authority["shard"], authority["method"]) == (role, name, plan["method"])
                and _name(authority["issuer"]) and authority["issuer"] not in issuers
                and type(authority["statement"]) is str and authority["statement"].strip(), code, role)
        issuers.add(authority["issuer"])
        authority_scope[role] = {"issuer": authority["issuer"], "statement": authority["statement"]}
    return {
        "format": REPORT, "status": "INSPECTABLE_PENDING_ADMISSION", "shard": name,
        "method": plan["method"], "plan_sha256": plan_sha, "proposal_sha256": proposal_sha,
        "owner": row["owner"], "output": row["output"], "resources": requested,
        "interface": interface, "evidence_consumer": proposal["evidence_consumer"], "originals": roots,
        "prepare_requires": [], "acceptance_requires": row["acceptance_requires"],
        "authority": proposal["authority"], "declared_authority_scope": authority_scope,
        "declared_semantics": {"rule": semantics["rule"], "scope": semantics["scope"]},
        "proof_authority": False, "scientific_use_authorized": False,
    }
