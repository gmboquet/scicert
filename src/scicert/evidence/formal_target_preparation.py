"""Prepare original-backed proof review for bounded Boolean-to-natural targets."""

from collections.abc import Mapping
from graphlib import CycleError, TopologicalSorter
import re

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import ALLOWED
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

REQUEST = "scicert-bounded-formal-target-request/1"
CANDIDATE = "scicert-bounded-formal-target-candidate/1"
REPORT = "scicert-bounded-formal-target-preparation/1"
FOUNDATION = "scicert-bounded-formal-target-foundation/1"
CONSUMER = "scicert-language-proof-consumer-request/1"
_PREFIX = "FORMAL_TARGET"
_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")


def _name(value):
    return type(value) is str and 0 < len(value) <= 128 and _NAME.fullmatch(value)


def _natural(value):
    return type(value) is int and 0 <= value <= 1_000_000


def _target(target, definitions):
    code = _PREFIX + "_TARGET"
    require(type(target) is dict, code)
    if target.get("shape") == "boolean-evaluation":
        fields(target, ("shape", "function", "input", "value"), code)
        require(type(target["input"]) is bool and _natural(target["value"]), code)
    else:
        fields(target, ("shape", "function", "bound"), code)
        require(target["shape"] == "forall-boolean-upper" and _natural(target["bound"]), code)
    require(_name(target["function"]) and target["function"] in definitions, code)
    return target


def _definition_order(definitions, roots):
    code = _PREFIX + "_DEFINITIONS"
    require(type(definitions) is dict and 0 < len(definitions) <= 64, code)
    parents = {}
    for name, row in definitions.items():
        require(_name(name), code)
        fields(row, ("source", "requires"), code)
        deps = row["requires"]
        require(type(deps) is list and all(_name(dep) and dep in definitions for dep in deps)
                and len(deps) == len(set(deps)), code, name)
        parents[name] = deps
    try:
        ordered = list(TopologicalSorter(parents).static_order())
    except CycleError as error:
        raise VerificationError(code) from error
    reachable = set(roots)
    for name in reversed(ordered):
        if name in reachable:
            reachable.update(parents[name])
    require(reachable == definitions.keys(), code)
    return ordered


def _paper_claims(claims, paper, definitions, challenge):
    code = _PREFIX + "_PAPER"
    require(type(claims) is dict and 0 < len(claims) <= 64, code)
    declarations = {challenge}
    lines = paper.splitlines()
    seen = set()
    for name, row in claims.items():
        fields(row, ("line", "kind", "declaration", "target"), code)
        line = row["line"]
        require(_name(name) and type(line) is int and 0 < line <= len(lines)
                and line not in seen and lines[line - 1].strip(), code, name)
        seen.add(line)
        if row["kind"] == "formal":
            require(_name(row["declaration"]) and row["declaration"] not in declarations, code, name)
            declarations.add(row["declaration"])
            _target(row["target"], definitions)
        else:
            require(row["kind"] == "empirical" and row["declaration"] is None and row["target"] is None, code, name)
    return lines


def prepare_formal_target_review(expected_raw, candidate_raw, originals, *, adopted_expected_sha256,
                                 restricted=(), budget=None):
    """Bind declared targets and source originals without checking a proof term."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_SELECTION"
    require(type(expected_raw) is bytes and type(candidate_raw) is bytes and isinstance(originals, Mapping), code)
    used_bytes = len(expected_raw) + len(candidate_raw)
    require(used_bytes <= limits.bytes, "BYTE_LIMIT")
    expected_pin, candidate_pin = raw_digest(expected_raw), raw_digest(candidate_raw)
    blocked = frozenset(restricted)
    require(expected_pin == adopted_expected_sha256 and not blocked.intersection((expected_pin, candidate_pin)), code)
    expected = fields(decode(expected_raw, limits),
                      ("format", "foundation", "paper", "definitions", "challenge", "claims"), code)
    candidate = fields(decode(candidate_raw, limits), (
        "format", "challenge_sha256", "definitions", "declaration", "target", "answer",
        "manuscript", "proof_source", "declared_axioms",
    ), code)
    require(expected["format"] == REQUEST and candidate["format"] == CANDIDATE
            and candidate["challenge_sha256"] == expected_pin, code)
    read = original_reader(originals.__getitem__, blocked | {expected_pin, candidate_pin}, prefix=_PREFIX)
    counted = set()

    def original(ref):
        nonlocal used_bytes
        pin = verify_source_index(ref, read, budget, prefix=_PREFIX)
        if pin not in counted:
            counted.add(pin)
            used_bytes += ref["bytes"]
        require(used_bytes <= limits.bytes, "BYTE_LIMIT")
        return pin, read(pin, ref["bytes"])

    code = _PREFIX + "_FOUNDATION"
    foundation_pin, foundation_raw = original(expected["foundation"])
    foundation = fields(decode(foundation_raw, limits), ("format", "consumer", "toolchain", "allowed_axioms"), code)
    require(foundation["format"] == FOUNDATION and foundation["consumer"] == CONSUMER, code)
    toolchain_pin, _ = original(foundation["toolchain"])
    allowed = foundation["allowed_axioms"]
    require(type(allowed) is list and all(type(axiom) is str and axiom in ALLOWED for axiom in allowed)
            and len(set(allowed)) == len(allowed), code)
    declared = candidate["declared_axioms"]
    require(type(declared) is list and all(type(axiom) is str and axiom in allowed for axiom in declared)
            and len(set(declared)) == len(declared), _PREFIX + "_AXIOMS")

    definitions = expected["definitions"]
    require(canonical(candidate["definitions"], limits) == canonical(definitions, limits)
            and type(definitions) is dict, _PREFIX + "_DEFINITIONS")
    code = _PREFIX + "_CHALLENGE"
    challenge = fields(expected["challenge"], ("declaration", "target", "answer_slot"), code)
    target = _target(challenge["target"], definitions)
    require(_name(challenge["declaration"]) and candidate["declaration"] == challenge["declaration"]
            and canonical(candidate["target"], limits) == canonical(target, limits), code)
    require(challenge["answer_slot"] == "nat-literal" and target["shape"] == "boolean-evaluation"
            and _natural(candidate["answer"]) and candidate["answer"] == target["value"], _PREFIX + "_ANSWER")

    paper_pin, paper = original(expected["paper"])
    lines = _paper_claims(expected["claims"], paper, definitions, challenge["declaration"])
    candidates = fields(candidate["manuscript"], (name for name, row in expected["claims"].items()
                                                   if row["kind"] == "formal"), _PREFIX + "_PAPER")
    roots, coverage = {target["function"]}, {}
    for name, claim in expected["claims"].items():
        if claim["kind"] == "formal":
            submission = fields(candidates[name], ("declaration", "target"), _PREFIX + "_PAPER")
            require(submission["declaration"] == claim["declaration"]
                    and canonical(submission["target"], limits) == canonical(claim["target"], limits),
                    _PREFIX + "_PAPER_TARGET", name)
            roots.add(claim["target"]["function"])
        coverage[name] = {**claim, "status": "PENDING_PROOF" if claim["kind"] == "formal" else "UNRESOLVED",
                          "line_sha256": raw_digest(lines[claim["line"] - 1])}
    ordered = _definition_order(definitions, roots)
    definition_sources = {name: original(definitions[name]["source"])[0] for name in ordered}
    proof_pin, _ = original(candidate["proof_source"])
    require(len(set(definition_sources.values())) == len(definition_sources)
            and proof_pin not in definition_sources.values(), _PREFIX + "_DEFINITIONS")
    return {
        "format": REPORT, "status": "PENDING_NATIVE_TARGET_REVIEW",
        "expected_sha256": expected_pin, "candidate_sha256": candidate_pin,
        "foundation_sha256": foundation_pin, "toolchain_selection_sha256": toolchain_pin,
        "proof_source_sha256": proof_pin, "paper_sha256": paper_pin,
        "declared_axioms": declared, "allowed_axioms": allowed, "definition_sources": definition_sources,
        "challenge": challenge, "declared_answer": candidate["answer"], "claims": coverage,
        "kernel_checked": False, "scientific_use_authorized": False,
    }
