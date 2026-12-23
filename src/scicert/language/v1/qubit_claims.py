"""Source-bound exact probabilities for ideal single-qubit experiments."""
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import byte_source, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.core.scientific_types import QubitProjectiveInstrument, QubitRotation, QubitState
from scicert.numerics.rational import format_q, rational

from .parser import parse

FORMAT = "scicert-native-qubit-claim/1"
MAX_SOURCE_BYTES = 4096
MAX_OPERATIONS = 8
MAX_INPUT_BITS = 32
METHOD = "SciCert.Scientific.QubitInstrument"
PROFILE = "SciCert.Language.V1.QubitClaims"
METHOD_AUDITS = ["SciCert.Qubit." + name for name in (
    "density_principal_minors_iff", "plus_born_weight", "minus_born_weight",
    "probability_law", "conditional_valid", "unconditional_is_mixture", "orthogonal_transform_norm",
)]
INPUT_AUDITS = ["SciCertQubitClaim." + name for name in ("original_bytes", "outcomes", "asserted", "conclusion")]
AUTHORITY = {
    "scope": "exact-single-qubit-ideal-model/1",
    "per_input_kernel_proof": True,
    "physical_qualification_established": False,
    "independent_preparation_or_shot_accounting_established": False,
}
FIELDS = ("initial", "operations", "observable", "outcome", "scope", "equals")
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
OPERATIONS = {
    "discard": ".discard",
    "select_plus": ".select true",
    "select_minus": ".select false",
    "rotate": ".rotate",
}
SCOPES = {"unconditional": ".unconditional", "conditional": ".conditional", "joint": ".joint"}
_NO_RECEIPT = object()


@dataclass(frozen=True)
class Claim:
    module: str
    name: str
    initial_kind: str
    initial: tuple[Fraction, ...]
    operations: tuple
    observable: tuple[Fraction, ...]
    outcome: str
    scope: str
    asserted: Fraction


def _string(node):
    require(node.kind == "string", "QUBIT_CLAIM_LITERAL")
    return node["value"]


def _array(node, size=None):
    require(node.kind == "array", "QUBIT_CLAIM_LITERAL")
    items = node["items"]
    require(size is None or len(items) == size, "QUBIT_CLAIM_SHAPE")
    return items


def _coordinates(node, size):
    return tuple(rational(_string(item), MAX_INPUT_BITS) for item in _array(node, size))


def _call(node):
    require(node.kind == "call" and node["callee"].kind == "name", "QUBIT_CLAIM_CONSTRUCTOR")
    arguments = node["arguments"]
    require(len(arguments) == 1 and arguments[0]["name"] is None, "QUBIT_CLAIM_CONSTRUCTOR")
    return node["callee"]["name"], arguments[0]["value"]


def _operation(node):
    name, value = _call(node)
    require(name in OPERATIONS, "QUBIT_CLAIM_OPERATION")
    if name == "rotate":
        return name, tuple(_coordinates(row, 3) for row in _array(value, 3))
    return name, _coordinates(value, 3)


def _parse_claim(source):
    module = parse(source)
    require(module.language == "1.0" and module.version == "1" and
            all(IDENTIFIER.fullmatch(s) for s in module.name.split(".")) and
            len(module.declarations) == 1, "QUBIT_CLAIM_MODULE")
    declaration = module.declarations[0]
    require(declaration.kind == "scientific" and declaration["category"] == "claim" and
            IDENTIFIER.fullmatch(declaration["name"]), "QUBIT_CLAIM_DECLARATION")
    members = declaration["members"]
    require(all(member.kind == "property" for member in members) and
            tuple(member["name"] for member in members) == FIELDS, "QUBIT_CLAIM_FIELDS")
    initial, operations, observable, outcome, scope, equals = (member["value"] for member in members)
    initial_kind, coordinates = _call(initial)
    require(initial_kind in ("bloch", "density"), "QUBIT_CLAIM_INITIAL")
    steps = _array(operations)
    require(len(steps) <= MAX_OPERATIONS, "QUBIT_CLAIM_OPERATION_LIMIT")
    outcome, scope = _string(outcome), _string(scope)
    require(outcome in ("plus", "minus") and scope in SCOPES, "QUBIT_CLAIM_TARGET")
    asserted = rational(_string(equals), MAX_INPUT_BITS)
    return Claim(module.name, declaration["name"], initial_kind,
                 _coordinates(coordinates, 3 if initial_kind == "bloch" else 4),
                 tuple(map(_operation, steps)), _coordinates(observable, 3), outcome, scope, asserted)


def _findings(claim):
    initial = QubitState if claim.initial_kind == "bloch" else QubitState.from_density
    state = initial(claim.initial)
    mass = Fraction(1)
    selected = False
    for name, data in claim.operations:
        if name == "rotate":
            state = QubitRotation(data).apply(state)
            continue
        measurement = QubitProjectiveInstrument(data).measure(state)
        if name == "discard":
            state = measurement.unconditional_state
            continue
        event = measurement.plus if name == "select_plus" else measurement.minus
        require(event.conditional_state is not None, "QUBIT_CLAIM_IMPOSSIBLE_SELECTION")
        state = event.conditional_state
        mass *= event.probability
        selected = True
    require(selected == (claim.scope != "unconditional"), "QUBIT_CLAIM_SELECTION_SCOPE")
    final = QubitProjectiveInstrument(claim.observable).measure(state)
    probability = (final.plus if claim.outcome == "plus" else final.minus).probability
    return mass, probability, mass * probability if claim.scope == "joint" else probability


def _lean_rational(value):
    return f"(({value.numerator} : ℚ) / {value.denominator})"


def _lean_coordinates(values):
    return "⟨" + ", ".join(map(_lean_rational, values)) + "⟩"


def _lean_operation(operation):
    name, values = operation
    term = _lean_coordinates(values) if name != "rotate" else (
        "⟨" + ", ".join(map(_lean_coordinates, values)) + "⟩"
    )
    return f"{OPERATIONS[name]} {term}"


def render_proof(source, claim, findings):
    """Generate a closed theorem connecting the verbatim source and its exact finding."""
    initial = _lean_coordinates(claim.initial)
    operations = ", ".join(map(_lean_operation, claim.operations))
    observable = _lean_coordinates(claim.observable)
    plus = "true" if claim.outcome == "plus" else "false"
    proof = f"""import {PROFILE}
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace SciCertQubitClaim
open {PROFILE}
def program : Claim :=
  ⟨"{claim.module}", "{claim.name}", .{claim.initial_kind} {initial}, [{operations}],
    {observable}, {plus}, {SCOPES[claim.scope]}, {_lean_rational(claim.asserted)}⟩
def original : List UInt8 := {byte_source(source)}
def finding : Finding := {_lean_coordinates(findings)}
theorem original_bytes : program.source.toUTF8.data.toList = original := {kernel_decision(
        "program.source.toUTF8.data.toList = original", "QUBIT_CLAIM_CANONICAL_SOURCE")}
theorem outcomes : program.evaluate = some finding := {kernel_decision(
        "program.evaluate = some finding", "QUBIT_CLAIM_EVALUATION_MISMATCH")}
theorem asserted : finding.claimProbability = program.asserted := {kernel_decision(
        "finding.claimProbability = program.asserted", "QUBIT_CLAIM_FALSE")}
theorem conclusion : program.proves original finding := ⟨original_bytes, outcomes, asserted⟩
"""
    return proof + "".join(f"#print axioms {name}\n" for name in INPUT_AUDITS) + "end SciCertQubitClaim\n"


def prepare_claim(source, adopted_digest):
    """Read the selected original and check the experiment's host semantics."""
    require(type(source) is bytes and 0 < len(source) <= MAX_SOURCE_BYTES and source.isascii(),
            "QUBIT_CLAIM_SOURCE_LIMIT")
    require(raw_digest(source) == adopted_digest, "QUBIT_CLAIM_SOURCE_IDENTITY")
    claim = _parse_claim(source)
    return claim, _findings(claim)


def prove_claim(source, *, adopted_digest, installation, proof_source, receipt=_NO_RECEIPT, budget=None):
    """Check a new claim or replay retained evidence using a fresh kernel instance."""
    claim, findings = prepare_claim(source, adopted_digest)
    evidence = {
        "source_sha256": adopted_digest,
        "module": claim.module,
        "claim": claim.name,
        "probability_scope": claim.scope,
        "outcome": claim.outcome,
        "asserted_probability": format_q(claim.asserted),
        "selection_probability": format_q(findings[0]),
        "outcome_probability": format_q(findings[1]),
        "claim_probability": format_q(findings[2]),
        "theorem": INPUT_AUDITS[-1],
    }
    if receipt is not _NO_RECEIPT:
        require(type(receipt) is dict and set(receipt) == {"format", "evidence", "verification", "authority"}
                and receipt["format"] == FORMAT, "QUBIT_CLAIM_RECEIPT")
        require(canonical(receipt["authority"]) == canonical(AUTHORITY) and
                canonical(receipt["evidence"]) == canonical(evidence), "QUBIT_CLAIM_REPLAY_MISMATCH")
    proof = render_proof(source, claim, findings)
    verification = check_owned_source(
        installation, [METHOD, PROFILE], METHOD_AUDITS, INPUT_AUDITS, proof, proof_source,
        budget or Budget(Limits(seconds=300)),
        helpers=[Path(__file__), Path(__file__).with_name("parser.py"),
                 Path(__file__).parents[2] / "core" / "scientific_types.py",
                 Path(__file__).parents[2] / "core" / "lean_source.py"],
    )
    return {"format": FORMAT, "evidence": evidence, "verification": verification,
            "authority": AUTHORITY.copy()}
