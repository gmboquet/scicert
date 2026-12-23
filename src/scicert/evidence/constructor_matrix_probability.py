"""Reconstruct a Bernoulli product and its total typed finite pushforward."""

from fractions import Fraction
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..core.owned_kernel import check_owned_source
from ..core.owned_library import ordered_imports
from ..numerics.rational import format_q, rational
from .closed_context_originals import original_consumer_row
from .geolean_handoff_common import fields
from .workload_measurement import _digest


SOURCE = "scicert-w38-finite-product-map/1"
REQUEST = "scicert-w38-finite-product-request/1"
_CODE = "W38_CONSTRUCTOR_PROBABILITY"
_FAMILY = "bernoulli-product/v1"
_WIRE = Limits(bytes=128_000, depth=16, nodes=12_000, string_chars=8192)
_SOURCE_LIMIT = 400_000
_INPUT_BITS = 96
_MAX_DRAWS = 6
_MAX_COMPONENTS = 8
_MODULE = "SciCert.Scientific.FiniteProductSource"
_NAMESPACE = "SciCert.FiniteProductInput"
_DECLARATION = _NAMESPACE + ".checkedPushforward"


def _role(context, rows, identifier, kind, budget):
    return original_consumer_row(context, rows, identifier, kind, budget, code=_CODE + "_DECLARATION")


def _space(context, rows, identifier, budget):
    row, denotation = _role(context, rows, identifier, "space", budget)
    payload = context.declarations[identifier].payload
    return {**row, "extent": payload["extent"], "dimension": denotation["dimension"]}


def _derive(raw, draws, components, budget):
    source = fields(decode(raw, _WIRE), ("format", "parameter", "assignments"), _CODE + "_SOURCE")
    require(source["format"] == SOURCE and raw == canonical(source, _WIRE), _CODE + "_SOURCE")
    bits = min(_INPUT_BITS, budget.limits.input_integer_bits)
    parameter = rational(source["parameter"], bits)
    require(0 <= parameter <= 1, _CODE + "_PARAMETER")
    assignments = source["assignments"]
    require(type(assignments) is list and len(assignments) == 2 ** draws, _CODE + "_SUPPORT")
    masses, pushforward = [], {}
    for trace, entry in zip(product((0, 1), repeat=draws), assignments, strict=True):
        row = fields(entry, ("trace", "value"), _CODE + "_ASSIGNMENT")
        actual, value = row["trace"], row["value"]
        require(type(actual) is list and all(type(bit) is int for bit in actual) and tuple(actual) == trace,
                _CODE + "_SUPPORT")
        require(type(value) is list and len(value) == components, _CODE + "_OUTPUT")
        image = tuple(rational(entry, bits) for entry in value)
        successes = sum(trace)
        mass = budget.fraction(parameter ** successes * (1 - parameter) ** (draws - successes))
        masses.append(mass)
        pushforward[image] = budget.fraction(pushforward.get(image, Fraction(0)) + mass)
    require(sum(masses) == 1 and sum(pushforward.values()) == 1, _CODE + "_NORMALIZATION")
    expectation = []
    for index in range(components):
        moment = Fraction(0)
        for vector, mass in pushforward.items():
            moment = budget.fraction(moment + budget.fraction(vector[index] * mass))
        expectation.append(format_q(moment))
    return {
        "masses": [format_q(mass) for mass in masses],
        "pushforward": [{"value": list(map(format_q, value)), "mass": format_q(mass)}
                        for value, mass in pushforward.items()],
        "expectation": expectation,
    }


def _replay(raw, request, request_scope, result, draws, components, installation, budget, blocked):
    result_bytes = canonical(result, _WIRE)
    budget.tick(len(raw) + len(request) + len(result_bytes))
    pins = [request_scope[role] for role in ("source", "context")]
    pins.extend(request_scope[role][name] for role in ("law", "variable") for name in ("source", "request"))
    require(all(map(_digest, pins)), _CODE + "_REQUEST")
    pin_literals = ", ".join(f'"{pin}"' for pin in pins)
    statement = "decodeRequest requestBytes wireLimits = some requestPins ∧ expected.isSome = true ∧ evaluated = expected"
    lines = SourceLines(_SOURCE_LIMIT)
    lines.extend([
        f"import {_MODULE}", "set_option maxRecDepth 20000", "set_option maxHeartbeats 4000000",
        f"namespace {_NAMESPACE}", f"open {_MODULE}",
        f"def wireLimits : SciCert.Wire.Limits := ⟨{_WIRE.bytes}, {_WIRE.depth}, {_WIRE.nodes}, {_WIRE.string_chars}⟩",
        f"def assignmentBytes : List UInt8 := {byte_source(raw)}",
        f"def requestBytes : List UInt8 := {byte_source(request)}",
        f"def resultBytes : List UInt8 := {byte_source(result_bytes)}",
        f"def requestPins : List String := [{pin_literals}]",
        "def expected := decodeResult resultBytes wireLimits",
        f"def evaluated := evaluateOriginal assignmentBytes wireLimits {draws} {components}",
        f"theorem checkedPushforward : {statement} := " + kernel_decision(statement, _CODE),
        f"#print axioms {_DECLARATION}", f"end {_NAMESPACE}",
    ])
    generated = lines.source()
    with TemporaryDirectory(prefix="scicert-w38-finite-product-") as folder:
        evidence = check_owned_source(
            installation, ordered_imports(installation, [_MODULE], budget),
            ["SciCert.Wire.Fields.decodeBytes_sound", _MODULE + ".productMass_formula"], [_DECLARATION],
            generated, Path(folder) / "FiniteProductInput.lean", budget, helpers=[Path(__file__)],
            source_limit=_SOURCE_LIMIT,
        )
    environment = installation.proof_environment.identity
    proof_pins = (evidence["proof_source_sha256"], evidence["proof_object_sha256"])
    proof_checks = ("accepted", "per_input_kernel_proof", "kernel_checked")
    require(all(evidence[key] is True for key in proof_checks)
            and evidence["proof_environment"]["manifest_sha256"] == environment
            and evidence["input_command"]["compiler_sha256"] == installation.compiler_digest
            and proof_pins[0] == raw_digest(generated.encode("utf-8")) and all(map(_digest, proof_pins))
            and blocked.isdisjoint(proof_pins), _CODE + "_PROOF")
    return {
        "proof_source_sha256": proof_pins[0], "proof_object_sha256": proof_pins[1],
        "proof_environment_sha256": environment, "compiler_sha256": installation.compiler_digest,
        "source_sha256": raw_digest(raw), "request_sha256": raw_digest(request),
        "result_sha256": raw_digest(result_bytes),
        "checked_declaration": _DECLARATION, "method_audits": evidence["method_audits"],
        "input_audits": evidence["input_audits"], "original_context_linkage": "HOST_VERIFIED",
    }


def bind_probability_consumers(selections, *, contexts, rows, read, installation, budget, blocked):
    """Bind an independently selected finite product map to original scientific declarations."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    groups = {pin: {} for pin in contexts}
    for row in rows:
        groups[row["context"]][row["identifier"]] = row
    bound = {}
    for selected in selections:
        budget.tick()
        fields(selected, ("context", "law", "variable", "source", "request"), _CODE + "_SELECTION")
        context_pin, source_pin, request_pin = (selected[key] for key in ("context", "source", "request"))
        require(all(map(_digest, (context_pin, source_pin, request_pin))) and context_pin in groups
                and source_pin != request_pin and request_pin not in bound, _CODE + "_SELECTION")
        context, group = contexts[context_pin], groups[context_pin]
        law, law_view = _role(context, group, selected["law"], "law", budget)
        variable, variable_view = _role(context, group, selected["variable"], "random-variable", budget)
        require(law_view["family"] == _FAMILY and variable_view["law"] == law["identifier"], _CODE + "_LAW")
        parameter = _space(context, group, law_view["parameter_space"], budget)
        sample = _space(context, group, law_view["sample_space"], budget)
        output = _space(context, group, variable_view["space"], budget)
        draws, components = sample["extent"], output["extent"]
        require(parameter["extent"] == 1 and parameter["dimension"] == sample["dimension"] == ["0/1"] * 7
                and output["dimension"] == variable_view["dimension"] and 1 <= draws <= _MAX_DRAWS
                and 1 <= components <= _MAX_COMPONENTS, _CODE + "_SPACES")
        expected = {
            "format": REQUEST, "source": source_pin, "context": context_pin,
            "law": {key: law[key] for key in ("source", "request")},
            "variable": {key: variable[key] for key in ("source", "request")},
        }
        request = read(request_pin, _WIRE.bytes)
        require(request == canonical(expected, _WIRE), _CODE + "_REQUEST")
        raw = read(source_pin, _WIRE.bytes)
        result = _derive(raw, draws, components, budget)
        bound[request_pin] = {
            "context": context_pin, "source": source_pin, "request": request_pin,
            "family": _FAMILY, "law": law, "variable": variable,
            "parameter_space": parameter, "sample_space": sample, "output_space": output,
            "result": result, "empirical_acquisition_established": False,
        }
        if installation is not None:
            bound[request_pin]["native"] = _replay(raw, request, expected, result, draws, components,
                                                   installation, budget, blocked)
    return [binding for _, binding in sorted(bound.items())]
