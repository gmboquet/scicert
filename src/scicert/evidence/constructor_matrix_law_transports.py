"""Check a relabeling of the original finite trials and any selected observable."""

from pathlib import Path
from tempfile import TemporaryDirectory

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..core.owned_kernel import check_owned_source
from ..core.owned_library import ordered_imports
from ..core.scientific_kernel import _string
from ..numerics.rational import rational
from .closed_context_originals import original_consumer_row
from .constructor_matrix_probability import _WIRE
from .geolean_handoff_common import fields
from .workload_measurement import _digest


WITNESS = "scicert-w38-finite-product-transport-witness/1"
_CODE = "W38_CONSTRUCTOR_LAW_TRANSPORT"
_MODULE = "SciCert.Scientific.FiniteProductTransportSource"
_NAMESPACE = "SciCert.FiniteProductTransportInput"
_SOURCE_LIMIT = 600_000


def _adopted_map(raw, role, source, destination, draws):
    names = ("format", "law_witness", "source_request", "destination_request", "permutation", "complement")
    witness = fields(decode(raw, _WIRE), names, _CODE + "_WITNESS")
    require(raw == canonical(witness, _WIRE) and witness["format"] == WITNESS and witness["law_witness"] == role
            and witness["source_request"] == source and witness["destination_request"] == destination,
            _CODE + "_WITNESS")
    order = witness["permutation"]
    require(type(order) is list and len(order) == draws and all(type(index) is int for index in order)
            and set(order) == set(range(draws)) and type(witness["complement"]) is bool, _CODE + "_PERMUTATION")
    return witness


def _pairings(documents, witness, source, destination, variable, budget):
    original, mapped = (decode(documents[role], _WIRE) for role in ("source", "destination"))
    bits = min(96, budget.limits.input_integer_bits)
    parameter = rational(original["parameter"], bits)
    target = rational(mapped["parameter"], bits)
    complement = witness["complement"]
    require(target == (1 - parameter if complement else parameter), _CODE + "_PARAMETER")
    targets = {tuple(row["trace"]): (row, mass)
               for row, mass in zip(mapped["assignments"], destination["result"]["masses"], strict=True)}
    result = []
    for row, mass in zip(original["assignments"], source["result"]["masses"], strict=True):
        budget.tick()
        trace = row["trace"]
        image = tuple(trace[axis] ^ complement for axis in witness["permutation"])
        require(image in targets, _CODE + "_TRACE")
        other, other_mass = targets.pop(image)
        require(mass == other_mass, _CODE + "_MASS")
        pair = {"source": trace, "destination": other["trace"], "mass": mass}
        if variable:
            require(row["value"] == other["value"], _CODE + "_IMAGE")
            pair["value"] = row["value"]
        result.append(pair)
    require(not targets, _CODE + "_TRACE")
    return result


def _replay(documents, witness, source, destination, lane, pairings, installation, budget, blocked):
    lines = SourceLines(_SOURCE_LIMIT)
    lines.extend([
        f"import {_MODULE}", "set_option maxRecDepth 20000", "set_option maxHeartbeats 4000000",
        f"namespace {_NAMESPACE}", f"open {_MODULE}", "open SciCert.Scientific.FiniteProductSource",
        f"def wireLimits : SciCert.Wire.Limits := ⟨{_WIRE.bytes}, {_WIRE.depth}, {_WIRE.nodes}, {_WIRE.string_chars}⟩",
    ])
    for role, raw in documents.items():
        budget.tick(len(raw))
        lines.append(f"def {role}Bytes : List UInt8 := {byte_source(raw)}")
    order = ", ".join(f"⟨{pair['source']}, {pair['destination']}⟩" for pair in pairings)
    complement = str(witness["complement"]).lower()
    scope = f"({_string(source[lane]['identifier'])}, {_string(destination[lane]['identifier'])})"
    requests = f"({_string(source['request'])}, {_string(destination['request'])})"
    draws = source["sample_space"]["extent"]
    source_width, destination_width = (item["output_space"]["extent"] for item in (source, destination))
    variable = str(lane == "variable").lower()
    statement = ("evaluateOriginal transportBytes sourceBytes destinationBytes witnessBytes "
                 f"{scope} {requests} wireLimits {draws} {source_width} {destination_width} {variable} = some expected")
    lines.extend([
        f"def expected : Checked := ⟨{complement}, [{order}]⟩",
        f"theorem exactOriginals : {statement} := " + kernel_decision(statement, _CODE),
        "theorem preservesFamilyMass (index : Fin expected.pairings.length) (p : Rat) :",
        "    productMass p (expected.pairings.get index).source =",
        "      productMass (parameterMap expected.complement p) (expected.pairings.get index).destination := by",
        "  have allCounts : ∀ k : Fin expected.pairings.length,",
        "      CountMatch expected.complement (expected.pairings.get k) := by decide +kernel",
        "  exact family_mass expected.complement _ (allCounts index) p",
    ])
    names = [f"{_NAMESPACE}.{name}" for name in ("exactOriginals", "preservesFamilyMass")]
    lines.extend([*(f"#print axioms {name}" for name in names), f"end {_NAMESPACE}"])
    generated = lines.source()
    methods = ["SciCert.Wire.Fields.decodeBytes_sound", f"{_MODULE}.family_mass"]
    with TemporaryDirectory(prefix="scicert-w38-finite-product-transport-") as folder:
        evidence = check_owned_source(
            installation, ordered_imports(installation, [_MODULE], budget), methods, names,
            generated, Path(folder) / "FiniteProductTransportInput.lean", budget, helpers=[Path(__file__)],
            source_limit=_SOURCE_LIMIT,
        )
    environment = installation.proof_environment.identity
    proof = (evidence["proof_source_sha256"], evidence["proof_object_sha256"])
    require(all(evidence[key] is True for key in ("accepted", "per_input_kernel_proof", "kernel_checked"))
            and evidence["proof_environment"]["manifest_sha256"] == environment
            and evidence["input_command"]["compiler_sha256"] == installation.compiler_digest
            and proof[0] == raw_digest(generated.encode("utf-8")) and all(map(_digest, proof))
            and blocked.isdisjoint(proof), _CODE + "_PROOF")
    return {"proof_source_sha256": proof[0], "proof_object_sha256": proof[1], "proof_environment_sha256": environment,
            "compiler_sha256": installation.compiler_digest, "method_audits": evidence["method_audits"],
            "input_audits": evidence["input_audits"]}


def bind_law_transports(selections, *, contexts, rows, products, read, installation, budget, blocked):
    """Join the law witness to the exact original inputs and enumerate its trace bijection."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    indexed = {pin: {} for pin in contexts}
    for row in rows:
        indexed[row["context"]][row["identifier"]] = row
    by_request = {(result["context"], result["request"]): result for result in products}
    bound = {}
    for selected in selections:
        budget.tick()
        fields(selected, ("context", "transport", "source_request", "destination_request", "witness"),
               _CODE + "_SELECTION")
        context, pin, source_pin, destination_pin = (selected[name] for name in (
            "context", "witness", "source_request", "destination_request",
        ))
        require(all(map(_digest, (context, pin, source_pin, destination_pin))) and context in contexts
                and (context, source_pin) in by_request and (context, destination_pin) in by_request, _CODE + "_SELECTION")
        group = indexed[context]
        declaration, view = original_consumer_row(contexts[context], group, selected["transport"], "transport", budget,
                                                  code=_CODE + "_DECLARATION")
        key = (context, declaration["identifier"])
        require(key not in bound, _CODE + "_DUPLICATE")
        kind = group[view["source_declaration"]]["constructor"]
        require(kind in ("law", "random-variable") and "law" in view["witness"], _CODE + "_PROFILE")
        lane = "law" if kind == "law" else "variable"
        source, destination = by_request[context, source_pin], by_request[context, destination_pin]
        require(source[lane]["identifier"] == view["source_declaration"]
                and destination[lane]["identifier"] == view["destination"], _CODE + "_ENDPOINTS")
        draws = source["sample_space"]["extent"]
        require(draws == destination["sample_space"]["extent"]
                and (lane == "law" or source["output_space"] == destination["output_space"]), _CODE + "_SPACES")
        documents = {"transport": read(declaration["source"], _WIRE.bytes), "source": read(source["source"], _WIRE.bytes),
                     "destination": read(destination["source"], _WIRE.bytes), "witness": read(pin, _WIRE.bytes)}
        witness = _adopted_map(documents["witness"], view["witness"]["law"], source_pin, destination_pin, draws)
        pairings = _pairings(documents, witness, source, destination, lane == "variable", budget)
        result = {"context": context, "transport": declaration, "source_request": source_pin,
                  "destination_request": destination_pin, "witness_sha256": pin, "witness": witness,
                  "trace_bijection": pairings, "scope": kind, "empirical_acquisition_established": False,
                  "remaining_roles": sorted(view["witness"].keys() - {"law"})}
        if installation is not None:
            native = _replay(documents, witness, source, destination, lane, pairings, installation, budget, blocked)
            native["upstream_proofs"] = {role: item["native"]["proof_object_sha256"]
                                         for role, item in (("source", source), ("destination", destination))}
            result["native"] = native
        bound[key] = result
    return [binding for _, binding in sorted(bound.items())]
