"""Owned original-byte proof template for the discrete literal SciCert fragment."""
import re
from itertools import chain
from math import isqrt

from .codec import decode
from .errors import require
from .lean_source import byte_source, kernel_decision
from .statements import object_arg, statement
from ..evidence.attestations import attachment_bytes
from ..language.v1.parser import parse
from ..numerics.rational import rational
from .compartment_domain import ERROR_PREDICATE, ERROR_RULE, PREDICATE, RULE

MODULES = ("SciCert.Wire.StrictJson", "SciCert.Wire.FormalGrammar", "SciCert.Wire.RationalText",
           "SciCert.Language.V1.Parser", "SciCert.Scientific.CompartmentTrajectory", "SciCert.Scientific.CompartmentOriginals")
ERROR_MODULES = (*MODULES, "SciCert.Scientific.CompartmentErrorBound", "SciCert.Scientific.CompartmentReductionOriginals")
NETWORK_MODULES = (*MODULES, "SciCert.Scientific.NetworkMemoryBound", "SciCert.Scientific.NetworkMemoryOriginals")
NETWORK_PROFILE = "direct-discrete-compartment-network-error/v1"
PAIR_PROFILE = "direct-discrete-two-compartment-error/v1"


def direct(verifier, root):
    return root["kind"] == "certificate" and verifier.payload(root)["rule"] in (RULE, ERROR_RULE)


def _literal(node, value):
    if type(value) is str:
        return node.kind == "string" and node["value"] == value
    if type(value) is int:
        if value < 0:
            return node.kind == "unary" and node["op"] == "-" and _literal(node["operand"], -value)
        return node.kind == "number" and node["text"] == str(value)
    return (type(value) is list and node.kind == "array" and len(node["items"]) == len(value)
            and all(_literal(n, v) for n, v in zip(node["items"], value, strict=True)))


def _literal_source(source, binding, request):
    declarations = list(parse(source).declarations)
    if len(declarations) == 2 and declarations[0].kind == "let":
        prefix = declarations.pop(0)
        if prefix["name"] != "result" or prefix["type"] is not None or not _literal(prefix["value"], 0):
            return False
    if len(declarations) != 1 or declarations[0].kind != "scientific":
        return False
    block = declarations[0]
    if block["category"] != "inference" or block["name"] != binding or len(block["members"]) != 1:
        return False
    member = block["members"][0]
    if member.kind != "property" or member["name"] != "definition":
        return False
    call = member["value"]
    if call.kind != "call" or call["callee"].kind != "name" or call["callee"]["name"] != "compartment_memory_reduction":
        return False
    args = call["arguments"]
    keys = set(request) - {"format"}
    return (len(args) == len(keys) and {arg["name"] for arg in args} == keys
            and all(_literal(arg["value"], request[arg["name"]]) for arg in args))


def _list(values):
    return "["+",".join(values)+"]"


def _rat(token, bits=4096):
    v = rational(token, bits)
    return f"(({v.numerator} : Rat) / {v.denominator})"


def _network_scope(verifier, q, model, forcing, error_upper):
    """Derive the partition and finite precision envelope from the authenticated originals."""
    limits = verifier.budget.limits
    names = model["compartments"]
    retained = [names.index(name) for name in q["retained"]]
    # A dense n-by-n original consumes at least n² wire nodes and verification
    # steps, before its schedule or any kernel computation is considered.
    max_dimension = isqrt(min(limits.nodes, limits.steps))
    require(len(names) <= max_dimension, "RESOURCE_LIMIT")
    numeric = chain((q["maximum_absolute_error"], model["step_seconds"], model["maximum_total"]), q["window"],
                    chain.from_iterable(model["matrix"]), chain.from_iterable(model["initial"]),
                    (v for stage in forcing["stages"] for side in ("lower", "upper") for v in stage[side]))
    width = 0
    for token in numeric:
        verifier.budget.tick()
        number = rational(token)
        width = max(width, abs(number.numerator).bit_length(), number.denominator.bit_length())
    input_bits = min(4096, limits.input_integer_bits)
    require(width <= input_bits, "INTEGER_LIMIT", "A network rational exceeds the selected input precision budget")
    active = set(retained)
    return {"dimension":len(names), "retained_indices":retained, "hidden_indices":[i for i in range(len(names)) if i not in active],
            "target_index":names.index(q["target"]), "memory_steps":q["memory_steps"], "knot_count":1+sum(stage["steps"] for stage in forcing["stages"]),
            "input_precision_used_bits":width, "maximum_dimension":max_dimension,
            "input_rational_bits":input_bits, "arithmetic_bits":limits.arithmetic_bits,
            "maximum_error_upper":error_upper}


def _network_literal(scope):
    natural = lambda k: str(scope[k])
    indices = lambda k: _list(str(i) for i in scope[k])
    values = [natural("dimension"), indices("retained_indices"), indices("hidden_indices"), natural("target_index"),
              natural("memory_steps"), natural("knot_count"), natural("input_precision_used_bits"),
              natural("maximum_dimension"), natural("input_rational_bits"), natural("arithmetic_bits")]
    return "def selectedNetwork : SciCert.NetworkMemoryOriginals.Scope := ⟨" + ", ".join(values) + "⟩"


def original_proof(verifier, root):
    return prepare(verifier, root)[0]


def prepare(verifier, root):
    """Capture the original-byte theorem and its receipt scope together."""
    require(direct(verifier, root), "UNRESOLVED_OBLIGATION")
    cert = verifier.payload(root)
    reduction = cert["rule"] == ERROR_RULE
    ref = cert["witness"]["domain"]
    verifier.expected_statement(cert["conclusion"], statement(ERROR_PREDICATE if reduction else PREDICATE, object_arg(ref)))
    domain = verifier.payload(ref)
    require(not domain["dependencies"], "UNRESOLVED_OBLIGATION", "Native compartment replay requires a direct binding without imports")
    materials = {k: attachment_bytes(domain[k], verifier.attachments) for k in ("source","request","model","forcing")}
    model = decode(materials["model"], verifier.budget.limits)
    q = decode(materials["request"], verifier.budget.limits)
    require(model["dynamics"] == "discrete-transfer" and _literal_source(materials["source"], domain["binding"], q),
            "UNRESOLVED_OBLIGATION", "Native replay covers a discrete map with one direct literal inference")
    meta = verifier.result(root).metadata
    network = None
    if reduction:
        if len(model["compartments"]) > 2:
            network = _network_scope(verifier, q, model, decode(materials["forcing"], verifier.budget.limits),
                                     meta["maximum_error_upper"])
        family = "NetworkMemoryOriginals" if network is not None else "CompartmentReductionOriginals"
        module, ns = "SciCert.Scientific." + family, "SciCert." + family
        target = "selectedNetwork errorBound" if network is not None else "errorBound"
        declaration = "def errorBound : Rat := " + _rat(meta["maximum_error_upper"], verifier.budget.limits.arithmetic_bits)
        if network is not None:
            declaration += "\n" + _network_literal(network)
        claim_name, theorem = "OriginalBound", "original_uniform_error"
    else:
        module = "SciCert.Scientific.CompartmentOriginals"
        ns = "SciCert.CompartmentOriginals"
        endpoint = meta["witness"]["exact_discrete_endpoint"]
        require(type(endpoint) is list, "UNRESOLVED_OBLIGATION")
        target = "finalInventory"
        declaration = "def finalInventory : List Rat := " + _list(_rat(x, verifier.budget.limits.arithmetic_bits) for x in endpoint)
        claim_name, theorem = "InhabitedAt", "original_trajectory"
    # Every rendered value is either bounded numeric data or captured literal bytes.
    pins = [domain[k]["sha256"] for k in ("model","forcing")]
    require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", domain["binding"]) and all(re.fullmatch(r"sha256:[0-9a-f]{64}", v) for v in pins),
            "UNRESOLVED_OBLIGATION", "The direct native profile uses ASCII binding identifiers and SHA-256 content addresses")
    text = ["import " + module, "namespace SciCertReplay",
            "set_option maxRecDepth 32768", "set_option maxHeartbeats 8000000"]
    for name, raw in materials.items():
        text.append(f"def {name}Bytes : List UInt8 := {byte_source(raw)}")
    for name, value in zip(("selected","modelId","forcingId"), (domain["binding"], *pins), strict=True):
        text.append(f'def {name} : String := "{value}"')
    text.append(declaration)
    terms = "sourceBytes requestBytes modelBytes forcingBytes selected modelId forcingId " + target
    check = f"{ns}.accepted {terms} = true"
    claim = f"{ns}.{claim_name} {terms}"
    text.extend([f"theorem verified : {check} := {kernel_decision(check, 'COMPARTMENT_DOMAIN_REJECTED')}",
                 f"theorem certified : {claim} := {ns}.{theorem} verified",
                 "#print axioms certified", "end SciCertReplay"])
    source = "\n".join(text)+"\n"
    require(len(source.encode()) <= verifier.budget.limits.bytes, "RESOURCE_LIMIT")
    return source, network
