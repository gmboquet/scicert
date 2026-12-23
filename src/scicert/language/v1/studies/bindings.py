"""Admit registered scientific interfaces. The balance solver has no source roster."""
import json
import re

from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from ..ast import export
from . import certificates, conversion, history, intervention, search
from .balance import require

LIMITS = Limits(bytes=131072, depth=32, nodes=16384, string_chars=2048)


def signature(module):
    """Fingerprint the declared interface AND body, excluding whitespace and locations.

    The interval profile exposes the two numeric endpoints as user parameters.
    Other registered procedures accept new input values, not new semantics.
    """
    def clean(value):
        if isinstance(value, dict):
            if value.get("kind") == "constraint" and "fields" in value:
                rhs = value["fields"]["value"]
                if (rhs["kind"] == "binary" and rhs["fields"]["left"]["kind"] == "name"
                        and rhs["fields"]["left"]["fields"]["name"] == "capacity"
                        and rhs["fields"]["right"]["kind"] == "number"):
                    endpoint = rhs["fields"]["right"]["fields"]["text"]
                    if re.fullmatch(r"[0-9]{1,30}", endpoint):
                        rhs["fields"]["right"]["fields"]["text"] = "<endpoint>"
            return {k: clean(v) for k, v in value.items() if not (k == "span" and "fields" in value)}
        if isinstance(value, list):
            return [clean(v) for v in value]
        return value

    body = [module.language, clean(export(module.declarations))]
    return raw_digest(json.dumps(body, separators=(",", ":"), sort_keys=True).encode())


# The pin selects a checked combination of signatures, operators, references
# and claim meanings. Never dispatch on a possibly misleading module name.
INTERFACES = {
    "sha256:d36d0c53a2a37a59a243b0498c283e60e43e0a43c3a5791a53c64795d82e58b6": "cluster-randomization",
    "sha256:9edeb316a4e77403845755302c8f7620b94e9c8110ecb7b4549be340d3c7fd4b": "closed-conversion",
    "sha256:87e738ff4bfb07c6d91a890566444cf7da6690bfbcca0d4da4523641b501155a": "joint-search",
    "sha256:fcaa309f0e7f0c7ed6ea3ab532d9fd430112b1061131bedc08371a85d8fa3c08": "polynomial-squares",
    "sha256:b17074d2a4789a5f86e2d2221b3746735271dbcb220e151882b753af70f5e384": "shared-chronology",
    "sha256:fd48846422b1858033c3b01d4689d4216f9adae3e89e595cd3b3e18cbd43d6da": "interval-intersection",
    "sha256:d7d76b08982579ebabe4e5dcc33c2fe6c43d7f21043f4f58258be9049bb89040": "flat-spacetime",
}


def evaluate(module, raw, provider):
    from .profile_registry import method_for

    profile = method_for(module, provider=provider is not None)
    require(raw is not None and type(raw) is bytes, "Supply this method's original inputs with --inputs")
    data = decode(raw, LIMITS)
    inputs = {node["name"]: node for node in module.declarations if node.kind == "input"}
    require(type(data) is dict and data.keys() == inputs.keys(),
            "Expected exactly these inputs: " + ", ".join(inputs))
    claims = [c["name"] for c in module.declarations if c.kind == "scientific" and c["category"] == "claim"]
    require(data["assurance_plan"] == {"claims": claims, "use": "synthetic-method-check", "scope": "conditional"}
            and type(data["protocol"]) is dict and data["protocol"].get("intended_use") == "synthetic-method-check",
            "Wrong claim set, intended use or assurance scope")
    if profile == "flat-spacetime":
        results = certificates.relativity(module.source, provider, data)
    elif profile == "interval-intersection":
        model = next(n for n in module.declarations if n.kind == "scientific" and n["category"] == "model")
        results = certificates.infeasibility(model, data)
    else:
        operation = {"cluster-randomization": intervention.evaluate,
                     "closed-conversion": conversion.evaluate,
                     "joint-search": search.evaluate,
                     "shared-chronology": history.evaluate,
                     "polynomial-squares": certificates.polynomial}[profile]
        results = operation(data)
    require(set(results) == set(claims), "Missing claim result")
    bindings = {}
    for name, node in inputs.items():
        span = node["type"].span
        bindings[name] = {"type": module.source[span.start:span.end].decode(), "line": node.span.line,
                          "value_sha256": raw_digest(canonical(data[name], LIMITS))}
    decisions = {row["decision"] for row in results.values()}
    status = next(key for key in ("REFUTED", "INCONCLUSIVE", "SUPPORTED") if key in decisions)
    return {"profile": profile, "interface_sha256": signature(module), "status": status,
            "inputs_sha256": raw_digest(raw), "provider_sha256": raw_digest(provider) if provider else None,
            "bindings": bindings, "claims": results, "scope": "Conditional synthetic method check"}
