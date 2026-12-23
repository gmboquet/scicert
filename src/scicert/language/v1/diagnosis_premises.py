"""Locate unavailable study proof arguments without running a solver or prover."""
from fractions import Fraction

from .ast import export
from .diagnostic_report import finding, interval, unit
from .types import unit_info


_ENCLOSED = "scicert-enclosed-premises/1"
_MOVING = "scicert-transport-premises/1"


def _unit(text):
    return unit(unit_info(text)[0])


def _point(value):
    return interval(value, value) if value is not None else None


def _measurement(report, premises, first):
    """Only use amounts supplied by the typed matcher, never a parsed error string."""
    role = first["premise"]
    if premises["format"] == _MOVING:
        if role == "finest_budget":
            verification = report.get("verification", {})
            limit = verification.get("max_mean_error_si")
            failed = next((r["evidence"]["failed_indices"] for r in premises["arguments"]
                           if r["role"] == role), ())
            trials = verification.get("trials", ())
            worst = max((Fraction(trials[i]["peak_error_si"]) for i in failed if 0 <= i < len(trials)),
                        default=None)
            required = interval("0/1", limit) if limit is not None else None
            return "Worst finest-mesh mean error bound", _unit("kg/m^3"), required, _point(worst)
        if role == "courant":
            return "Maximum Courant number", "1", interval("0/1", "1/1"), None
        return "Moving transport " + role.replace("_", " "), "not applicable", None, None

    if role == "positive_singleton_rate":
        rate = first.get("rate_si")
        return ("Constant transfer rate", _unit("1/s"), interval("0/1", None, strict=True),
                interval(*rate) if rate else None)
    if role in ("rate_binding", "parameter_domain", "parameter_binding"):
        return "Constant transfer rate", _unit("1/s"), interval("0/1", None, strict=True), None
    if role == "domain":
        return "Initial time", _unit("s"), _point("0/1"), _point(first.get("start_si"))
    if role == "step_domain":
        return "Step duration", _unit("s"), interval("0/1", None, strict=True), _point(first.get("step_si"))
    if role == "initial":
        # The roles are assigned by the data, not the order of declarations.
        values = [Fraction(v) for v in first.get("volumes_si", {}).values()]
        if len(values) == 2:
            if max(values) != 1:
                return "Larger initial volume", _unit("m^3"), _point("1/1"), _point(max(values))
            return "Smaller initial volume", _unit("m^3"), _point("0/1"), _point(min(values))
        return "Initial volumes", _unit("m^3"), None, None
    if role == "inventory":
        return "Closed inventory", _unit("m^3"), _point("1/1"), None
    if role == "units":
        return "Storage volume", _unit("m^3"), None, None
    if role == "transfer":
        upper = premises["roles"]["upper"]
        factors = first.get("factors", [])
        # A coefficient has inverse-volume units only for the stated k * a^2.
        rates = next((fact["fields"] for fact in premises["source_facts"] if fact["premise"] == "units"), {})
        other = [name for name in factors if name != upper]
        if (factors.count(upper) == 2 and len(other) == 1
                and rates.get(other[0], {}).get("dimension") == list(unit_info("1/s")[0])):
            return "Quadratic transfer coefficient", _unit("1/m^3"), _point("1/1"), _point(first.get("coefficient_si"))
    if role in ("signed_flux", "transfer", "boundaries"):
        return "Transfer flux", _unit("m^3/s"), None, None
    return "Study " + role.replace("_", " "), "not applicable", None, None


def _explanation(premises, first):
    role = first["premise"]
    if premises["format"] == _MOVING:
        return next((r["evidence"]["reason"] for r in premises["arguments"]
                     if not r["met"] and "reason" in r["evidence"]),
                    "The transport argument lacks support for " + role.replace("_", " ") + ".")
    if role == "positive_singleton_rate":
        return "The analytic solution requires one strictly positive rate with zero interval width."
    if role == "domain":
        return "The analytic balance starts at time zero and requires a positive duration."
    if role == "initial":
        return "The two stores must start with exactly one cubic metre and zero cubic metres."
    if role == "transfer":
        return "The transfer law requires the draining store squared, a constant rate and a one-cubic-metre normalizer."
    if role == "typed_model":
        return "The model was refused before proof selection. " + first["remedy"]
    return "The analytic argument lacks support for " + role.replace("_", " ") + "."


def findings(report):
    """Return at most the first failed proof premise and its dependent conclusions."""
    premises = report.get("proof_premises")
    if not premises or premises.get("format") not in (_ENCLOSED, _MOVING):
        return []
    first = premises.get("first_unmet")
    if not first:
        if premises.get("analytic_applicable") is not False or not premises.get("lost_conclusions"):
            return []
        first = {"premise": "parameter_binding", "remedy": "Bind a complete input trial before selecting a theorem."}
    pin = premises["source_sha256"]
    span = first.get("span") or premises.get("model_span") or report.get("span")
    if span and not span.get("end") and report.get("span"):
        span = report["span"]
    claims, related = [], list(report.get("related", ()))
    for address, node in report.get("nodes", {}).items():
        if node["kind"] == "claim":
            claims.append(address)
            related.append({"source_sha256": node["source_sha256"], "span": node["span"], "claim": address})
    claims = sorted(claims or report.get("claims", ()))
    fallback = premises.get("fallback")
    action = fallback.get("action") if isinstance(fallback, dict) else fallback
    alternatives = []
    if isinstance(fallback, dict) and fallback.get("theorem"):
        alternatives.append("Conditional argument " + fallback["theorem"] + ". " + action)
    alternatives.append("Leave the affected conclusions open until the premises are independently supported.")
    evidence = {key: premises[key] for key in (
        "format", "model", "model_ast_sha256", "parameter_bindings_sha256", "trace_sha256",
        "theorem_sha256", "identity", "roles", "source_facts", "conditional_only",
        "lost_conclusions", "host_assumptions", "fallback", "kernel_checked",
    ) if key in premises}
    evidence["first_unmet"] = first
    evidence["remaining_arguments"] = [r["theorem"] for r in premises["arguments"]
                                       if r.get("route") == "conditional"]
    if report.get("refusal"):
        evidence["refusal"] = report["refusal"]
    quantity, units, required, observed = _measurement(report, premises, first)
    message = _explanation(premises, first)
    if premises.get("lost_conclusions"):
        message += " Unavailable conclusions include " + ", ".join(premises["lost_conclusions"]) + "."
    next_step = action if first["premise"] == "typed_model" and action else first["remedy"]
    return [finding("PROOF_" + first["premise"].upper(), "proof", message,
                    span=span, source_sha256=pin, quantity=quantity, units=units,
                    required=required, observed=observed, claims=claims, alternatives=alternatives,
                    next_step=next_step, evidence=evidence, related=related)]


def refusal(module, error):
    """Keep source admission refusals distinct from a kernel rejecting a theorem."""
    studies = [n for n in module.declarations if n.get("category") == "study"]
    if len(studies) != 1:
        return []
    declared = [m["value"] for m in studies[0]["members"] if m.kind == "property" and m["name"] == "assurance"]
    if len(declared) != 1 or declared[0].kind != "string":
        return []
    profile = declared[0]["value"]
    if profile == "enclosed-study/v1":
        from .studies.proof_premises import refusal as unavailable
    elif profile == "moving-transport/v1":
        from .studies.transport_premises import refusal as unavailable
    else:
        return []
    premises = getattr(error, "proof_premises", None) or unavailable(module, error)
    pin = module.source_sha256
    span = export(error.span if error.span.end else studies[0].span)
    claims = {f"{module.name}@{module.version}.{node['name']}":
              {"kind": "claim", "span": export(node.span), "source_sha256": pin}
              for node in module.declarations if node.get("category") == "claim"}
    return findings({"proof_premises": premises, "nodes": claims, "span": span,
                     "related": getattr(error, "related", []),
                     "refusal": {"code": error.code, "message": error.message, "span": span}})
