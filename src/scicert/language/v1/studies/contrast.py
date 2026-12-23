"""What a measured contrast can establish on the declared support."""
from .balance import require

PAIR = ("evidence_gap", "contradicted")


def declarations(declared, resolution, study):
    names = set(PAIR).intersection(declared)
    if not names:
        return ()
    require(names == set(PAIR) and all(declared[k].kind == "let" for k in PAIR) and resolution is None,
            "Pair evidence_gap with contradicted or declare a resolution rule", study)
    for key in PAIR:
        require(declared["comparable"].span.end <= declared[key].span.start,
                "Explain evidence sufficiency only after the independent support guard", declared[key])
    require(declared["effect"].span.end <= declared["contradicted"].span.start,
            "Measure the effect before declaring contrary evidence", declared["contradicted"])
    return PAIR


def rule(pair, resolution, declared, reviewer, edges):
    if not pair:
        return "resolved-contrast/1" if resolution else "positive-support-only/1"
    for key, kind in zip(PAIR, ("String", "Bool")):
        require(reviewer["bindings"][key]["name"] == kind,
                f"{key} requires a {kind}", declared[key])
        require(not {"revision", "satisfied", *PAIR} & (set(edges[key]) - {key}),
                f"Derive {key} independently of the verdict and other criterion", declared[key])
    require("effect" in edges["contradicted"], "Derive contradicted from the measured effect",
            declared["contradicted"])
    if "effect" in edges["evidence_gap"]:
        require(declared["effect"].span.end <= declared["evidence_gap"].span.start,
                "Measure the effect before using it in evidence_gap", declared["evidence_gap"])
    return "explicit-contrast/1"


def extra(spec):
    if "resolution" in spec:
        return (spec["resolution"],)
    return PAIR if spec["decision_rule"] == "explicit-contrast/1" else ()


def incomparable(reason):
    """Only an evaluated false support guard can establish this finding."""
    return dict(issuance="incomparable", disposition="INCOMPARABLE",
                contrast_disposition="INCOMPARABLE", reason=reason)


def conclusion(spec, records, node):
    """Expose both original vocabularies without turning uncertainty into a sign."""
    result = _contrast(spec, records, node)
    sign = result["disposition"]
    result["contrast_disposition"] = sign
    result["disposition"] = {"POSITIVE": "SUPPORTED", "NEGATIVE": "CONTRADICTED",
                             "CONFLICT": "CONFLICTING_CRITERIA"}.get(sign, sign)
    return result


def _contrast(spec, records, node):
    def answer(name):
        return records[name]["value"]["value"]

    passed = answer("satisfied")
    contrary = False
    if "resolution" in spec:
        resolved = answer(spec["resolution"])
        require(resolved or not passed, "An unresolved comparison cannot satisfy the claim", node)
        if not resolved:
            return dict(status="INCONCLUSIVE", disposition="UNRESOLVED",
                        reason="The measured effect does not resolve the claim ("+spec["resolution"]+").")
        contrary = not passed
    elif spec["decision_rule"] == "explicit-contrast/1":
        gap = answer("evidence_gap").strip()
        if gap:
            return dict(status="INCONCLUSIVE", disposition="INSUFFICIENT_EVIDENCE", reason=gap)
        contrary = answer("contradicted")
        if passed and contrary:
            return dict(status="INCONCLUSIVE", disposition="CONFLICT",
                        reason="Both criteria hold. Review the evidence and decision boundaries.")
    if passed:
        return dict(status="SUPPORTED", disposition="POSITIVE", reason="The declared support criterion holds.")
    if contrary:
        return dict(status="REFUTED", disposition="NEGATIVE", reason="The declared contrary criterion holds.")
    return dict(status="INCONCLUSIVE", disposition="UNRESOLVED",
                reason="No decisive support or contrary evidence on this comparison.")


def describe(report):
    """Show the individual tests as well as the verdict that takes precedence."""
    if "disposition" not in report:
        return
    yield report["disposition"]+"  "+report["reason"]
    readings = report.get("assessment", {})
    if "satisfied" not in readings:
        return

    def observed(key):
        return "yes" if readings[key]["value"]["value"] else "no"

    spec = report["specification"]
    criteria = "Support criterion met  " + observed("satisfied")
    if "resolution" in spec:
        criteria += "    Resolved  " + observed(spec["resolution"])
    elif "contradicted" in readings:
        criteria += "    Contrary criterion met  " + observed("contradicted")
    else:
        criteria += "    No contrary test declared"
    yield criteria
    if report["disposition"] == "INSUFFICIENT_EVIDENCE":
        yield "The evidence gap prevents either criterion from deciding the claim."
