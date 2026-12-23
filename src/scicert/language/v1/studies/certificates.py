"""Rational witnesses for a closed claim, an inconsistent interval and a polynomial."""
from fractions import Fraction as Q

from scicert.core.codec import canonical, raw_digest
from scicert.numerics.rational import rational
from ..df01_admission import prepare_relativity_study_with_resolution
from ..df01_study import _compile_and_evaluate
from .balance import bounded, require, wire


def result(name, evidence, limitations):
    return {name: {"decision": "SUPPORTED", "evidence": evidence, "assumptions": [],
                   "limits": [limitations]}}


def relativity(source, provider, values):
    pinned = "sha256:88973fd9598e87a65c7a4b31078e6d13a6010f6d5e61615c589b6252127fa5eb"
    require(values["assumptions"] == [] and values["protocol"] ==
            {"intended_use": "synthetic-method-check", "units": "c=1"}, "Invalid flat-space scope")
    admission, linked = prepare_relativity_study_with_resolution(source, provider, provider_sha256=pinned)
    statement, _, _ = _compile_and_evaluate(linked, admission)
    require(values["checked_evidence"] == statement, "Witness differs from the compiled proposition")
    left, right = statement["operands"]
    require(statement["operator"] == "and" and left["relation"] == "Equal" and right["relation"] == "Less"
            and rational(left["left"]) == rational(left["right"])
            and rational(right["left"]) < rational(right["right"]), "False interval or time comparison")
    return result("invariance", statement, "One exact rational boost and one event pair in flat spacetime.")


def infeasibility(model, values):
    require(values["design_domain"] == {"field": "rational"} and
            values["infeasibility_target"] == {"unknown": "capacity", "predicate": "empty"} and
            values["method"] == {"name": "interval-intersection"} and values["assumptions"] == [] and
            values["protocol"] == {"intended_use": "synthetic-method-check"} and
            canonical(values["resource_limits"]) == canonical({"constraints": 2}), "Invalid design claim")
    low, high = [Q(item["value"]["right"]["text"]) for item in model["members"] if item.kind == "constraint"]
    require(low.numerator.bit_length() <= 128 and high.numerator.bit_length() <= 128, "Design numbers too wide")
    empty = low > high
    return {"no_design_exists": {
        "decision": "SUPPORTED" if empty else "REFUTED",
        "evidence": {"lower": wire(low), "upper": wire(high), "gap": wire(low - high),
                     "feasible_witness": None if empty else wire(low)},
        "assumptions": [], "limits": ["A single closed rational interval."]}}


def _coefficients(row):
    require(type(row) is list and 1 <= len(row) <= 33, "Expected ascending polynomial coefficients")
    return [rational(x, max_bits=64) for x in row]


def polynomial(values):
    """Check an imported sum-of-squares identity against a separately supplied target."""
    artifacts = values["original_artifacts"]
    require(type(artifacts) is list and len(artifacts) == 1 and values["assumptions"] == [] and
            values["requested_claims"] == [{"name": "theorem_claim", "relation": "nonnegative"}] and
            values["adopted_interpretation"] == {"domain": "rational", "basis": "ascending-powers"} and
            values["adapters"] == ["univariate-squares/v1"] and values["access_policy"] == "public" and
            values["protocol"] == {"intended_use": "synthetic-method-check"}, "Unsupported formal interpretation")
    proof = artifacts[0]
    require(values["provenance"] == {"artifact_sha256": raw_digest(canonical(proof))},
            "Imported proof bytes differ from the selected original")
    target = values["independent_statement"]
    require(type(target) is dict and target.keys() == {"coefficients", "relation"}
            and target["relation"] == "nonnegative" and type(proof) is dict and proof.keys() == {"squares"}
            and type(proof["squares"]) is list and 1 <= len(proof["squares"]) <= 16, "Invalid proof or target")
    coefficients = _coefficients(target["coefficients"])
    total = [Q(0)] * len(coefficients)
    for factor in proof["squares"]:
        row = _coefficients(factor)
        require(2 * len(row) - 1 <= len(total), "Square exceeds target degree")
        for i, a in enumerate(row):
            for j, b in enumerate(row):
                total[i + j] = bounded(total[i + j] + a * b)
    require(total == coefficients, "Proof does not establish the requested polynomial")
    return result("theorem_claim", {"identity": list(map(wire, total)), "squares": proof["squares"]},
                  "Host-checked rational polynomial identity. No general theorem import or kernel replay.")
