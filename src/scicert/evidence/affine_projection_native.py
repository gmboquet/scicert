"""Render checked endpoint and attained-range theorems for an existing ordered row system."""

from ..core.errors import require
from ..core.lean_source import kernel_decision
from .affine_feasibility_native import _numbers, _rational


MODULE = "SciCert.Statistics.AffineProjection"
METHODS = [MODULE + "." + name for name in ("endpoint_value", "endpoint_bound", "interpolate", "range_exact")]


def render(index, dimension, offset, coefficients, result, budget):
    """Render in the caller's namespace with SciCertAffineInput and AffineFeasibility open."""
    require(type(index) is int and index >= 0 and type(dimension) is int and dimension > 0, "AFFINE_PROOF_DIMENSION")
    require(type(result) is dict and result.keys() == {"lower", "upper"}, "AFFINE_PROJECTION_CERTIFICATE")
    quote = lambda q: _rational(q, budget)
    vector = lambda xs: _numbers(xs, budget)
    args = f"{dimension} rows{index} objectiveOffset{index} objectiveCoeffs{index}"
    lines = [f"def objectiveOffset{index} : ℚ := {quote(offset)}",
             f"def objectiveCoeffs{index} : List ℚ := {vector(coefficients)}"]
    audits = []
    for kind, sign in (("lower", "(-1)"), ("upper", "1")):
        cert = result[kind]
        require(type(cert) in (tuple, list) and len(cert) == 3, "AFFINE_PROJECTION_CERTIFICATE")
        value, point, weights = cert
        name = kind + str(index)
        valid = f"{MODULE}.EndpointOK {args} {sign} {name} {name}Point {name}Weights"
        lines.extend([f"def {name} : ℚ := {quote(value)}", f"def {name}Point : List ℚ := {vector(point)}",
                      f"def {name}Weights : List ℚ := {vector(weights)}", f"theorem {name}Valid : {valid} := "
                      + kernel_decision(valid, "AFFINE_PROJECTION_CERTIFICATE_REJECTED"),
                      f"#print axioms {name}Valid"])
        audits.append(name + "Valid")
    lines.extend([f"theorem range{index} (y : ℝ) : (∃ x, Fits {dimension} rows{index} x ∧",
                  f"    {MODULE}.value {dimension} objectiveOffset{index} objectiveCoeffs{index} x = y) ↔",
                  f"    (lower{index} : ℝ) ≤ y ∧ y ≤ (upper{index} : ℝ) :=",
                  f"  {MODULE}.range_exact lower{index}Valid upper{index}Valid y", f"#print axioms range{index}"])
    return lines, [*audits, "range" + str(index)]
