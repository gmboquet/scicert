"""Kernel replay of closed rational halfspaces and their feasibility certificates."""
from fractions import Fraction
from pathlib import Path

from ..core.errors import require
from ..core.lean_source import SourceLines, kernel_decision
from ..core.owned_kernel import check_owned_source


MODULE = "SciCert.Statistics.AffineFeasibility"
NAMESPACE = "SciCertAffineInput"
METHODS = [MODULE + ".point_sound", MODULE + ".dual_sound"]


def _rational(q, budget):
    require(type(q) in (int, Fraction), "AFFINE_PROOF_RATIONAL")
    budget.fraction(q)
    # Hexadecimal also handles witnesses beyond Python's decimal conversion limit.
    n, d = hex(q.numerator), hex(q.denominator)
    return n if q.denominator == 1 else f"({n}/{d} : ℚ)"


def _numbers(xs, budget):
    require(type(xs) in (tuple, list), "AFFINE_PROOF_VECTOR")
    return "[" + ",".join(_rational(x, budget) for x in xs) + "]"


def render(systems, budget, *, source_limit=None):
    """Quote the systems in order. All identifiers and theorem names are verifier-owned."""
    require(type(systems) in (list, tuple) and systems, "AFFINE_PROOF_SYSTEMS")
    lines = SourceLines(source_limit)
    lines.extend([f"import {MODULE}", "set_option maxRecDepth 40000", "set_option maxHeartbeats 6000000",
             f"namespace {NAMESPACE}", f"open {MODULE}"])
    audits = []
    for i, system in enumerate(systems):
        budget.tick()
        require(type(system) in (tuple, list) and len(system) == 3, "AFFINE_PROOF_SYSTEM")
        rows, dimension, cert = system
        require(type(dimension) is int and dimension > 0 and type(rows) in (tuple, list), "AFFINE_PROOF_DIMENSION")
        require(type(cert) is dict and cert.keys() in ({"point"}, {"multipliers"}), "AFFINE_PROOF_CERTIFICATE")
        data = []
        row_bytes = 0
        for row in rows:
            require(type(row) in (tuple, list) and len(row) == 2, "AFFINE_PROOF_ROW")
            a, b = row
            row_source = "⟨" + _numbers(a, budget) + "," + _rational(b, budget) + "⟩"
            if lines.remaining is not None:
                row_bytes += len(row_source.encode("utf-8")) + 1
                require(row_bytes <= lines.remaining, "KERNEL_SOURCE_BYTE_LIMIT")
            data.append(row_source)
        key, = cert
        is_point = key == "point"
        kind = "PointOK" if is_point else "DualOK"
        args = f"{hex(dimension)} rows{i}"
        valid = f"{kind} {args} witness{i}"
        conclusion = (f"Fits {args} (fun j => (entry witness{i} j : ℝ))" if is_point else
                      f"¬ ∃ x, Fits {args} x")
        theorem = "point_sound" if is_point else "dual_sound"
        lines.extend([f"def rows{i} : List Row := [" + ",".join(data) + "]",
                      f"def witness{i} : List ℚ := " + _numbers(cert[key], budget),
                      f"theorem valid{i} : {valid} := " + kernel_decision(valid, "AFFINE_CERTIFICATE_REJECTED"),
                      f"theorem conclusion{i} : {conclusion} := {theorem} valid{i}",
                      f"#print axioms valid{i}", f"#print axioms conclusion{i}"])
        audits.extend([f"{NAMESPACE}.valid{i}", f"{NAMESPACE}.conclusion{i}"])
    lines.append(f"end {NAMESPACE}")
    return lines.source(), audits


def prove_many(systems, installation, path, budget):
    """Prove every primal point or dual contradiction in one approved Lean invocation."""
    source, names = render(systems, budget)
    return check_owned_source(installation, [MODULE], METHODS, names, source, path, budget, helpers=[Path(__file__)])


def prove(rows, dimension, result, installation, path, budget):
    return prove_many([(rows, dimension, result)], installation, path, budget)
