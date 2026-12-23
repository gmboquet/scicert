"""Mixed Poisson diffusion, two reservoirs and conditional loss coverage.

Run from the repository root with an installed SciCert Core. All quantities
are nondimensional. The readings are constructed, with no field inference.
"""
from fractions import Fraction as Q
from math import comb

from scicert.evidence.bounded_iid import CLAIM_FORMAT, FORMAT, verify_certificate
from scicert.numerics.dynamics_certificates import affine_taylor_enclosure
from scicert.numerics.equilibrated_flux_certificates import (
    QOI_KIND, TENSOR_FORMAT, verify_equilibrated_flux,
)
from scicert.numerics.fem_refinement import (
    FEM_REFINEMENT_FORMAT, midpoint_refinement, solve_p1_diffusion, verify_fem_refinement,
)
from scicert.numerics.mixed_square_reference import mixed_square_output_reference
from scicert.numerics.rational import format_q

NUMERICAL = Q(1, 100)
LIMIT = Q(1, 5)


def packet(refine=False):
    """Unit source. Zero value on the axes, zero flux on the other sides."""
    mesh = {
        "format": "scicert-fem-certificate/0.2", "dimension": 2,
        "vertices": [["0/1", "0/1"], ["1/1", "0/1"], ["0/1", "1/1"], ["1/1", "1/1"]],
        "elements": [[0, 1, 2], [1, 3, 2]], "shape_regularity": "2/1",
        "diffusion": [{"kind": "constant-symmetric-tensor/v1",
                       "tensor": [["1/1", "0/1"], ["0/1", "1/1"]]} for _ in range(2)],
        "boundaries": [{"vertices": edge, "kind": kind, "unit": [0] * 7}
                       for edge, kind in [([0, 1], "dirichlet/v1"), ([1, 3], "neumann/v1"),
                                          ([2, 3], "neumann/v1"), ([0, 2], "dirichlet/v1")]],
    }
    weights = [["1/1", "0/1"], ["0/1", "1/2"]]
    radius = Q(3, 8)
    if refine:
        child = midpoint_refinement(mesh)
        placement = verify_fem_refinement(
            {"format": FEM_REFINEMENT_FORMAT, "parent": mesh, "child": child})
        weights = [weights[row["parent_element"]] for row in placement["assignments"]]
        mesh, radius = child, Q(1, 4)
    loads = ["1/1"] * len(mesh["elements"])
    trial, fixed = solve_p1_diffusion(mesh, loads)
    return {
        "format": TENSOR_FORMAT, "mesh": mesh, "load": loads,
        "candidate_nodal_values": trial, "dirichlet_values": fixed,
        "flux": [{"offset": ["1/2", "1/2"], "scale": "-1/2"} for _ in loads],
        "energy_error_bound": format_q(radius),
        "qoi": {"kind": QOI_KIND, "offset": "0/1", "weights": weights,
                "dual_constant_bound": "4/5", "output_radius": format_q(Q(4, 5) * radius)},
    }


def diffusion():
    """Intersect three outer bounds on the same continuous output."""
    coarse, fine = [verify_equilibrated_flux(packet(refine)) for refine in (False, True)]
    spectral = mixed_square_output_reference((1, 1))["refinements"][-1]["output_enclosure"]
    lo = max(coarse.qoi.lower, fine.qoi.lower, Q(spectral["lower"]))
    hi = min(coarse.qoi.upper, fine.qoi.upper, Q(spectral["upper"]))
    if lo > hi:
        raise ValueError("Disjoint bounds for the same output. Check the model and discretization.")
    return coarse, fine, (lo, hi)


def downstream(forcing):
    """x' = q - x, y' = x - y. With zero initial state, y(1) is linear in q."""
    ends = []
    for q in forcing:
        step = affine_taylor_enclosure([[-1, 0], [1, -1]], [q, 0], [0, 0], 1, 12)
        ends.append(step["bounds"][1])
    return min(lo for lo, _ in ends), max(hi for _, hi in ends)


def assess(bounds, readings):
    """Fixed sample size and decision rule. No claim of independent sampling."""
    lo, hi = bounds
    if not 0 <= lo <= hi <= 1 or (hi - lo) > 2 * NUMERICAL:
        raise ValueError("Prediction outside support or numerical allowance exceeded")
    if len(readings) != 128 or any(type(r) not in (Q, int) or not 0 <= r <= 1 for r in readings):
        raise ValueError("Expected 128 bounded rational readings")
    claim = {"format": CLAIM_FORMAT, "count": 128, "target": "common-expectation/v1",
             "support": {"lower": "0/1", "upper": "1/1"}, "numerical_error": format_q(NUMERICAL),
             "sampling_radius": "1/8", "total_radius": "27/200", "risk": "1/20"}
    coverage = verify_certificate({"format": FORMAT, "claim": claim, "witness": {"degree": 6}})
    prediction = Q(lo + hi) / 2
    estimate = sum(abs(prediction - r) for r in readings) / len(readings)
    lower = max(Q(0), estimate - coverage.total_radius)
    upper = min(Q(1), estimate + coverage.total_radius)
    verdict = "SUPPORTED" if upper <= LIMIT else "REFUTED" if lower > LIMIT else "INCONCLUSIVE"
    return verdict, (lower, upper)


def dependence_check(bounds):
    """Exact noncoverage for independent binary readings vs one shared draw.

    P(reading = 1) = P(reading = 0) = 1/2. For every prediction in [0,1],
    expected absolute error is (prediction + (1 - prediction))/2 = 1/2.
    """
    def misses(ones):
        _, (lo, hi) = assess(bounds, [1] * ones + [0] * (128 - ones))
        return not lo <= Q(1, 2) <= hi

    independent = sum(comb(128, k) for k in range(129) if misses(k))
    copied = sum(misses(k) for k in (0, 128))
    return Q(independent, 2**128), Q(copied, 2)


def report():
    coarse, fine, forcing = diffusion()
    for mesh in (coarse, fine):
        print(f"{mesh.elements} triangles: squared majorant {mesh.energy_error_squared}, "
              f"output {mesh.qoi.center} +/- {mesh.qoi.radius}")
    bounds = downstream(forcing)
    print("Downstream at t=1 (rounded):", tuple(round(float(x), 6) for x in bounds))
    print("Constructed controls only. Conditional mean absolute loss (rounded):")
    for bias in (Q(0), Q(3, 20), Q(2, 5)):
        readings = [q + bias for q in (Q(1, 20), Q(1, 10))] * 64
        verdict, interval = assess(bounds, readings)
        print(f"shift {bias}: {verdict}", tuple(round(float(x), 6) for x in interval))
    independent, copied = dependence_check(bounds)
    print(f"Chance of missing the true mean: independent {float(independent):.6%}, "
          f"one copied reading {float(copied):.0%}")


if __name__ == "__main__":
    report()
