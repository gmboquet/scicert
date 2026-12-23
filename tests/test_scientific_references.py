"""Small, independently checkable cases for extracted scientific methods."""
from fractions import Fraction as Q
from itertools import product

import pytest

from scicert.core.errors import VerificationError
from scicert.numerics.dynamics_certificates import affine_taylor_enclosure
from scicert.numerics.fem_refinement import (
    FEM_REFINEMENT_FORMAT, midpoint_refinement, solve_p1_diffusion, verify_fem_refinement,
)
from scicert.numerics.mixed_square_reference import mixed_square_output_reference
from scicert.numerics.observation_support import (
    fitted_mae_support, integrate_linear_profile, linear_trend_weights,
)
from scicert.numerics.paired_absolute_losses import shared_offset_mae_band


def test_refine_shared_edge_and_interpolate_diffusion():
    parent = {
        "format": "scicert-fem-certificate/0.2", "dimension": 2,
        "vertices": [["0/1", "0/1"], ["1/1", "0/1"], ["0/1", "1/1"], ["1/1", "1/1"]],
        "elements": [[0, 1, 2], [1, 3, 2]], "shape_regularity": "2/1",
        "diffusion": [{
            "kind": "affine-positive-scalar/v1", "coercivity_lower": "1/1", "coercivity_upper": "3/1",
            "vertices": [{"vertex": i, "value": f"{i+1}/1"} for i in range(3)],
        }, "4/1"],
        "boundaries": [{"vertices": list(edge), "kind": kind, "unit": [0] * 7}
                       for edge, kind in [((0, 1), "dirichlet/v1"), ((1, 3), "neumann/v1"),
                                          ((2, 3), "neumann/v1"), ((0, 2), "neumann/v1")]],
    }
    child = midpoint_refinement(parent)
    assert (len(child["vertices"]), len(child["elements"]), len(child["boundaries"])) == (9, 8, 8)
    assert child["diffusion"][3]["vertices"][1]["value"] == "5/2"
    assert child["diffusion"][4:] == ["4/1"] * 4
    result = verify_fem_refinement({"format": FEM_REFINEMENT_FORMAT, "parent": parent, "child": child})
    assert result["total_parent_measure"] == result["total_child_measure"] == "1/1"
    child["boundaries"][0]["unit"][0] = 1
    assert parent["boundaries"][0]["unit"][0] == child["boundaries"][1]["unit"][0] == 0


def test_profile_clips_each_segment_and_respects_coordinates():
    triangle = [(0, 0), (1, 2), (2, 0)]
    assert integrate_linear_profile(triangle, Q(1, 2), Q(3, 2)) == Q(3, 2)
    with pytest.raises(VerificationError, match="PROFILE_SUPPORT"):
        integrate_linear_profile(triangle, -1, 2)
    with pytest.raises(VerificationError, match="PROFILE_ORDER"):
        integrate_linear_profile([(0, 1), (1, 2), (1, 3)], 0, 1)


def test_fit_weights_preserve_an_affine_signal_on_uneven_times():
    times = [0, 2, 5]
    for t, row in zip([1, 7], linear_trend_weights(times, [1, 7]), strict=True):
        assert sum(row) == 1
        assert sum(w * (4 - 3*x) for w, x in zip(row, times)) == 4 - 3*t
    with pytest.raises(VerificationError, match="TREND_DESIGN"):
        linear_trend_weights([1, 1], [3])


def test_fitted_errors_keep_shared_training_uncertainty():
    # The same training error shifts both forecasts. Their signs are opposite.
    interval, witness = fitted_mae_support([2, -2], [[1], [1]], [1], [0, 0], 0)
    assert interval == (2, 2) and witness == ((0,), (1, -1))
    outer, witness = fitted_mae_support([0, -2], [[1], [1]], [1], [0, 0], 0)
    assert outer == (Q(1, 2), 2) and witness is None
    with pytest.raises(VerificationError, match="MAE_SUPPORT_SHAPE"):
        fitted_mae_support([1], [[1, 1]], [0], [0], 0)


def test_common_offset_bounds_match_exhaustive_breakpoints():
    for values in product([-1, 0, 1], repeat=3):
        r = Q(1, 2)
        shifts = [Q(i, 2) for i in range(-2, 3)]
        losses = [sum(abs(x - s + e) for x, e in zip(values, local)) / 3
                  for s in shifts for local in product([-r, 0, r], repeat=3)]
        assert shared_offset_mae_band(values, 1, r) == (min(losses), max(losses))
    with pytest.raises(VerificationError, match="SHARED_OFFSET_MAE_DOMAIN"):
        shared_offset_mae_band([], 1, 0)


def test_square_reference_zero_forcing_refinement_and_sign():
    zero, positive, negative = [mixed_square_output_reference((v, 2*v))["refinements"]
                                for v in (0, Q(1, 3), Q(-1, 3))]
    assert all(row["output_enclosure"] == {"lower": "0/1", "upper": "0/1"} for row in zero)
    assert Q(positive[1]["omitted_output_radius"]) < Q(positive[0]["omitted_output_radius"])
    for a, b in zip(positive, negative, strict=True):
        lo, hi = a["output_enclosure"], b["output_enclosure"]
        assert Q(lo["lower"]) == -Q(hi["upper"])
        assert Q(lo["upper"]) == -Q(hi["lower"])
    with pytest.raises(VerificationError, match="MIXED_SQUARE_LOADS"):
        mixed_square_output_reference((1.0, 1))


def test_affine_bound_separates_defect_from_initial_and_forcing_errors():
    # x' = y, y' = 2 has an exact quadratic trajectory.
    inputs = ([[0, 1], [0, 0]], [0, 2], [3, -1], 2)
    result = affine_taylor_enclosure(*inputs, 2)
    assert result["center"] == (5, 3) and result["radius"] == result["defect"] == 0
    linear = affine_taylor_enclosure(*inputs, 1)
    assert linear["defect"] == 4
    assert all(lo <= x <= hi for (lo, hi), x in zip(linear["bounds"], (5, 3), strict=True))
    translated = affine_taylor_enclosure([[0]], [-2], [1], 3, 1,
                                        initial_radius=Q(1, 2), forcing_radius=Q(1, 3))
    assert translated["bounds"] == ((Q(-13, 2), Q(-7, 2)),)
    with pytest.raises(VerificationError, match="AFFINE_DOMAIN"):
        affine_taylor_enclosure(*inputs, 2, forcing_radius=-1)
    with pytest.raises(VerificationError, match="EXP_SERIES_TAIL"):
        affine_taylor_enclosure([[3]], [0], [1], 1, 1)


def test_p1_equation_includes_cell_measure_and_enforces_boundary_conditions():
    # Unit right triangle. Only vertex 2 is free. Its diagonal is 1/2
    # and its constant-load moment is 1/6, so the nodal value is 1/3.
    mesh = {
        "format": "scicert-fem-certificate/0.1", "dimension": 2,
        "vertices": [["0/1", "0/1"], ["1/1", "0/1"], ["0/1", "1/1"]],
        "elements": [[0, 1, 2]], "shape_regularity": "2/1", "diffusion": ["1/1"],
        "boundaries": [{"vertices": edge, "kind": kind, "unit": [0] * 7} for edge, kind in
                       [([0, 1], "dirichlet/v1"), ([1, 2], "neumann/v1"), ([0, 2], "neumann/v1")]],
    }
    trial, fixed = solve_p1_diffusion(mesh, ["1/1"])
    assert trial == ["0/1", "0/1", "1/3"]
    assert fixed == [{"vertex": i, "value": "0/1"} for i in (0, 1)]
    with pytest.raises(VerificationError, match="P1_CELL_LOADS"):
        solve_p1_diffusion(mesh, [])
    mesh["boundaries"][0]["kind"] = "neumann/v1"
    with pytest.raises(VerificationError, match="P1_DIRICHLET_REQUIRED"):
        solve_p1_diffusion(mesh, ["1/1"])
    for face in mesh["boundaries"]:
        face["kind"] = "dirichlet/v1"
    assert solve_p1_diffusion(mesh, ["1/1"])[0] == ["0/1"] * 3
