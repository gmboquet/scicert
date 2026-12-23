"""Owned modules and report literals for piecewise-linear calibrated posterior certificates."""
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.numerics import closed_intervals
from . import joint_identification_native as joint


MOMENTS = "SciCert.UQ.AffinePolygonMoments"
BOUNDS = "SciCert.UQ.AffineRegionBounds"
FAN = "SciCert.UQ.AffineTriangleFan"
DENSITY = "SciCert.UQ.AffineTriangularDensity"
LIKELIHOOD = "SciCert.UQ.AffineLikelihoodIntegral"
EVENTS = "SciCert.UQ.AffineEventIntegral"
CURVE = "SciCert.UQ.ProxyCurveTransport"
INTEGRALS = "SciCert.UQ.CalibratedPolygonPosterior"
MEASURE = "SciCert.UQ.CalibratedPosteriorMeasure"

SENSORS = "SciCert.UQ.CalibratedPosteriorSensors"
MIXTURE = "SciCert.UQ.CalibratedPosteriorMixture"
MODULES = ("SciCert.Foundation.Mathlib.Analysis.Calculus.Deriv.Pi", "SciCert.FEM.SimplexIntegration",
           "SciCert.FEM.SimplexMoments", "SciCert.FEM.SimplexPolynomial", "SciCert.FEM.AffineCell",
           "SciCert.FEM.AffinePolynomial", "SciCert.FEM.AffinePiola", "SciCert.FEM.MeshPartition",
           MOMENTS, BOUNDS, FAN, DENSITY, LIKELIHOOD, EVENTS, CURVE, INTEGRALS, MEASURE, SENSORS, MIXTURE)
METHODS = (MOMENTS + ".lerp_eval", MOMENTS + ".crossing_boundary", MOMENTS + ".triangle_integral",
           BOUNDS + ".implies_sound", BOUNDS + ".bounds_sound", BOUNDS + ".nullDomain_sound", FAN + ".Region.integral_sound",
           FAN + ".Region.extent_ae",
           FAN + ".Region.area_sound", FAN + ".Region.null_of_nonpositive_area",
           INTEGRALS + ".Integrated.recorded_integral", DENSITY + ".pieces_envelope", DENSITY + ".joint_envelope",
           LIKELIHOOD + ".triangular_integral", LIKELIHOOD + ".triangular_evidence_enclosed",
           LIKELIHOOD + ".triangular_zero_component", LIKELIHOOD + ".zero_component_moment",
           EVENTS + ".band_integral", EVENTS + ".band_complement_integral", EVENTS + ".triangular_band_integral",
           EVENTS + ".adjusted_bands_enclose", EVENTS + ".triangular_event_enclosed",
           EVENTS + ".replayBands_enclosed",
           EVENTS + ".strict_integral", EVENTS + ".tie_integral",
           EVENTS + ".signed_integral",
           CURVE + ".local_error", INTEGRALS + ".PreparedCurve.radius_components", INTEGRALS + ".PreparedCurve.error_sound",
           INTEGRALS + ".PreparedCurve.nominal_branch_ae", INTEGRALS + ".PreparedCurve.cells_active_ae",
           INTEGRALS + ".PreparedCurve.cell_sound", INTEGRALS + ".partitionCalibration_responses",
           INTEGRALS + ".partitionCalibration_roster", INTEGRALS + ".preparedSensors_source",
           INTEGRALS + ".partitionCalibration_setIntegral", INTEGRALS + ".integrateLocal_replayTotals",
           INTEGRALS + ".integrateLocal_records",
           MEASURE + ".replayCalibratedRegion_enclosed", MEASURE + ".replayRegisteredReadings_enclosed",
           MEASURE + ".datedSeparation_sound", MEASURE + ".uniformPrior_univ", MEASURE + ".integrate_uniform_enclosed",
           SENSORS + ".original_fitted_readings", SENSORS + ".original_sensor_error")


def _q(value, budget):
    return feasibility._rational(closed_intervals.endpoint(value), budget)


def _band(pair, budget):
    lo, hi = closed_intervals.components([pair])[0]
    return f"({feasibility._rational(lo, budget)},{feasibility._rational(hi, budget)})"


def _optional(value, render):
    return "none" if value is None else f"some {render(value)}"


def _quoted_map(mapping, render):
    return joint._list(f"({joint._string(k)},{render(v)})" for k, v in sorted(mapping.items()))
