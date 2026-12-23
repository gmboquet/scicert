"""Exact manufactured equilibrium for fixed-section diffusion with uniform loading."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_column_iteration import Unavailable, _operator


@dataclass(frozen=True, slots=True)
class StationaryDiffusion:
    first: Q
    area: Q
    diffusivity: Q
    opening_total: Q
    lower_value: Q
    lower_gradient: Q
    curvature: Q
    request: dict

    def derivative(self, x):
        return self.lower_gradient + self.curvature * (x - self.first)

    def integral(self, lo, hi):
        a, b = lo - self.first, hi - self.first
        mean = (self.lower_value + self.lower_gradient * (a + b) / 2
                + self.curvature * (a * a + a * b + b * b) / 6)
        return self.area * (b - a) * mean

    def comparison(self, level, external, duration):
        """Evaluate the stencil against exact cell and face projections."""
        cells = level["cells"]
        amounts = [self.integral(read(c["start_m"]), read(c["end_m"])) for c in cells]
        if sum(amounts, Q(0)) != self.opening_total:
            raise Unavailable("OPEN_STATIONARY_QUADRATIC_PROJECTION")
        means = [value / read(cell["volume_m3"]) for value, cell in zip(amounts, cells, strict=True)]
        face_defects, cell_defects = [], [Q(0)] * len(cells)
        for face in level["shared_fluxes"]:
            i, j = face["cells"]
            weights = list(map(read, face["coefficients_si"]))
            numerical = weights[0] * means[i] + weights[1] * means[j]
            x = read(face["position_m"])
            analytic = -self.area * self.diffusivity * self.derivative(x)
            defect = numerical - analytic
            face_defects.append({"face": face["identity"], "position_m": face["position_m"],
                                 "orientation": "positive_physical_axis", "numerical_rate_si": wire(numerical),
                                 "analytic_rate_si": wire(analytic), "signed_rate_difference_si": wire(defect),
                                 "adjacent_balance_coefficients": [-1, 1]})
            cell_defects[i] -= defect
            cell_defects[j] += defect
        forcing, apply, _, _ = _operator(level, external, duration)
        action = apply(amounts)
        realized = [(amount + duration * force - lhs) / duration
                    for amount, force, lhs in zip(amounts, forcing, action, strict=True)]
        if realized != cell_defects or sum(cell_defects, Q(0)):
            raise Unavailable("OPEN_STATIONARY_QUADRATIC_STENCIL_CORRESPONDENCE")
        radius = duration * sum(map(abs, cell_defects), Q(0))
        comparison = {"reference": self.request["identity"], "mesh": level["identity"],
                      "cell_projection_si": list(map(wire, amounts)), "face_discrepancies": face_defects,
                      "cell_rate_discrepancies_si": list(map(wire, cell_defects)),
                      "summed_rate_discrepancy_si": "0/1", "spatial_radius_si": wire(radius),
                      "status": "EXACT_CONDITIONAL_MANUFACTURED_REFERENCE",
                      "physical_observation": "OPEN_INDEPENDENT_FIELD_REFERENCE"}
        return amounts, radius, {**comparison, "identity": digest(comparison)}


def derive(grid, outward, load, total):
    """Use opposed outward end traces and one reviewed total to pin the solution."""
    first, last = map(read, grid["physical_edges_m"])
    area, diffusivity = read(grid["section_m2"]), read(grid["diffusivity_m2_s"])
    if read(grid["velocity_m_s"]) != 0 or diffusivity <= 0:
        raise Unavailable("OPEN_STATIONARY_QUADRATIC_PURE_DIFFUSION")
    lower, upper = outward[-1], outward[1]
    length = last - first
    if length <= 0 or area <= 0 or area * length != read(grid["total_volume_m3"]):
        raise Unavailable("OPEN_STATIONARY_QUADRATIC_MEASURE")
    if lower + upper != load:
        raise Unavailable("OPEN_STATIONARY_QUADRATIC_FLUX_BALANCE")
    gradient = lower / (area * diffusivity)
    curvature = -load / (area * diffusivity * length)
    constant = total / (area * length) - gradient * length / 2 - curvature * length * length / 6
    critical = -gradient / curvature if curvature else None
    samples = [Q(0), length]
    if critical is not None and 0 < critical < length:
        samples.append(critical)
    minimum = min(constant + gradient * x + curvature * x * x / 2 for x in samples)
    if minimum < 0:
        raise Unavailable("REJECT_NEGATIVE_PROFILE")
    upper_gradient = gradient + curvature * length
    if -area * diffusivity * upper_gradient != upper:
        raise Unavailable("OPEN_STATIONARY_QUADRATIC_FLUX_BALANCE")
    gradient_limit, curvature_limit = (grid["regularity_si"][key] for key in ("gradient", "curvature"))
    if gradient_limit is not None and max(abs(gradient), abs(upper_gradient)) > read(gradient_limit):
        raise Unavailable("OPEN_INCONSISTENT_OPENING_GRADIENT")
    if curvature_limit is not None and abs(curvature) > read(curvature_limit):
        raise Unavailable("OPEN_INCONSISTENT_STATIONARY_CURVATURE")
    opening_time, closing_time = map(read, grid["time"]["seconds"])
    duration = closing_time - opening_time
    body = {"format": "scicert-column-stationary-diffusion/1", "law": grid["law"], "time": grid["time"],
            "physical_axis": grid["physical_axis"], "physical_span_m": [wire(first), wire(last)],
            "section_m2": wire(area), "diffusivity_m2_s": wire(diffusivity),
            "opening_total_si": wire(total), "net_uniform_volume_loading_si": wire(load),
            "duration_s": wire(duration), "integrated_loading_si": wire(load * duration),
            "integrated_total_outward_si": wire((lower + upper) * duration),
            "outward_si": {"lower": wire(lower), "upper": wire(upper)},
            "outward_normal_sign": {"lower": -1, "upper": 1},
            "polynomial_coefficients_si": [wire(constant), wire(gradient), wire(curvature / 2)],
            "curvature_si": wire(curvature), "minimum_concentration_si": wire(minimum),
            "orientation": "origin_at_lower_physical_edge", "time_derivative_si": "0/1",
            "premises": ["constant_section_diffusivity_and_uniform_volume_loading",
                         "constant_prescribed_end_fluxes_and_zero_lateral_flux",
                         "opening_concentration_is_the_derived_polynomial_profile"],
            "field_applicability": "OPEN", "execution_authorized": False}
    return StationaryDiffusion(first, area, diffusivity, total, constant, gradient, curvature,
                               {**body, "identity": digest(body)})
