"""Exact host witness for a bounded, linearized 2D shallow-water control.

This is a fully wet constant-depth numerical identity check, not a certificate
for varying bathymetry, coastal inundation, or an observed tsunami forecast.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


def _q(value: Any, budget: Budget) -> Fraction:
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _state(value: Any, budget: Budget) -> tuple[Fraction, Fraction, Fraction]:
    require(type(value) is list and len(value) == 3, 'TSUNAMI_STATE_SHAPE')
    return tuple(_q(part, budget) for part in value)


def _flux_x(left, right, c, c2, budget):
    e0, x0, y0 = left
    e1, x1, y1 = right
    return tuple(budget.fraction(value) for value in (
        (x0 + x1 - c * (e1 - e0)) / 2,
        (c2 * (e0 + e1) - c * (x1 - x0)) / 2,
        -c * (y1 - y0) / 2,
    ))


def _flux_y(bottom, top, c, c2, budget):
    e0, x0, y0 = bottom
    e1, x1, y1 = top
    return tuple(budget.fraction(value) for value in (
        (y0 + y1 - c * (e1 - e0)) / 2,
        -c * (x1 - x0) / 2,
        (c2 * (e0 + e1) - c * (y1 - y0)) / 2,
    ))


def _x_faces(grid, c, c2, budget):
    ny, nx = len(grid), len(grid[0])
    faces = []
    for j in range(ny):
        row = []
        for i in range(nx + 1):
            if i == 0:
                e, qx, qy = grid[j][0]
                left, right = (e, -qx, qy), grid[j][0]
            elif i == nx:
                e, qx, qy = grid[j][-1]
                left, right = grid[j][-1], (e, -qx, qy)
            else:
                left, right = grid[j][i - 1], grid[j][i]
            row.append(_flux_x(left, right, c, c2, budget))
        faces.append(row)
    return faces


def _y_faces(grid, c, c2, budget):
    ny, nx = len(grid), len(grid[0])
    faces = []
    for j in range(ny + 1):
        row = []
        for i in range(nx):
            if j == 0:
                e, qx, qy = grid[0][i]
                bottom, top = (e, qx, -qy), grid[0][i]
            elif j == ny:
                e, qx, qy = grid[-1][i]
                bottom, top = grid[-1][i], (e, qx, -qy)
            else:
                bottom, top = grid[j - 1][i], grid[j][i]
            row.append(_flux_y(bottom, top, c, c2, budget))
        faces.append(row)
    return faces


def verify_linear_tsunami_2d(request: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Recalculate every supplied Rusanov transition under reflecting walls.

    State order is [surface elevation m, x-discharge m²/s, y-discharge m²/s].
    Y rows increase in the positive y direction. All values are canonical
    rational strings. The verifier admits a limited scientific control only.
    """
    budget = budget or Budget()
    require(type(request) is dict and set(request) == {
        'format', 'gravity_m_s2', 'depth_m', 'wave_speed_m_s',
        'dx_m', 'dy_m', 'time_levels_s', 'states',
    } and request['format'] == 'scicert-linear-tsunami-2d-request/1',
            'TSUNAMI_REQUEST_FIELDS')
    g, depth, c, dx, dy = (_q(request[key], budget) for key in
                           ('gravity_m_s2', 'depth_m', 'wave_speed_m_s', 'dx_m', 'dy_m'))
    require(g > 0 and depth > 0 and c > 0 and dx > 0 and dy > 0,
            'TSUNAMI_PARAMETER_DOMAIN')
    require(c * c == g * depth, 'TSUNAMI_WAVE_SPEED')
    raw_times, raw_states = request['time_levels_s'], request['states']
    require(type(raw_times) is list and type(raw_states) is list and
            2 <= len(raw_times) == len(raw_states) <= 32, 'TSUNAMI_TIME_ROSTER')
    times = [_q(value, budget) for value in raw_times]
    require(times[0] >= 0 and all(b > a for a, b in zip(times, times[1:])),
            'TSUNAMI_TIME_ORDER')
    first = raw_states[0]
    require(type(first) is list and 2 <= len(first) <= 32 and
            type(first[0]) is list and 2 <= len(first[0]) <= 32,
            'TSUNAMI_GRID_SHAPE')
    ny, nx = len(first), len(first[0])
    require(nx * ny * len(times) <= 8192, 'TSUNAMI_WORK_LIMIT')
    levels = []
    for raw_grid in raw_states:
        require(type(raw_grid) is list and len(raw_grid) == ny,
                'TSUNAMI_GRID_SHAPE')
        grid = []
        for raw_row in raw_grid:
            require(type(raw_row) is list and len(raw_row) == nx,
                    'TSUNAMI_GRID_SHAPE')
            row = [_state(value, budget) for value in raw_row]
            require(all(depth + value[0] > 0 for value in row),
                    'TSUNAMI_DRY_STATE')
            grid.append(row)
        levels.append(grid)
    area = budget.fraction(dx * dy)
    masses = [budget.fraction(area * sum(state[0] for row in grid for state in row))
              for grid in levels]
    max_defect = Fraction(0)
    max_courant = Fraction(0)
    c2 = budget.fraction(c * c)
    for step, (old, new) in enumerate(zip(levels, levels[1:])):
        dt = budget.fraction(times[step + 1] - times[step])
        courant = budget.fraction(dt * c * (1 / dx + 1 / dy))
        require(courant <= 1, 'TSUNAMI_CFL')
        max_courant = max(max_courant, courant)
        fx, fy = _x_faces(old, c, c2, budget), _y_faces(old, c, c2, budget)
        require(all(fx[j][edge][0] == 0 for j in range(ny) for edge in (0, nx)) and
                all(fy[edge][i][0] == 0 for i in range(nx) for edge in (0, ny)),
                'TSUNAMI_WALL_FLUX')
        for j in range(ny):
            for i in range(nx):
                for component in range(3):
                    expected = budget.fraction(old[j][i][component] - dt / dx *
                                               (fx[j][i + 1][component] - fx[j][i][component]) -
                                               dt / dy * (fy[j + 1][i][component] - fy[j][i][component]))
                    require(new[j][i][component] == expected,
                            'TSUNAMI_CELL_TRANSITION')
        defect = budget.fraction(masses[step + 1] - masses[step])
        max_defect = max(max_defect, abs(defect))
        require(defect == 0, 'TSUNAMI_MASS_BALANCE')
    return {
        'format': 'scicert-linear-tsunami-2d-host-review/1',
        'status': 'EXACT_LINEARIZED_2D_TRANSITIONS_VERIFIED',
        'grid_cells': nx * ny, 'time_levels': len(times),
        'cell_transitions_checked': nx * ny * (len(times) - 1),
        'max_courant': format_q(max_courant),
        'initial_surface_volume_m3': format_q(masses[0]),
        'final_surface_volume_m3': format_q(masses[-1]),
        'max_mass_balance_defect_m3': format_q(max_defect),
        'checked_rational_peak_bits': budget.arithmetic_peak_bits,
        'verification_steps': budget.steps,
        'scope': 'Constant-depth fully wet linearized Cartesian 2D shallow-water Rusanov control with reflecting walls; no earthquake source, varying bathymetry, wetting/drying, observation validation or full SciCert certificate.',
        'full_scicert_certificate': False,
    }
