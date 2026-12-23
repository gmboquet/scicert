"""Exact bounded linear 2D shallow-water witness with static bathymetry.

The well-balanced source discretization preserves a flat free surface at rest
when depth varies. This fully wet approximation excludes inundation and
earthquake forcing and does not certify an observed tsunami forecast.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q, rational


def _q(value: Any, budget: Budget) -> Fraction:
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _parse(request: Any, *, simulation: bool, budget: Budget):
    keys = {'format', 'gravity_m_s2', 'depth_m', 'wave_speed_m_s',
            'dx_m', 'dy_m', 'time_levels_s',
            'initial_state' if simulation else 'states'}
    name = ('scicert-variable-tsunami-2d-simulation/1' if simulation else
            'scicert-variable-tsunami-2d-request/1')
    require(type(request) is dict and set(request) == keys and request['format'] == name,
            'TSUNAMI_VAR_REQUEST_FIELDS')
    g, dx, dy = (_q(request[key], budget) for key in ('gravity_m_s2', 'dx_m', 'dy_m'))
    require(g > 0 and dx > 0 and dy > 0, 'TSUNAMI_VAR_PARAMETER_DOMAIN')
    raw_depth, raw_speed = request['depth_m'], request['wave_speed_m_s']
    require(type(raw_depth) is list and 2 <= len(raw_depth) <= 16 and
            type(raw_depth[0]) is list and 2 <= len(raw_depth[0]) <= 16 and
            type(raw_speed) is list and len(raw_speed) == len(raw_depth),
            'TSUNAMI_VAR_GRID_SHAPE')
    ny, nx = len(raw_depth), len(raw_depth[0])
    depth, speed = [], []
    for depth_row, speed_row in zip(raw_depth, raw_speed):
        require(type(depth_row) is list and type(speed_row) is list and
                len(depth_row) == len(speed_row) == nx, 'TSUNAMI_VAR_GRID_SHAPE')
        h_row, c_row = [], []
        for h_raw, c_raw in zip(depth_row, speed_row):
            h, c = _q(h_raw, budget), _q(c_raw, budget)
            require(h > 0 and c > 0, 'TSUNAMI_VAR_PARAMETER_DOMAIN')
            require(budget.fraction(c * c) == budget.fraction(g * h),
                    'TSUNAMI_VAR_WAVE_SPEED')
            h_row.append(h)
            c_row.append(c)
        depth.append(h_row)
        speed.append(c_row)
    raw_times = request['time_levels_s']
    require(type(raw_times) is list and 2 <= len(raw_times) <= 32 and
            ny * nx * len(raw_times) <= 8192, 'TSUNAMI_VAR_TIME_ROSTER')
    times = [_q(value, budget) for value in raw_times]
    require(times[0] >= 0 and all(b > a for a, b in zip(times, times[1:])),
            'TSUNAMI_VAR_TIME_ORDER')
    max_speed = max(c for row in speed for c in row)
    courants = []
    for a, b in zip(times, times[1:]):
        number = budget.fraction((b - a) * max_speed * (1 / dx + 1 / dy))
        require(number <= 1, 'TSUNAMI_VAR_CFL')
        courants.append(number)
    return g, dx, dy, depth, speed, times, courants


def _grid(raw, depth, budget):
    ny, nx = len(depth), len(depth[0])
    require(type(raw) is list and len(raw) == ny, 'TSUNAMI_VAR_STATE_SHAPE')
    result = []
    for j, raw_row in enumerate(raw):
        require(type(raw_row) is list and len(raw_row) == nx,
                'TSUNAMI_VAR_STATE_SHAPE')
        row = []
        for i, raw_state in enumerate(raw_row):
            require(type(raw_state) is list and len(raw_state) == 3,
                    'TSUNAMI_VAR_STATE_SHAPE')
            state = tuple(_q(value, budget) for value in raw_state)
            require(depth[j][i] + state[0] > 0, 'TSUNAMI_VAR_DRY_STATE')
            row.append(state)
        result.append(row)
    return result


def _x_faces(grid, depth, speed, g, budget):
    ny, nx = len(grid), len(grid[0])
    fluxes, face_depths = [], []
    for j in range(ny):
        row, depths = [], []
        for edge in range(nx + 1):
            if edge == 0:
                eta, qx, qy = grid[j][0]
                left, right = (eta, -qx, qy), grid[j][0]
                h_left = h_right = depth[j][0]
                c = speed[j][0]
            elif edge == nx:
                eta, qx, qy = grid[j][-1]
                left, right = grid[j][-1], (eta, -qx, qy)
                h_left = h_right = depth[j][-1]
                c = speed[j][-1]
            else:
                left, right = grid[j][edge - 1], grid[j][edge]
                h_left, h_right = depth[j][edge - 1], depth[j][edge]
                c = max(speed[j][edge - 1], speed[j][edge])
            eta0, qx0, qy0 = left
            eta1, qx1, qy1 = right
            row.append(tuple(budget.fraction(value) for value in (
                (qx0 + qx1 - c * (eta1 - eta0)) / 2,
                (g * h_left * eta0 + g * h_right * eta1 - c * (qx1 - qx0)) / 2,
                -c * (qy1 - qy0) / 2,
            )))
            depths.append(budget.fraction((h_left + h_right) / 2))
        fluxes.append(row)
        face_depths.append(depths)
    return fluxes, face_depths


def _y_faces(grid, depth, speed, g, budget):
    ny, nx = len(grid), len(grid[0])
    fluxes, face_depths = [], []
    for edge in range(ny + 1):
        row, depths = [], []
        for i in range(nx):
            if edge == 0:
                eta, qx, qy = grid[0][i]
                bottom, top = (eta, qx, -qy), grid[0][i]
                h_bottom = h_top = depth[0][i]
                c = speed[0][i]
            elif edge == ny:
                eta, qx, qy = grid[-1][i]
                bottom, top = grid[-1][i], (eta, qx, -qy)
                h_bottom = h_top = depth[-1][i]
                c = speed[-1][i]
            else:
                bottom, top = grid[edge - 1][i], grid[edge][i]
                h_bottom, h_top = depth[edge - 1][i], depth[edge][i]
                c = max(speed[edge - 1][i], speed[edge][i])
            eta0, qx0, qy0 = bottom
            eta1, qx1, qy1 = top
            row.append(tuple(budget.fraction(value) for value in (
                (qy0 + qy1 - c * (eta1 - eta0)) / 2,
                -c * (qx1 - qx0) / 2,
                (g * h_bottom * eta0 + g * h_top * eta1 - c * (qy1 - qy0)) / 2,
            )))
            depths.append(budget.fraction((h_bottom + h_top) / 2))
        fluxes.append(row)
        face_depths.append(depths)
    return fluxes, face_depths


def _advance(old, depth, speed, g, dx, dy, dt, budget):
    ny, nx = len(old), len(old[0])
    fx, hx = _x_faces(old, depth, speed, g, budget)
    fy, hy = _y_faces(old, depth, speed, g, budget)
    require(all(fx[j][edge][0] == 0 for j in range(ny) for edge in (0, nx)) and
            all(fy[edge][i][0] == 0 for i in range(nx) for edge in (0, ny)),
            'TSUNAMI_VAR_WALL_FLUX')
    new = []
    for j in range(ny):
        row = []
        for i in range(nx):
            eta = old[j][i][0]
            source_x = budget.fraction(g * eta * (hx[j][i + 1] - hx[j][i]) / dx)
            source_y = budget.fraction(g * eta * (hy[j + 1][i] - hy[j][i]) / dy)
            row.append(tuple(budget.fraction(
                old[j][i][component] - dt / dx *
                (fx[j][i + 1][component] - fx[j][i][component]) - dt / dy *
                (fy[j + 1][i][component] - fy[j][i][component]) +
                dt * (source_x if component == 1 else source_y if component == 2 else 0))
                for component in range(3)))
        new.append(row)
    return new


def _volume(grid, dx, dy, budget):
    return budget.fraction(dx * dy * sum(state[0] for row in grid for state in row))


def simulate_variable_tsunami_2d(request: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Produce a bounded exact-rational trajectory for the specified approximation."""
    budget = budget or Budget()
    g, dx, dy, depth, speed, times, courants = _parse(request, simulation=True, budget=budget)
    initial = _grid(request['initial_state'], depth, budget)
    levels = [initial]
    for a, b in zip(times, times[1:]):
        next_grid = _advance(levels[-1], depth, speed, g, dx, dy, b - a, budget)
        _grid([[list(map(format_q, state)) for state in row] for row in next_grid],
              depth, budget)
        levels.append(next_grid)
    return {
        'format': 'scicert-variable-tsunami-2d-request/1',
        'gravity_m_s2': request['gravity_m_s2'],
        'depth_m': request['depth_m'],
        'wave_speed_m_s': request['wave_speed_m_s'],
        'dx_m': request['dx_m'], 'dy_m': request['dy_m'],
        'time_levels_s': request['time_levels_s'],
        'states': [[[list(map(format_q, state)) for state in row] for row in grid]
                   for grid in levels],
    }


def verify_variable_tsunami_2d(request: Any, *, budget: Budget | None = None) -> dict[str, Any]:
    """Recompute every variable-depth transition and volume invariant."""
    budget = budget or Budget()
    g, dx, dy, depth, speed, times, courants = _parse(request, simulation=False, budget=budget)
    raw_states = request['states']
    require(type(raw_states) is list and len(raw_states) == len(times),
            'TSUNAMI_VAR_TIME_ROSTER')
    levels = [_grid(grid, depth, budget) for grid in raw_states]
    masses = [_volume(grid, dx, dy, budget) for grid in levels]
    for step, (old, new) in enumerate(zip(levels, levels[1:])):
        expected = _advance(old, depth, speed, g, dx, dy, times[step + 1] - times[step], budget)
        require(new == expected, 'TSUNAMI_VAR_CELL_TRANSITION')
        require(masses[step + 1] == masses[step], 'TSUNAMI_VAR_MASS_BALANCE')
    return {
        'format': 'scicert-variable-tsunami-2d-host-review/1',
        'status': 'EXACT_VARIABLE_DEPTH_2D_TRANSITIONS_VERIFIED',
        'grid_cells': len(depth) * len(depth[0]), 'time_levels': len(times),
        'cell_transitions_checked': len(depth) * len(depth[0]) * (len(times) - 1),
        'max_courant': format_q(max(courants)),
        'initial_surface_volume_m3': format_q(masses[0]),
        'final_surface_volume_m3': format_q(masses[-1]),
        'max_mass_balance_defect_m3': '0/1',
        'checked_rational_peak_bits': budget.arithmetic_peak_bits,
        'verification_steps': budget.steps,
        'scope': 'Static variable-depth fully wet linearized Cartesian 2D shallow-water Rusanov scheme with well-balanced topographic source and reflecting walls; no earthquake source, inundation, observation validation or full SciCert certificate.',
        'full_scicert_certificate': False,
    }
