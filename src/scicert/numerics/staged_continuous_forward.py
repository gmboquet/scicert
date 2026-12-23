"""Exact continuous stage transitions and bounded reductions on an affine age cell."""

from dataclasses import dataclass
from fractions import Fraction
import re

from ..core.errors import require
from ..core.measures import unit
from ..core.scientific_objects import TIME_DIMENSION
from ..core.types import unit_type
from . import continuous_forward as single


FORMAT = "scicert-staged-continuous-affine-dynamics/1"
AFFINE_FORCING_FORMAT = "scicert-staged-continuous-affine-dynamics/2"
COUPLED_FORMAT = "scicert-staged-continuous-affine-dynamics/3"
METHOD = "shared-affine-age-cells-with-centered-quadratic-and-forcing-remainders/v1"
_CODE = "STAGED_CONTINUOUS_FORWARD"
Q = Fraction


@dataclass(frozen=True)
class Stage:
    name: str
    start: Fraction
    end: Fraction
    states: dict


@dataclass(frozen=True)
class Trajectory:
    datum: str
    supports: dict
    stages: tuple[Stage, ...]


@dataclass(frozen=True)
class Probe:
    state: str
    age_constant: Fraction
    age_coefficients: tuple[Fraction, ...]
    calibration_constant: Fraction
    calibration_coefficients: tuple[Fraction, ...]
    structural_error: Fraction


@dataclass(frozen=True)
class Response:
    kind: tuple
    constant: Fraction
    coefficients: tuple[Fraction, ...]
    age: tuple[Fraction, Fraction]
    forcing_rate: tuple[Fraction, Fraction]
    quadratic_error: Fraction
    forcing_age_error: Fraction
    structural_error: Fraction


def _rate(raw, kind, axes, budget, *, affine):
    if not affine:
        return single._coefficient(raw, kind[1], 1, budget), (Q(0),) * len(axes)
    code = _CODE + "_FORCING_RATE"
    single._fields(raw, ("value", "dimension"), code)
    expected = tuple(d - t for d, t in zip(kind[1], TIME_DIMENSION.exponents, strict=True))
    require(unit_type(raw["dimension"]) == expected, code)
    return single._form(raw["value"], axes, budget)


def _feedback_rate(raw, forcing, target, boundary, budget):
    code = _CODE + "_FEEDBACK"
    require(type(raw) is dict and raw.keys() <= boundary.keys(), code)
    base, sensitivities = forcing
    slopes = list(sensitivities)
    for source, term in sorted(raw.items()):
        single._fields(term, ("value", "dimension"), code)
        kind, initial, coefficients = boundary[source]
        expected = tuple(v - t - u for v, t, u in zip(
            target[1], TIME_DIMENSION.exponents, kind[1], strict=True,
        ))
        require(unit_type(term["dimension"]) == expected, code, path=source)
        factor = single._number(term["value"], budget)
        base = budget.fraction(base + budget.fraction(factor * initial))
        slopes = [budget.fraction(current + budget.fraction(factor * coefficient))
                  for current, coefficient in zip(slopes, coefficients, strict=True)]
    return base, tuple(slopes)


def read_trajectory(raw, bounds, budget):
    """Propagate every incoming state across contiguous dimensioned stages."""
    code = _CODE + "_TRAJECTORY"
    single._fields(raw, ("format", "states", "supports", "time_unit", "time_datum", "start", "initial", "stages"), code)
    require(raw["format"] in (FORMAT, AFFINE_FORCING_FORMAT, COUPLED_FORMAT) and raw["time_unit"] == "s" and type(raw["time_datum"]) is str
            and re.fullmatch(r"sha256:[0-9a-f]{64}", raw["time_datum"]), _CODE + "_CLOCK")
    states, supports = raw["states"], raw["supports"]
    require(type(states) is dict and 1 <= len(states) <= 64 and all(map(single._label, states)), code)
    single._fields(supports, states, code)
    single._fields(raw["initial"], states, code)
    require(all(map(single._label, supports.values())), _CODE + "_SUPPORT")
    incoming = {}
    for name, chart in states.items():
        kind, scale, offset = unit(chart, budget)
        require(kind[0] == "difference" and scale == 1 and offset == 0, _CODE + "_STATE_UNIT", path=name)
        initial, coefficients = single._form(raw["initial"][name], bounds, budget)
        incoming[name] = kind, initial, coefficients
    stages = raw["stages"]
    require(type(stages) is list and stages, _CODE + "_STAGES")
    require(len(stages) <= 64, "RESOURCE_LIMIT", "Too many continuous trajectory stages")
    start = single._number(raw["start"], budget)
    admitted, names = [], set()
    coupled = raw["format"] == COUPLED_FORMAT
    for stage in stages:
        keys = ("id", "end", "rate", "curvature")
        single._fields(stage, (*keys, "feedback") if coupled else keys, _CODE + "_STAGES")
        name = stage["id"]
        require(single._label(name) and name not in names, _CODE + "_STAGE_ID")
        names.add(name)
        end = single._number(stage["end"], budget)
        require(start < end, _CODE + "_STAGE_DURATION", path=name)
        duration = budget.fraction(end - start)
        square = budget.fraction(duration**2)
        for role in ("rate", "curvature"):
            single._fields(stage[role], states, _CODE + "_STAGE_COEFFICIENTS")
        feedback = stage["feedback"] if coupled else {}
        require(type(feedback) is dict and feedback.keys() <= states.keys(), _CODE + "_FEEDBACK")
        coefficients, outgoing = {}, {}
        for state, (kind, initial, sensitivities) in incoming.items():
            forcing = _rate(stage["rate"][state], kind, bounds, budget, affine=raw["format"] != FORMAT)
            rate, rate_slopes = _feedback_rate(feedback.get(state, {}), forcing, kind, incoming, budget)
            curvature = single._coefficient(stage["curvature"][state], kind[1], 2, budget)
            coefficients[state] = kind, initial, sensitivities, (rate, rate_slopes), curvature
            final = budget.fraction(initial + budget.fraction(rate * duration) + budget.fraction(curvature * square))
            final_slopes = tuple(budget.fraction(s + budget.fraction(r * duration))
                                 for s, r in zip(sensitivities, rate_slopes, strict=True))
            outgoing[state] = kind, final, final_slopes
        incoming = outgoing
        admitted.append(Stage(name, start, end, coefficients))
        start = end
    return Trajectory(raw["time_datum"], dict(supports), tuple(admitted))


def read_probe(raw, trajectory, bounds, budget, *, target=False):
    code = _CODE + "_PROBE"
    names = ("state", "support", "time_datum", "age", "structural_error")
    single._fields(raw, names if target else (*names, "calibration"), code)
    state = raw["state"]
    require(single._label(state) and state in trajectory.supports and raw["support"] == trajectory.supports[state]
            and raw["time_datum"] == trajectory.datum, _CODE + "_PROBE_BINDING")
    age, slopes = single._form(raw["age"], bounds, budget)
    calibration, corrections = (Q(0), (Q(0),) * len(bounds)) if target else single._form(raw["calibration"], bounds, budget)
    structural = single._number(raw["structural_error"], budget)
    require(structural >= 0, _CODE + "_STRUCTURAL_ERROR")
    return Probe(state, age, slopes, calibration, corrections, structural)


def model_response(probe, stage, age, forcing_rate, budget):
    """Enclose variable forcing times variable elapsed age on one admitted cell."""
    lo, hi = age
    require(stage.start <= lo <= hi <= stage.end, _CODE + "_STAGE_SUPPORT")
    kind, initial, sensitivities, (rate, rate_slopes), curvature = stage.states[probe.state]
    rate_lo, rate_hi = forcing_rate
    require(rate_lo <= rate_hi, _CODE + "_FORCING_SUPPORT")
    rate_center = budget.fraction((rate_lo + rate_hi) / 2)
    time_center = budget.fraction((lo + hi) / 2 - stage.start)
    offset, slope, quadratic = single._trajectory_line(
        rate_center, curvature, lo, hi, stage.start, single.CENTERED_REDUCTION, budget,
    )
    elapsed = budget.fraction(probe.age_constant - stage.start)
    constant = budget.fraction(initial + offset + budget.fraction(slope * elapsed)
                               + budget.fraction(time_center * (rate - rate_center)) + probe.calibration_constant)
    coefficients = tuple(budget.fraction(incoming + budget.fraction(slope * time) + calibration
                                         + budget.fraction(time_center * rate_slope))
                         for incoming, time, calibration, rate_slope in zip(sensitivities, probe.age_coefficients,
                             probe.calibration_coefficients, rate_slopes, strict=True))
    interaction = budget.fraction(budget.fraction((rate_hi - rate_lo) / 2) * budget.fraction((hi - lo) / 2))
    return Response(kind, constant, coefficients, age, forcing_rate, quadratic, interaction, probe.structural_error)
