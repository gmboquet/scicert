"""Prospectively bounded paired effects with exact outward arithmetic.

Each item represents one independently warranted study unit. Time labels,
repeat fits and overlapping footprints within that unit do not become new
draws. This arithmetic is conditional on the externally adopted study
design, common support, and bounds on the possible paired responses.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt

from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..numerics.rational import format_q
from .resources import address

FORMAT = "scicert-bounded-paired-effect/1"


@dataclass(frozen=True)
class Unit:
    independent_unit: str
    weight: Q
    # Population bounds for this unit's paired effect, declared before enrollment.
    range: tuple[Q, Q]
    # The reported observation enclosure. None preserves a missing measurement.
    effect: tuple[Q, Q] | None


def _ordered(band, budget):
    require(type(band) is tuple and len(band) == 2 and all(type(q) is Q for q in band)
            and band[0] <= band[1], "PAIRED_EFFECT_BAND")
    return tuple(budget.fraction(q) for q in band)


def _exact(value):
    return type(value) is Q and max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096


def _dyadic_exponent(risk):
    # Smallest exponent with 2^(-k) <= risk.
    n, d = risk.as_integer_ratio()
    k = max(0, d.bit_length() - n.bit_length())
    return k + ((n << k) < d)


def _outward_square_root(square, bits):
    scale = 1 << bits
    numerator = square.numerator * scale**2
    denominator = square.denominator
    lower = isqrt(numerator // denominator)
    return Q(lower + (lower * lower * denominator < numerator), scale)


def _radius(squared_width, risk, bits, budget):
    exponent = _dyadic_exponent(risk)
    square = budget.fraction(Q(exponent, 2) * squared_width)
    return budget.fraction(_outward_square_root(square, bits)), exponent


def _wire(values):
    return [format_q(q) for q in values]


def _summary(registration, unit_table, estimate, confidence, **extras):
    result = {"format": FORMAT, **registration, "units": unit_table, "observed_effect": estimate,
              "confidence": confidence, "physical_improvement_established": False, "promotion_authorized": False,
              **extras}
    return {**result, "identity": digest(result)}


def paired_effect(units, *, design, independence, effect_margin, alpha, beta, power_gap,
                  maximum_observation_width, minimum_units, dyadic_bits=32, budget=None):
    """Calculate conservative simultaneous-family components under a selected independence warrant.

    Alpha is the entire two-sided allocation for this contrast. Beta and
    power_gap specify a separate prospective alternative at margin + gap.
    Costs, physical discrepancy, outcomes and harms can use their own
    predeclared favorable orientation, unit and decision margin. The
    caller selects and controls the family of hypothesis allocations.
    """
    require(address(design) and address(independence) and type(units) in (tuple, list) and 1 <= len(units) <= 4096
            and all(type(job) is Unit and address(job.independent_unit) for job in units)
            and len({job.independent_unit for job in units}) == len(units)
            and type(minimum_units) is int and 1 <= minimum_units <= 4096
            and type(dyadic_bits) is int and 8 <= dyadic_bits <= 96, "PAIRED_EFFECT_DESIGN")
    knobs = (effect_margin, alpha, beta, power_gap, maximum_observation_width)
    require(all(map(_exact, knobs)) and 0 < alpha < 1 and 0 < beta < 1
            and power_gap > 0 and maximum_observation_width >= 0, "PAIRED_EFFECT_DESIGN")
    registration = {"design": design, "independence_subject": independence, "unit_count": len(units),
                    "effect_margin": format_q(effect_margin), "alpha": format_q(alpha), "beta": format_q(beta),
                    "power_gap": format_q(power_gap), "minimum_units": minimum_units, "dyadic_bits": dyadic_bits,
                    "maximum_observation_width": format_q(maximum_observation_width),
                    "scope": "conditional_independent_bounded_scientific_units"}
    budget = Budget() if budget is None else budget
    table, missing, too_wide = [], [], []
    try:
        weight = declared_min = declared_max = effect_min = effect_max = width = Q(0)
        for row in units:
            w = row.weight
            require(_exact(w) and w > 0, "PAIRED_EFFECT_WEIGHT")
            lo, hi = _ordered(row.range, budget)
            weight = budget.fraction(weight + w)
            declared_min = budget.fraction(declared_min + w * lo)
            declared_max = budget.fraction(declared_max + w * hi)
            width = budget.fraction(width + (w * (hi - lo)) ** 2)
            if row.effect is None:
                missing.append(row.independent_unit)
                pair = lo, hi
            else:
                pair = _ordered(row.effect, budget)
                require(lo <= pair[0] <= pair[1] <= hi, "PAIRED_EFFECT_OBSERVATION")
                if pair[1] - pair[0] > maximum_observation_width:
                    too_wide.append(row.independent_unit)
            effect_min = budget.fraction(effect_min + w * pair[0])
            effect_max = budget.fraction(effect_max + w * pair[1])
            table.append({"unit": row.independent_unit, "weight": format_q(w), "range": _wire((lo, hi)),
                          "effect": None if row.effect is None else _wire(pair)})
        require(weight == 1, "PAIRED_EFFECT_WEIGHT")
        two_sided, exponent = _radius(width, alpha / 2, dyadic_bits, budget)
        power_radius, power_exponent = _radius(width, beta, dyadic_bits, budget)
        effect_interval = effect_min, effect_max
        mean_interval = (max(declared_min, effect_min - two_sided), min(declared_max, effect_max + two_sided))
        power = (len(units) >= minimum_units and effect_margin + power_gap <= declared_max
                 and power_gap > two_sided + power_radius + maximum_observation_width)
    except VerificationError as error:
        if error.code not in RESOURCE_CODES:
            raise
        return _summary(registration, [], None, None, disposition="INCONCLUSIVE_BUDGET", reason=error.code)
    if missing:
        disposition = "INCONCLUSIVE_MISSING_PAIR"
    elif too_wide:
        disposition = "INCONCLUSIVE_OBSERVATION_WIDTH"
    elif not power:
        disposition = "INCONCLUSIVE_PROSPECTIVE_POWER"
    elif mean_interval[0] > effect_margin:
        disposition = "CONDITIONAL_EXCEEDS_MARGIN"
    elif mean_interval[1] <= effect_margin:
        disposition = "CONDITIONAL_AT_OR_BELOW_MARGIN"
    else:
        disposition = "INCONCLUSIVE_MARGIN"
    return _summary(registration, table, _wire(effect_interval), _wire(mean_interval), disposition=disposition,
                    missing_units=missing, units_exceeding_measurement_budget=too_wide, squared_weighted_range=format_q(width), radius=format_q(two_sided),
                    tail_error_bound=format_q(Q(1, 1 << exponent)), prospective_power_supported=power,
                    prospective_lower_deviation_radius=format_q(power_radius),
                    prospective_tail_budget=format_q(Q(1, 1 << power_exponent)))
