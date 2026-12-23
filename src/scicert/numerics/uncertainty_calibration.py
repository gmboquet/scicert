"""Exact grouped split calibration for containment of interval observations."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil

from ..core.budget import Budget
from ..core.errors import require
from .rational import format_q

Interval = tuple[Q, Q]
_CODE = "GROUP_CALIBRATION"


@dataclass(frozen=True, slots=True)
class CalibrationTarget:
    """One repeated within-group slot and its positive physical scale in SI."""

    identity: str
    unit: str
    scale_si: Q


@dataclass(frozen=True, slots=True)
class CalibrationPair:
    identity: str
    prediction_si: Interval | None
    observation_si: Interval | None


@dataclass(frozen=True, slots=True)
class CalibrationBlock:
    identity: str
    scope: str
    procedure: str
    clock: str
    issued_at: Q
    support: Interval
    available_at: Q
    pairs_receipt: str
    pairs: tuple[CalibrationPair, ...]


@dataclass(frozen=True, slots=True)
class ValidatedCalibration:
    """Caller-verified holdout lineage, frozen rules and exact authorized operands.

    The caller binds rule, group and procedure identities to originals, checks
    that calibration and future groups were excluded from fit and selection,
    and warrants the support, availability and measurement correspondence.
    """

    receipt: str
    scope: str
    procedure: str
    clock: str
    frozen_at: Q
    cutoff: Q
    future_group: str
    future_issue: Q
    future_support: Interval
    alpha: Q
    targets: tuple[CalibrationTarget, ...]
    block_roster: tuple[str, ...]
    blocks: tuple[CalibrationBlock, ...]
    exchangeability_receipt: str | None = None


@dataclass(frozen=True, slots=True)
class ForecastPrediction:
    identity: str
    prediction_si: Interval | None


@dataclass(frozen=True, slots=True)
class ForecastGroup:
    identity: str
    scope: str
    procedure: str
    clock: str
    issued_at: Q
    support: Interval
    receipt: str
    predictions: tuple[ForecastPrediction, ...]


def _exact(value, budget):
    require(type(value) is Q, _CODE + "_EXACT")
    require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= budget.limits.input_integer_bits,
            "INTEGER_LIMIT")
    return budget.fraction(value)


def _interval(value, budget):
    require(type(value) is tuple and len(value) == 2, _CODE + "_INTERVAL")
    lower, upper = (_exact(edge, budget) for edge in value)
    require(lower <= upper, _CODE + "_INTERVAL")
    return lower, upper


def _score(prediction, observation, scale, budget):
    lower_gap = budget.fraction(prediction[0] - observation[0])
    upper_gap = budget.fraction(observation[1] - prediction[1])
    return budget.fraction(max(Q(0), lower_gap, upper_gap) / scale)


def interval_containment_score(prediction_si: Interval, observation_si: Interval, scale_si: Q,
                               *, budget: Budget | None = None) -> Q:
    """Return the least normalized symmetric widening enclosing every reading value."""
    budget = budget or Budget()
    scale = _exact(scale_si, budget)
    require(scale > 0, _CODE + "_SCALE")
    return _score(_interval(prediction_si, budget), _interval(observation_si, budget), scale, budget)


def block_calibration_rank(n: int, alpha: Q, *, budget: Budget | None = None) -> int:
    """Return the exact one-based cutoff rank, allowing the extra unbounded rank."""
    budget = budget or Budget()
    require(type(n) is int and 0 <= n <= budget.limits.objects, _CODE + "_BLOCK_COUNT")
    alpha = _exact(alpha, budget)
    require(0 < alpha < 1, _CODE + "_ALPHA")
    return ceil(budget.fraction((n + 1) * (1 - alpha)))


def _named(value, budget):
    require(type(value) is str and 0 < len(value) <= budget.limits.string_chars and value.strip() == value,
            _CODE + "_IDENTITY")
    return value


def _index(rows, row_type, budget, code):
    require(type(rows) is tuple and len(rows) <= budget.limits.objects, _CODE + code)
    budget.tick(len(rows))
    require(all(type(row) is row_type for row in rows), _CODE + code)
    indexed = {_named(row.identity, budget): row for row in rows}
    require(len(indexed) == len(rows), _CODE + code)
    return indexed


def _historical_block(block, statement, scales, budget):
    require((block.scope, block.procedure, block.clock) ==
            (statement.scope, statement.procedure, statement.clock), _CODE + "_SCOPE")
    start, stop = _interval(block.support, budget)
    issued, available = (_exact(value, budget) for value in (block.issued_at, block.available_at))
    require(issued <= start <= stop <= available and statement.frozen_at < available < statement.cutoff,
            _CODE + "_CHRONOLOGY")
    pairs = _index(block.pairs, CalibrationPair, budget, "_TARGET_ROSTER")
    require(pairs.keys() <= scales.keys(), _CODE + "_TARGET_ROSTER")
    scores = []
    for identity, pair in pairs.items():
        predicted, observed = (_interval(band, budget) if band is not None else None
                               for band in (pair.prediction_si, pair.observation_si))
        if predicted is not None and observed is not None:
            scores.append(_score(predicted, observed, scales[identity], budget))
    return max(scores) if len(scores) == len(scales) else None


def calibrate_group_enclosure(statement: ValidatedCalibration, future: ForecastGroup,
                              *, budget: Budget | None = None) -> dict:
    """Calibrate simultaneous group containment, preserving unsupported coverage as open."""
    budget = budget or Budget()
    require(type(statement) is ValidatedCalibration and type(future) is ForecastGroup, _CODE + "_STATEMENT")
    for identity in (statement.receipt, statement.scope, statement.procedure, statement.clock,
                     statement.future_group, future.receipt):
        _named(identity, budget)
    warrant = statement.exchangeability_receipt
    if warrant is not None:
        _named(warrant, budget)
        require(warrant != statement.receipt, _CODE + "_EXCHANGEABILITY_RECEIPT")
    require((future.identity, future.scope, future.procedure, future.clock) ==
            (statement.future_group, statement.scope, statement.procedure, statement.clock), _CODE + "_SCOPE")
    frozen, cutoff, issue = (_exact(value, budget) for value in
                             (statement.frozen_at, statement.cutoff, statement.future_issue))
    support = _interval(statement.future_support, budget)
    require(frozen <= cutoff <= issue <= support[0] and _exact(future.issued_at, budget) == issue
            and _interval(future.support, budget) == support, _CODE + "_CHRONOLOGY")
    targets = _index(statement.targets, CalibrationTarget, budget, "_TARGET_ROSTER")
    scales = {key: _exact(target.scale_si, budget) for key, target in targets.items()}
    require(scales and all(scale > 0 for scale in scales.values()), _CODE + "_SCALE")
    for target in targets.values():
        _named(target.unit, budget)
    require(type(statement.block_roster) is tuple and len(statement.block_roster) <= budget.limits.objects,
            _CODE + "_BLOCK_ROSTER")
    budget.tick(len(statement.block_roster))
    roster = {_named(name, budget) for name in statement.block_roster}
    require(len(roster) == len(statement.block_roster) and future.identity not in roster, _CODE + "_BLOCK_ROSTER")
    blocks = _index(statement.blocks, CalibrationBlock, budget, "_BLOCK_ROSTER")
    require(blocks.keys() <= roster, _CODE + "_BLOCK_ROSTER")
    receipts = {_named(block.pairs_receipt, budget) for block in blocks.values()}
    require(len(receipts) == len(blocks) and future.receipt not in receipts, _CODE + "_BLOCK_RECEIPTS")
    scores = {name: _historical_block(block, statement, scales, budget) for name, block in blocks.items()}
    missing_blocks = [name for name in statement.block_roster if scores.get(name) is None]
    predictions = _index(future.predictions, ForecastPrediction, budget, "_TARGET_ROSTER")
    require(predictions.keys() <= scales.keys(), _CODE + "_TARGET_ROSTER")
    bands = {key: _interval(row.prediction_si, budget) for key, row in predictions.items()
             if row.prediction_si is not None}
    n = len(roster)
    rank = block_calibration_rank(n, statement.alpha, budget=budget)
    coverage = {
        "scope": "one_new_group_marginal_simultaneous_measurement_containment",
        "within_group_dependence": "unrestricted",
        "between_group_assumption": "exchangeability_of_whole_group_scores",
        "exchangeability_receipt": warrant,
        "status": "OPEN_EXCHANGEABILITY" if warrant is None else "CONDITIONAL_ON_RECORDED_WARRANT",
        "lower_bound_if_exchangeable": None,
    }
    report = {
        "format": "scicert-group-interval-calibration/1", "statement_receipt": statement.receipt,
        "scope": statement.scope, "procedure": statement.procedure, "clock": statement.clock,
        "cutoff": format_q(cutoff), "forecast_issue": format_q(issue), "forecast_support": list(map(format_q, support)),
        "forecast_group": future.identity, "forecast_receipt": future.receipt,
        "alpha": format_q(statement.alpha), "registered_blocks": n, "complete_blocks": n - len(missing_blocks),
        "block_roster": list(statement.block_roster), "missing_blocks": missing_blocks,
        "missing_forecast_targets": [key for key in targets if key not in bands], "rank": rank,
        "target_scales": {key: {"unit": target.unit, "scale_si": format_q(scales[key])}
                          for key, target in targets.items()},
        "coverage": coverage, "normalized_radius": None, "predictive_enclosures_si": None,
    }
    if missing_blocks:
        return {**report, "status": "OPEN_INCOMPLETE_CALIBRATION_BLOCKS"}
    if rank > n:
        return {**report, "status": "OPEN_CALIBRATION_SIZE"}
    if len(bands) != len(targets):
        return {**report, "status": "OPEN_INCOMPLETE_FORECAST_GROUP"}
    budget.tick(n * n.bit_length())
    radius = sorted(scores.values())[rank - 1]
    enclosures = {}
    for key, (lower, upper) in bands.items():
        width = budget.fraction(radius * scales[key])
        enclosures[key] = {"base_si": [format_q(lower), format_q(upper)], "padding_si": format_q(width),
                           "enclosure_si": [format_q(budget.fraction(lower - width)),
                                            format_q(budget.fraction(upper + width))]}
    coverage["lower_bound_if_exchangeable"] = format_q(budget.fraction(Q(rank, n + 1)))
    return {**report, "status": "CONDITIONAL_GROUP_ENCLOSURE", "normalized_radius": format_q(radius),
            "predictive_enclosures_si": enclosures}
