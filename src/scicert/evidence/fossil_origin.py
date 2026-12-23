"""A fossil's source horizon can predate the deposit in which it was collected."""
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction

from scicert.core.errors import require
from . import joint_chronology as chronology

PROCESS = "scicert-shared-fossil-process/2"
ORIGIN_LAW = "independent-source-horizon-draw-per-sampling-opportunity/v1"


@dataclass(frozen=True)
class Regime:
    preservation: Fraction
    detection: Fraction
    sensitivity: Fraction
    false_positive: Fraction
    # One explicit distribution per registered physical sample unit in v2.
    # Earlier process records instead attach each unit to its single declared event.
    sources: dict | None

    def distribution(self, unit, sample):
        if self.sources is None:
            return ((sample["event"], Fraction(1)),)
        return self.sources[unit]

    def occurrence_probability(self, unit, sample, event_ages, climate):
        edges, occurrence = climate
        origin_probability = Fraction()
        for event, weight in self.distribution(unit, sample):
            age = event_ages[event]
            index = min(bisect_right(edges, age) - 1, len(occurrence) - 1)
            origin_probability += weight * occurrence[index]
        return origin_probability

    def detection_probability(self, unit, sample, event_ages, climate):
        visible = self.occurrence_probability(unit, sample, event_ages, climate) * self.preservation * self.detection
        return visible * self.sensitivity + (1 - visible) * self.false_positive


def parse_sources(declared, samples, events, probability):
    require(type(declared) is dict and set(declared) == set(samples), "FOSSIL_ORIGIN_UNIT_INVENTORY")
    result = {}
    for unit, weights in declared.items():
        require(type(weights) is dict and 1 <= len(weights) <= len(events) and set(weights) <= set(events),
                "FOSSIL_ORIGIN_EVENT_INVENTORY")
        terms = [(event, probability(weight)) for event, weight in weights.items()]
        require(all(weight > 0 for _, weight in terms) and sum(weight for _, weight in terms) == 1,
                "FOSSIL_ORIGIN_WEIGHTS")
        result[unit] = tuple(terms)
    return result


def possible_sources(samples, regimes):
    return {event for unit, sample in samples.items() for regime in regimes.values()
            for event, _ in regime.distribution(unit, sample)}


def source_chronology(samples, regimes, events, sections, cells):
    """Require the source to be contemporaneous or older everywhere on dated support."""
    required = possible_sources(samples, regimes)
    ages = {event: chronology._age(events[event], sections) for event in required}
    if not cells or not ages:
        return ages
    ys = [Fraction(vertex[1]) for cell in cells for vertex in cell["vertices"]]
    limits = (min(ys), max(ys))
    for unit, sample in samples.items():
        deposited = chronology._age(events[sample["event"]], sections)
        for regime in regimes.values():
            for event, _ in regime.distribution(unit, sample):
                source = ages[event]
                require(all(chronology._at_y(source, y) >= chronology._at_y(deposited, y) for y in limits),
                        "FOSSIL_ORIGIN_YOUNGER_THAN_DEPOSIT")
    return ages


def family_overlap(samples, regimes, events, chronology_inputs):
    """Track roles for acquisition families and every possible source and host horizon."""
    training_rows = {unit: sample for unit, sample in samples.items() if sample["role"] in ("fit", "tuned")}
    heldout_rows = {unit: sample for unit, sample in samples.items() if sample["role"] == "heldout"}

    def horizons(rows):
        names = {sample["event"] for sample in rows.values()} | possible_sources(rows, regimes)
        return {events[name]["family"] for name in names}

    training_inputs = set(chronology_inputs) | {sample["family"] for sample in training_rows.values()}
    heldout_inputs = {sample["family"] for sample in heldout_rows.values()}
    training_horizons = horizons(training_rows)
    shared_acquisitions = sorted(heldout_inputs & (training_inputs | training_horizons))
    shared_horizons = sorted(horizons(heldout_rows) & (training_inputs | training_horizons))
    return {"shared_fit_or_tuned_heldout_families": shared_acquisitions,
            "shared_fit_or_tuned_heldout_horizons": shared_horizons,
            "declared_heldout_families_disjoint": bool(heldout_rows) and not shared_acquisitions and not shared_horizons}
