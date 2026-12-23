"""Exact accounting units and rectangular, paired allocations for bounded search."""
from __future__ import annotations

from dataclasses import asdict, dataclass, fields
import re

from ..core.codec import canonical, raw_digest
from ..core.errors import require


def natural(value):
    return type(value) is int and 0 <= value < 2**60


def address(value):
    return type(value) is str and re.fullmatch("sha256:[0-9a-f]{64}", value) is not None


def label(value):
    return type(value) is str and re.fullmatch("[A-Za-z0-9._/-]{1,128}", value) is not None


def identity(row):
    return raw_digest(canonical(row))


@dataclass(frozen=True)
class Resources:
    input_tokens: int = 0
    generated_tokens: int = 0
    tool_calls: int = 0
    cpu_ms: int = 0
    accelerator_ms: int = 0
    evidence_reads: int = 0
    credits: int = 0

    def __post_init__(self):
        # Aggregates are derived in memory and can exceed a cap on overrun.
        # Only individual serialized caps and charges need bounded integers.
        require(all(type(v) is int and v >= 0 for v in asdict(self).values()), "RESOURCE_UNITS")

    def plus(self, other):
        return Resources(*(getattr(self, k) + getattr(other, k) for k in UNITS))

    def minus(self, other):
        return Resources(*(getattr(self, k) - getattr(other, k) for k in UNITS))

    def excess(self, cap):
        return [k for k in UNITS if getattr(self, k) > getattr(cap, k)]

    def full(self, cap):
        return [k for k in UNITS if getattr(cap, k) and getattr(self, k) >= getattr(cap, k)]


UNITS = tuple(field.name for field in fields(Resources))
ZERO = Resources()


@dataclass(frozen=True)
class Slot:
    arm: str
    target: str
    seed: int
    transition: int
    round: int
    index: int

    def __post_init__(self):
        require(label(self.arm) and address(self.target) and all(map(natural, (
            self.seed, self.transition, self.round, self.index,
        ))), "RESOURCE_SLOT")


@dataclass(frozen=True)
class Tool:
    name: str
    implementation: str
    price: int

    def __post_init__(self):
        require(label(self.name) and address(self.implementation) and natural(self.price), "RESOURCE_TOOL")


@dataclass(frozen=True)
class Plan:
    """One stage with identical opportunities, tool prices and caps in every arm."""

    study: str
    stage: str
    arms: tuple[str, ...]
    targets: tuple[str, ...]
    seeds: tuple[int, ...]
    transitions: int
    rounds: int
    slots: int
    compute_class: str
    tokenizer: str
    context_window: int
    tools: tuple[Tool, ...]
    evidence_price: int
    per_slot: Resources
    per_transition: Resources
    per_target: Resources
    per_arm: Resources

    def __post_init__(self):
        require(address(self.study) and label(self.stage) and label(self.compute_class)
                and address(self.tokenizer) and natural(self.context_window) and self.context_window > 0
                and natural(self.evidence_price), "RESOURCE_PLAN")
        for items, validator in ((self.arms, label), (self.targets, address), (self.seeds, natural)):
            require(type(items) is tuple and items and all(map(validator, items))
                    and len(set(items)) == len(items), "RESOURCE_POPULATION")
        require(all(natural(n) and n > 0 for n in (self.transitions, self.rounds, self.slots)),
                "RESOURCE_DIMENSIONS")
        require(type(self.tools) is tuple and all(type(tool) is Tool for tool in self.tools)
                and len({tool.name for tool in self.tools}) == len(self.tools), "RESOURCE_TOOLS")
        require(all(type(cap) is Resources and all(map(natural, asdict(cap).values())) for cap in (
            self.per_arm, self.per_target, self.per_transition, self.per_slot,
        )), "RESOURCE_CAP")
        require(self.per_slot != ZERO, "RESOURCE_EMPTY")

    @property
    def manifest(self):
        return {**asdict(self), "format": "scicert-resource-plan/1",
                "arms": list(self.arms), "targets": list(self.targets), "seeds": list(self.seeds),
                "tools": [asdict(tool) for tool in self.tools]}

    @property
    def identity(self):
        return identity(self.manifest)

    def population(self):
        for arm in self.arms:
            for target in self.targets:
                for seed in self.seeds:
                    for transition in range(self.transitions):
                        for round_index in range(self.rounds):
                            for index in range(self.slots):
                                yield Slot(arm, target, seed, transition, round_index, index)

    def require_tool(self, request, name, implementation):
        require(request.tool == name and any(
            (t.name, t.implementation) == (name, implementation) for t in self.tools
        ), "RESOURCE_TOOL_IDENTITY")

    def accounts(self, slot):
        require(type(slot) is Slot and slot.arm in self.arms and slot.target in self.targets
                and slot.seed in self.seeds and slot.transition < self.transitions
                and slot.round < self.rounds and slot.index < self.slots, "RESOURCE_OUTSIDE_PLAN")
        # Seeds consume a common target allocation. They are not independent blocks.
        return (
            (("arm", slot.arm), self.per_arm),
            (("target", slot.arm, slot.target), self.per_target),
            (("transition", slot.arm, slot.target, slot.transition), self.per_transition),
            (("slot", slot), self.per_slot),
        )


@dataclass(frozen=True)
class Dispatch:
    """Upper limits for one call, plus its irreversible input, tool and evidence charges."""

    slot: Slot
    attempt: str
    operation: str
    context: str
    compute_class: str
    input_tokens: int
    generated_tokens: int
    cpu_ms: int
    accelerator_ms: int
    tool: str | None = None
    evidence: tuple[str, ...] = ()

    def __post_init__(self):
        require(type(self.slot) is Slot and all(map(address, (self.attempt, self.operation, self.context)))
                and label(self.compute_class) and (self.tool is None or label(self.tool))
                and type(self.evidence) is tuple and len(self.evidence) <= 4096
                and all(map(address, self.evidence)), "RESOURCE_DISPATCH")
        require(all(map(natural, (self.input_tokens, self.generated_tokens, self.cpu_ms, self.accelerator_ms))),
                "RESOURCE_UNITS")

    def record(self):
        return {**asdict(self), "evidence": list(self.evidence)}

    @classmethod
    def from_record(cls, record):
        return cls(**{**record, "slot": Slot(**record["slot"]), "evidence": tuple(record["evidence"])})

    def ceiling(self, plan):
        require(self.compute_class == plan.compute_class, "RESOURCE_COMPUTE_CLASS")
        require(self.input_tokens + self.generated_tokens <= plan.context_window, "RESOURCE_CONTEXT")
        prices = {tool.name: tool.price for tool in plan.tools}
        require(self.tool is None or self.tool in prices, "RESOURCE_TOOL_DISABLED")
        counts = Resources(self.input_tokens, self.generated_tokens, int(self.tool is not None),
                           self.cpu_ms, self.accelerator_ms, len(self.evidence),
                           prices.get(self.tool, 0) + plan.evidence_price * len(self.evidence))
        require(natural(counts.credits), "RESOURCE_PRICE")
        require(counts != ZERO, "RESOURCE_EMPTY_DISPATCH")
        return counts


@dataclass(frozen=True)
class Usage:
    """Missing meters consume their full reservations, including after a lost worker."""

    generated_tokens: int | None = None
    cpu_ms: int | None = None
    accelerator_ms: int | None = None

    def __post_init__(self):
        require(all(v is None or natural(v) for v in asdict(self).values()), "RESOURCE_USAGE")

    def charged(self, hold):
        return Resources(**{**asdict(hold), **{k: v for k, v in asdict(self).items() if v is not None}})
