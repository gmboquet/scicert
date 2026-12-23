"""Partition independent revision and transfer cases for blinded comparisons.

Only commitments leave this module before development. The host supplies a
complete ancestry and similarity inventory, permissions and independent keys.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import hmac
from types import MappingProxyType

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..language.v1.edits import Program
from ..policy.trust_snapshot import TrustSnapshot
from .resources import Plan, address, identity, label

FAMILIES = ("scheduling", "archive")
ROLES = ("revision", "transfer", "target", "case")
GENERATIONS = ("unchanged", "E0", *(f"{arm}.{g}" for g in (1, 2)
                                   for arm in ("A", "B", "C", "permuted", "reset", "artifact")))
INTERFACES = ("common", "native")
ARMS = tuple(f"{mode}/{g}" for mode in INTERFACES for g in GENERATIONS)
SEEDS = tuple(range(10))


def _unique(items, predicate, *, empty=False):
    return (type(items) is tuple and (empty or bool(items))
            and all(map(predicate, items)) and len(set(items)) == len(items))


@dataclass(frozen=True)
class Unit:
    """Original, normalized identity, transitive ancestry and curator's similarity clusters."""

    family: str
    role: str
    block: str
    original: str
    normalized: str
    sources: tuple[str, ...]
    clusters: tuple[str, ...]
    ancestors: tuple[str, ...]
    permission: str
    exposure: str

    def __post_init__(self):
        require(self.family in FAMILIES and self.role in ROLES and address(self.block)
                and all(map(address, (self.original, self.normalized, self.permission)))
                and _unique(self.sources, address) and _unique(self.clusters, address)
                and _unique(self.ancestors, address, empty=True), "BLIND_INVENTORY")
        require(self.exposure in (("development", "fresh") if self.role == "revision" else ("fresh",)),
                "BLIND_EXPOSURE")

    @property
    def ancestry(self):
        return {self.original, self.normalized, *self.sources, *self.ancestors, *self.clusters}

    def record(self):
        return {**asdict(self), "sources": sorted(self.sources), "clusters": sorted(self.clusters),
                "ancestors": sorted(self.ancestors)}


@dataclass(frozen=True)
class Target:
    """A complete immutable clone image, excluding any assessment case or result."""

    solver: Program
    material: bytes
    access: str

    def __post_init__(self):
        require(type(self.solver) is Program and self.solver.role == "solver" and self.solver.source
                and type(self.material) is bytes and self.material and address(self.access), "BLIND_TARGET")

    @property
    def identity(self):
        return identity({"solver": self.solver.identity, "material": raw_digest(self.material),
                         "access": self.access})

    def clone(self):
        # No path, mutable cache, open file, inherited conversation or worker handle.
        source = self.solver
        return Target(Program("solver", source.source, source.dependencies, source.memory),
                      self.material, self.access)


def partition(inventory, targets, exposed):
    """Intersect in one pin space, including cross-kind aliases and transitive ancestors."""
    require(type(inventory) is tuple and all(type(u) is Unit for u in inventory)
            and _unique(exposed, address, empty=True), "BLIND_INVENTORY")
    require(type(targets) is dict and all(address(k) and type(v) is Target
            for k, v in targets.items()), "BLIND_TARGET")
    seen, groups, by_block, histories, cases, footprints = set(), {}, {}, set(), {}, set()
    prior = set(exposed)
    for u in inventory:
        require(u.original not in seen, "BLIND_DUPLICATE")
        seen.add(u.original)
        area = (u.family, u.role, u.block)
        histories.add((u.family, u.role))
        lineage = u.ancestry
        if u.role == "target":
            require(u.block in targets and u.block not in by_block, "BLIND_TARGET")
            image = targets[u.block]
            require(u.original == image.solver.identity and u.permission == image.access, "BLIND_TARGET")
            lineage.update((raw_digest(image.solver.source), raw_digest(image.material), image.identity))
            by_block[u.block] = u
        if u.role == "case":
            cases.setdefault(u.block, []).append(u)
        if u.role != "revision":
            require(prior.isdisjoint(lineage), "BLIND_EXPOSURE")
        for pin in lineage:
            require(groups.setdefault(pin, area) == area, "BLIND_SHARED_SOURCE")
        footprints.update(lineage | {u.permission})
    require(histories == {(f, r) for f in FAMILIES for r in ROLES}, "BLIND_SPLIT")
    require(by_block.keys() == targets.keys() == cases.keys(), "BLIND_SPLIT")
    for block, rows in cases.items():
        require(len(rows) == 4 and len({r.normalized for r in rows}) == 4
                and all(r.family == by_block[block].family for r in rows), "BLIND_CASES")
    counts = [sum(u.family == f for u in by_block.values()) for f in FAMILIES]
    require(0 < counts[0] == counts[1] <= 512, "BLIND_SAMPLE")
    return by_block, {b: tuple(sorted(rows, key=lambda u: u.original)) for b, rows in cases.items()}, footprints


@dataclass(frozen=True)
class People:
    custodian: str
    proposer: str
    operator: str
    scheduling: str
    archive: str
    conflicts: tuple[str, ...] = ()

    def keys(self, trust, now, max_age):
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "BLIND_TRUST")
        parties = (self.custodian, self.proposer, self.operator, self.scheduling, self.archive)
        issuers = trust.issuers
        require(_unique(parties, label) and _unique(self.conflicts, label, empty=True)
                and all(p in issuers for p in parties + self.conflicts), "BLIND_INDEPENDENCE")
        keys = [issuers[p]["public_key"] for p in parties]
        require(len(set(keys)) == len(keys) and set(keys).isdisjoint(
            issuers[p]["public_key"] for p in self.conflicts), "BLIND_INDEPENDENCE")
        blocked = trust.withdrawn | trust.advisories
        for name, key in zip(parties, keys):
            issuer = issuers[name]
            require(issuer["valid_from"] <= now <= issuer["valid_until"]
                    and blocked.isdisjoint((name, key, "issuer:" + name, "issuer-key:" + key)),
                    "BLIND_REVOKED")
        return dict(zip(parties, keys))


def opaque(secret, purpose, *parts):
    return "sha256:" + hmac.digest(secret, canonical([purpose, *parts]), "sha256").hex()


@dataclass(frozen=True)
class Assignment:
    ticket: str
    block: str
    arm: str
    seed: int
    stream: str

    @property
    def generation(self):
        return self.arm.split("/")[1]


class Frame:
    """Private assignment opening. Keep the secret and this object with the custodian."""

    def __init__(self, *, inventory, targets, exposed, people, trust, now, max_age, plan,
                 sampling, scoring, common, native, initial, selection, key, key_reference):
        require(type(key) is bytes and len(key) == 32 and address(key_reference), "BLIND_KEY")
        require(type(people) is People and type(plan) is Plan and plan.arms == ARMS
                and plan.seeds == SEEDS and (plan.transitions, plan.rounds, plan.slots) == (1, 1, 4),
                "BLIND_PLAN")
        require(type(scoring) is dict and scoring.keys() == set(FAMILIES)
                and type(native) is dict and native.keys() == set(GENERATIONS)
                and all(map(address, [sampling, common, initial, selection,
                                      *scoring.values(), *native.values()])), "BLIND_POLICY")
        self.blocks, self.cases, self.basis = partition(inventory, targets, exposed)
        self.targets = dict(targets)
        require(set(plan.targets) == {t.solver.identity for t in targets.values()}, "BLIND_PLAN")
        self.people, self.plan, self.initial = people, plan, initial
        self.keys = people.keys(trust, now, max_age)
        self.common, self.native, self.scoring = common, dict(native), dict(scoring)
        self._key = key
        inventory_pin = identity(sorted(identity(u.record()) for u in inventory))
        self._registration = {
            "format": "scicert-blind-registration/1", "study": plan.study, "plan": plan.identity,
            "parties": self.keys, "roles": {**asdict(people), "conflicts": sorted(people.conflicts)},
            "initial": initial, "sampling": sampling, "selection": selection, "scoring": self.scoring,
            "common": common, "native": self.native, "inventory": inventory_pin,
            "exposure": identity(sorted(exposed)), "key_reference": key_reference,
            "key_commitment": raw_digest(key), "copies": len(ARMS) * len(SEEDS),
            "no_replacement": True, "blocks_per_family": len(targets) // 2,
            "sealed_blocks": [self._block_pin(b) for b in sorted(targets)],
        }
        self.seal = identity(self._registration)
        self.basis.update((self.seal, plan.study, plan.identity, sampling, common, initial, selection,
                           key_reference, *scoring.values(), *native.values()))
        for name in ("blocks", "cases", "targets", "scoring", "native", "keys"):
            setattr(self, name, MappingProxyType(getattr(self, name)))
        self.basis = frozenset(self.basis)
        self.check(trust, now, max_age)

    def order(self, block):
        require(block in self.blocks, "BLIND_TARGET")
        k = self._key
        cells = [Assignment(opaque(k, "edit", self.plan.study, block, arm, seed), block, arm, seed,
                            opaque(k, "stream", self.plan.study, block, seed))
                 for arm in ARMS for seed in SEEDS]
        return tuple(sorted(cells, key=lambda c: opaque(k, "permutation", c.ticket)))

    def _block_pin(self, block):
        return identity({"target": self.targets[block].identity,
                         "cases": [u.original for u in self.cases[block]],
                         "order": [identity(asdict(c)) for c in self.order(block)]})

    def check(self, trust, now, max_age, *, full=True):
        require(self.people.keys(trust, now, max_age) == self.keys
                and self.basis.isdisjoint(trust.withdrawn | trust.advisories), "BLIND_REVOKED")
        if full:
            require(identity(self._registration) == self.seal
                    and self._registration["sealed_blocks"] == [self._block_pin(b) for b in sorted(self.targets)],
                    "BLIND_SEAL")
        require(raw_digest(self._key)
                == self._registration["key_commitment"], "BLIND_SEAL")

    def commitment(self):
        return {"format": "scicert-blind-commitment/1", "study": self.plan.study,
                "registration": self.seal, "key": self._registration["key_commitment"],
                "reference": self._registration["key_reference"]}

    def case_ticket(self, cell, case):
        return opaque(self._key, "score", cell.ticket, case.original)
