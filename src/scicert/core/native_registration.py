"""Closed registration for trusted, installed native node verifiers.

The deployment selects the code at build time. An incoming graph can only
name a profile. It cannot import a module or provide verification logic.
"""
from dataclasses import dataclass
from types import MappingProxyType
from typing import Callable

from .errors import require
from .identity import build_identity
from .proof_environment import HASH


@dataclass(frozen=True)
class Family:
    name: str
    capacities: dict
    source_limits: dict
    relations: dict
    dedicated: dict
    admit: Callable
    continuation: Callable
    prepare: Callable
    replay: Callable
    composed: Callable
    links: Callable


def register(families, *, base, limits, relations, source_limits, capacity, maximum_bytes):
    """Join only disjoint, bounded profiles. Preserve all general contracts."""
    installed, reserved, names = {}, {}, set()
    capacities = dict(limits)
    sizes = dict(source_limits)
    edges = {name: (frozenset(left), frozenset(right)) for name, (left, right) in relations.items()}
    code = "NATIVE_GRAPH_INSTALLATION"
    for family in families:
        require(type(family) is Family and type(family.name) is str and family.name
                and family.name not in names and all(callable(f) for f in (
                    family.admit, family.continuation, family.prepare,
                    family.replay, family.composed, family.links)), code)
        names.add(family.name)
        profiles = set(family.capacities)
        require(profiles and not profiles.intersection(set(base) | installed.keys())
                and family.dedicated.keys() <= profiles and family.source_limits.keys() <= profiles
                and all(type(p) is str and p for p in profiles)
                and all(type(n) is int and 0 <= n <= capacity for n in family.capacities.values())
                and all(type(n) is int and 0 < n <= maximum_bytes for n in family.source_limits.values()), code)
        for profile, node in family.dedicated.items():
            require(type(node) is str and node and node not in reserved.values(), code)
            reserved[profile] = node
        for relation, (left, right) in family.relations.items():
            require(type(relation) is str and relation and relation not in edges
                    and left and right and left <= profiles and right <= profiles, code)
            edges[relation] = frozenset(left), frozenset(right)
        installed.update(dict.fromkeys(profiles, family))
        capacities.update(family.capacities)
        sizes.update(family.source_limits)
    return tuple(MappingProxyType(data) for data in (installed, reserved, capacities, sizes, edges))


def _pin(value):
    return type(value) is str and HASH.fullmatch(value) is not None


def measure():
    from scicert import _INITIAL_SCIENTIFIC_BUILD
    current = build_identity()
    require(current == _INITIAL_SCIENTIFIC_BUILD, "NATIVE_GRAPH_CHECKER_CHANGED")
    return current


def require_proof(node, receipt, checker):
    """Retain independent proof identity even on a resumed private node."""
    require(type(receipt) is dict and receipt.get("kernel_checked") is True
            and receipt.get("checker_build") == checker and _pin(checker)
            and receipt.get("proof_environment_sha256") == node["backend"]["environment_sha256"]
            and all(_pin(receipt.get(key)) for key in ("proof_source_sha256", "proof_object_sha256"))
            and receipt.get("host_fallback_used", False) is False
            and receipt.get("production_admitted", False) is False,
            "NATIVE_GRAPH_APPLICATION_PROOF", node["node_id"])


class Session:
    """One preauthorized graph. Keep state local to this replay."""

    def __init__(self, installed, authorize, graph_sha256, nodes):
        self._families = {}
        self._profiles = installed
        self._states = {}
        self._authorize = authorize
        self._graph = graph_sha256
        self._nodes = nodes
        for node in nodes.values():
            family = installed.get(node["profile"])
            if family is not None:
                self._families[family.name] = family
        if self._families:
            self._checker = measure()
            self._selection = authorize(graph_sha256, self._checker)
            require(_pin(self._selection), "NATIVE_GRAPH_SELECTION")

    @property
    def selection(self):
        return getattr(self, "_selection", None)

    def prepare(self, sources, claims, originals, budget):
        for name, family in self._families.items():
            selected = {k: row for k, row in self._nodes.items()
                        if self._profiles.get(row["profile"]) is family}
            def subset(store):
                return {k: store[k] for k in selected}
            self._states[name] = family.prepare(selected, subset(sources), subset(claims),
                                                subset(originals), budget)

    def replay(self, node, sources, claims, originals, installation, budget, results):
        family = self._profiles[node["profile"]]
        allowed = {node["node_id"]}
        pending = list(allowed)
        while pending:
            for edge in self._nodes[pending.pop()]["dependencies"]:
                target = edge["node_id"]
                if target not in allowed:
                    allowed.add(target)
                    pending.append(target)

        def subset(store):
            return {key: value for key, value in store.items() if key in allowed}

        return family.replay(self._states[family.name], node, subset(sources), subset(claims),
                             subset(originals), installation, budget, subset(results))

    def checked(self, node, receipt):
        family = self._profiles[node["profile"]]
        require_proof(node, receipt, self._checker)
        return family.composed(node, receipt)

    def finish(self):
        if not self._families:
            return {}
        require(measure() == self._checker and self._authorize(self._graph, self._checker) == self._selection,
                "NATIVE_GRAPH_SELECTION_CHANGED")
        links = {}
        for name, family in self._families.items():
            for key, values in family.links(self._states[name]).items():
                require(type(key) is str and key.endswith("_dependencies") and key not in links
                        and key not in {"resolved_fem_dependencies", "signed_fit_dependencies",
                                        "guarded_passage_dependencies", "guarded_observation_dependencies",
                                        "joint_chronology_forecast_dependencies"}
                        and type(values) is list and values, "NATIVE_GRAPH_APPLICATION_LINKS")
                links[key] = values
        return links
