"""Deterministic dependency waves for already scoped scientific computations."""

from graphlib import TopologicalSorter


def dependency_waves(edges):
    """Return complete acyclic ready waves in the caller's declared order."""
    order = {name: index for index, name in enumerate(edges)}
    graph = TopologicalSorter(edges)
    graph.prepare()
    waves = []
    while graph.is_active():
        wave = tuple(sorted(graph.get_ready(), key=order.__getitem__))
        waves.append(wave)
        graph.done(*wave)
    return tuple(waves)


def canonical_waves(edges):
    """Location-independent wire order for graphs keyed by semantic identities."""
    return [list(wave) for wave in dependency_waves(dict(sorted(edges.items())))]
