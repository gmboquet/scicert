"""Lower source-declared chronology while leaving runtime custody to the evaluator."""

from collections import defaultdict

from scicert.campaign.scientific_provenance import CLOCKS, ClockWindow, Source
from scicert.core.errors import VerificationError

from .ast import LanguageError
from .scientific_support import budget, elements, fields, label, need


def _window(node):
    if node.kind == "name" and node["name"] == "null":
        return None
    limits = elements(node)
    need(len(limits) == 2, "CLOCK", "use a lower and upper UTC epoch second", node)
    low, high = (budget(value) for value in limits)
    need(low <= high, "CLOCK", "the earlier clock bound must precede the later bound", node)
    return ClockWindow(low, high)


def source_contract(props, role):
    spec = props["source"]
    # The earlier graph profile accepted nominal sources. Keep their status open.
    if spec.kind != "record_value":
        need("chronology" not in props, "CLOCK", "give a versioned source record before adding chronology", spec)
        return None
    src = fields(spec, {"kind", "original", "family", "version", "provider", "consumer"}, {"ancestors"})
    source = {key: label(value) for key, value in src.items() if key != "ancestors"}
    ancestors = tuple(sorted(label(item) for item in elements(src["ancestors"]))) if "ancestors" in src else ()
    clocks = fields(props["chronology"], set(), {*CLOCKS, "archive_proxy"}) if "chronology" in props else {}
    mapped = {key: _window(value) for key, value in clocks.items()}
    try:
        return Source(role=role, ancestors=ancestors, **source, **mapped)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_SOURCE", "invalid immutable source contract or acquisition ancestry", spec.span) from error


def known_roles(sources):
    """Group declared aliases across names, versions and normalized derivatives."""
    by_key = defaultdict(set)
    for name, source in sources.items():
        for key in source.lineage:
            by_key[key].add(name)
    found = {}
    for name in sources:
        if name in found:
            continue
        pending, visited, checked_keys = [name], set(), set()
        while pending:
            peer = pending.pop()
            if peer in visited:
                continue
            visited.add(peer)
            for key in sources[peer].lineage - checked_keys:
                checked_keys.add(key)
                pending.extend(by_key[key])
        roles = frozenset(sources[peer].role for peer in visited)
        found.update(dict.fromkeys(visited, roles))
    return found


def forecast_cutoff(node):
    if node.kind != "record_value":
        return None
    chosen = [entry["value"] for entry in node["members"] if entry["name"] == "cutoff_utc_s"]
    need(len(chosen) <= 1, "CLOCK", "select one UTC forecast cutoff", node)
    return budget(chosen[0]) if chosen else None
