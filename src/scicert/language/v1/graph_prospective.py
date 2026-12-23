"""Bind an acquired reading to the opportunity frozen before it existed.

Only raw assessment readings with a declared measurement schedule may
arrive later. Both the blinded selection and final custody scope survive.
"""
from dataclasses import replace

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require

from . import compiler
from .assurance import _is_digest
from .investigation_access import InvestigationInputs, PRIVATE, _time


FORMAT = "scicert-prospective-release/1"


def _slots(item, stage):
    return {key for key, slot in item._slots.items()
            if slot["use"] == stage and slot["field"] == "asset"
            and item._measurements.get(key, {}).get("phase") == "assessment"}


def _blank(asset, clock):
    return (replace(asset, status="unknown", original=None, normalized=None, acquired_at=None,
                    received_at=None, available_at=None, version=None),
            replace(clock, receipt=None, published_at=None, delivered_at=None, version_at=None))


def pending_inventory(source, completed, *, dependencies=(), slots=None):
    """Reconstruct the earlier proposal for a retrospective fixture or an independent audit.

    A live custodian constructs InvestigationInputs with the pending rows
    directly. Reconstructing a proposal cannot backdate a registration.
    """
    require(type(completed) is InvestigationInputs, "PROSPECTIVE_TYPE")
    assets, timing = dict(completed._assets), dict(completed._timing)
    keys = set().union(*(_slots(completed, stage) for stage in PRIVATE))
    if slots is not None:
        selected = set(slots)
        require(selected <= keys, "PROSPECTIVE_SELECTION")
        keys = selected
    require(keys, "PROSPECTIVE_EMPTY")
    for key in keys:
        assets[key], timing[key] = _blank(assets[key], timing[key])
    item = InvestigationInputs(
        source, dependencies=dependencies, claim=completed._inventory.requirement(min(keys)).claim,
        proposer=completed._inventory._proposer, evaluator=completed._evaluator, assets=assets, timing=timing,
        cutoff=completed._cutoff, assessment_cutoff=completed._assessment_cutoff)
    require(item._compilation == completed._compilation, "PROSPECTIVE_SOURCE")
    return item


def waiting(item, stage):
    return {key for key in _slots(item, stage) if item._assets[key].status == "unknown"}


def _pinned(item):
    manifest = item.manifest()
    scope = decode(item._inventory._plan)
    require(scope["scope"] == compiler.digest(manifest)
            and scope["proposer"] == item._inventory._proposer and scope["evaluator"] == item._evaluator
            and manifest["graph"] == item._graph and manifest["compilation"] == item._compilation
            and manifest["cutoff"] == item._cutoff and manifest["assessment_cutoff"] == item._assessment_cutoff
            and manifest["archive"] is item._archive, "PROSPECTIVE_SCOPE")
    for key in item._slots:
        require(canonical(item._assets[key].body()) == canonical(item._inventory._assets[key].body())
                and manifest["originals"][key] == compiler.digest(item._assets[key].body())
                and manifest["clocks"][key] == item._timing[key].body(), "PROSPECTIVE_SUBSTITUTION")


def _validate(before, final, stage, selected, sealed, now):
    require(type(final) is InvestigationInputs and stage in PRIVATE and selected, "PROSPECTIVE_COMPLETION")
    require(_time(now) and _time(sealed) and before._cutoff <= sealed < now, "PROSPECTIVE_TIME")
    require(not before._archive and not final._archive and before.identity != final.identity
            and before._graph == final._graph and before._compilation == final._compilation
            and before._source_graph == final._source_graph and before._slots == final._slots
            and before._measurements == final._measurements and before._cutoff == final._cutoff
            and before._assessment_cutoff == final._assessment_cutoff
            and before._inventory._proposer == final._inventory._proposer
            and before._evaluator == final._evaluator, "PROSPECTIVE_SCOPE")
    _pinned(before)
    _pinned(final)
    arrivals = {}
    for key in sorted(before._slots):
        require(before._inventory.requirement(key) == final._inventory.requirement(key), "PROSPECTIVE_SCOPE")
        proposal = canonical([before._assets[key].body(), before._timing[key].body()])
        a, t = final._assets[key], final._timing[key]
        if key not in selected:
            require(proposal == canonical([a.body(), t.body()]), "PROSPECTIVE_SUBSTITUTION")
            continue
        require(canonical([r.body() for r in _blank(a, t)]) == proposal and a.status == "sealed" and not a.fixture
                and _is_digest(a.original) and _is_digest(a.normalized) and _is_digest(a.group)
                and _is_digest(a.location) and a.version and t.operation == "original"
                and not t.parents and not a.ancestors, "PROSPECTIVE_SELECTION")
        availability = final._availability[key]
        require(not availability.exclusions and availability.stages == {stage}
                and t.receipt == "authenticated" and _time(t.delivered_at)
                and sealed < t.event_at <= a.acquired_at <= a.received_at <= t.delivered_at
                and a.acquired_at <= a.available_at <= t.delivered_at
                and t.event_at <= t.version_at <= t.published_at <= t.delivered_at
                and t.delivered_at <= min(now, final._assessment_cutoff), "PROSPECTIVE_TIME")
        arrivals[key] = {"selection": final._inventory.selection(key), "delivered_at": t.delivered_at,
                         "clock": compiler.digest(t.body()), "opportunity": before._inventory.selection(key)}
    return arrivals


def release_statement(item, candidate, *, seal, stage, journal, completion, selected, now):
    """Create the exact subject the evaluator signs after acquisition."""
    original = item.release_statement(candidate, seal=seal, stage=stage, journal=journal)
    pending = waiting(item, stage).intersection(selected)
    if not pending:
        require(completion is None, "PROSPECTIVE_UNEXPECTED")
        return original
    base, subject = original
    arrivals = _validate(item, completion, stage, pending, base["sealed_at"], now)
    body = {**base, "format": FORMAT, "original_release": subject,
            "completion": completion.identity, "arrivals": arrivals}
    return body, raw_digest(canonical(body))


def verify_times(body, authorization, signatures, *, slots=()):
    """The origin, independent review and release must each follow delivery."""
    if body["format"] != FORMAT:
        return
    # Even an unchanged calibration permission names the completed plan.
    # Its signature must follow the last acquisition in that plan.
    latest = max(row["delivered_at"] for row in body["arrivals"].values())
    for key in set(slots).union(body["arrivals"]):
        proofs = signatures.get(key, {})
        for proof in (authorization, proofs.get("origin"), proofs.get("review")):
            require(type(proof) is dict and _time(proof.get("issued_at"))
                    and proof["issued_at"] >= latest, "PROSPECTIVE_STALE")


def realized(item, stage, selected):
    pins = set()
    for key in selected:
        require(key in _slots(item, stage), "PROSPECTIVE_SELECTION")
        asset = item._assets[key]
        pins.update(asset.lineage())
        if asset.location:
            pins.add(asset.location)
    return sorted(pins)
