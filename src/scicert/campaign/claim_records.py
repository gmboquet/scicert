"""Exact, versioned release records. Encoding a result grants no rights."""
from __future__ import annotations

from ..core.codec import ingress, raw_digest
from ..core.errors import require
from .resources import address, identity, label

CANDIDATE = "scicert-rsi-candidate/1"
FINDING = "scicert-rsi-finding/1"
CLAIMS = "scicert-rsi-claims/1"
SOURCES = ("RSI-CORE-FINDING", "EC-RSI-FINDING")
ROLES = ("source_tree", "package", "installed", "interpreter", "compiler", "backends",
         "proof_environment", "libraries", "catalog", "evaluation_contracts", "trust_policy")
KINDS = ("author_burden", "answer_quality", "bound_quality", "solver_transfer",
         "editor_improvement", "guidance", "model_validity", "deployment",
         "checkpoint_learning", "promotion", "assisted", "memory", "veto", "proof")
STATES = ("supported", "contradicted", "inconclusive", "outside_scope", "missing")
SCOPE = ("study", "program", "revision", "inputs", "population", "assumptions",
         "conditions", "budget", "parent", "successor", "evaluation", "intended_use")
BASE = {"source_tree", "package", "installed", "interpreter", "compiler", "trust_policy",
        "evaluation_contracts"}


def _fields(obj, names, code):
    require(type(obj) is dict and set(obj) == set(names), code)


def _text(x):
    return type(x) is str and x.strip() == x and 0 < len(x) <= 1024


def _list(items, predicate, *, allow_empty=False):
    return (type(items) is list and (allow_empty or bool(items))
            and all(predicate(x) for x in items) and len(items) == len(set(items)))


def candidate(artifacts):
    """Host-supplied original bytes or canonical closure manifests, never host paths."""
    _fields(artifacts, ROLES, "CLAIMS_BUILD")
    require(all(type(raw) is bytes and raw for raw in artifacts.values()), "CLAIMS_ORIGINAL")
    return {"format": CANDIDATE, "artifacts": {k: raw_digest(artifacts[k]) for k in ROLES}}


def read_candidate(value):
    doc = ingress(value)
    _fields(doc, ("format", "artifacts"), "CLAIMS_BUILD")
    _fields(doc["artifacts"], ROLES, "CLAIMS_BUILD")
    require(doc["format"] == CANDIDATE and all(map(address, doc["artifacts"].values())),
            "CLAIMS_BUILD")
    return doc


def _scope(scope):
    _fields(scope, {*SCOPE, "id", "kind", "domain", "claim", "dependencies"}, "CLAIMS_SCOPE")
    require(label(scope["id"]) and scope["kind"] in KINDS and _text(scope["claim"])
            and _text(scope["domain"]) and all(address(scope[k]) for k in SCOPE)
            and _list(scope["dependencies"], label)
            and BASE <= set(scope["dependencies"]) <= set(ROLES), "CLAIMS_SCOPE")
    if scope["kind"] in {"editor_improvement", "solver_transfer", "checkpoint_learning", "promotion"}:
        require(scope["parent"] != scope["successor"], "CLAIMS_NO_TRANSITION")


def decision(scope, *, disposition, evidence, limits, uncertainty, next_information):
    """Keep observations or a reason for absence. Never coerce missing into contradicted."""
    scope = ingress(scope)
    _scope(scope)
    evidence = ingress(evidence)
    require(disposition in STATES and _text(limits) and _text(uncertainty) and _text(next_information)
            and _list(evidence, address, allow_empty=disposition in {"missing", "outside_scope"}),
            "CLAIMS_DECISION")
    return {"scope": scope, "disposition": disposition, "evidence": evidence,
            "limits": limits, "uncertainty": uncertainty, "next_information": next_information}


def finding(build, source, signer, rows):
    build = read_candidate(build)
    rows = ingress(rows)
    require(source in SOURCES and label(signer) and type(rows) is list and rows, "CLAIMS_FINDING")
    seen = set()
    for row in rows:
        _fields(row, ("scope", "disposition", "evidence", "limits", "uncertainty", "next_information"),
                "CLAIMS_DECISION")
        decision(**row)
        key = row["scope"]["id"]
        require(key not in seen, "CLAIMS_DUPLICATE")
        seen.add(key)
    return {"format": FINDING, "candidate": identity(build), "source": source,
            "signer": signer, "decisions": rows}


def _index(build, findings):
    _fields(findings, SOURCES, "CLAIMS_REQUIRED_FINDINGS")
    index = {}
    for source in SOURCES:
        f = findings[source]
        _fields(f, ("format", "candidate", "source", "signer", "decisions"), "CLAIMS_FINDING")
        require(f == finding(build, source, f["signer"], f["decisions"]), "CLAIMS_MIXED_CANDIDATE")
        for row in f["decisions"]:
            key = row["scope"]["id"]
            require(key not in index, "CLAIMS_DUPLICATE")
            index[key] = (source, row)
    return index


def publication(build, findings, *, signer, advertised):
    """Produce the exact body to review. No signer or current evidence is inferred."""
    build = read_candidate(build)
    findings, advertised = ingress(findings), ingress(advertised)
    rows = _index(build, findings)
    require(label(signer) and type(advertised) is list, "CLAIMS_PUBLICATION")
    released, sites = set(), set()
    for ad in advertised:
        _fields(ad, ("location", "scope", "disposition", "limits", "uncertainty"), "CLAIMS_AD")
        _scope(ad["scope"])
        key = ad["scope"]["id"]
        require(_text(ad["location"]) and (key, ad["location"]) not in sites and key in rows,
                "CLAIMS_UNLISTED")
        sites.add((key, ad["location"]))
        row = rows[key][1]
        require(all(ad[k] == row[k] for k in ("scope", "disposition", "limits", "uncertainty")),
                "CLAIMS_WIDENED")
        if row["disposition"] == "supported":
            released.add(key)
    exclusions = [{"id": k, "source": s, "disposition": row["disposition"],
                   "reason": row["limits"] if row["disposition"] != "supported" else "unadvertised"}
                  for k, (s, row) in sorted(rows.items()) if k not in released]
    return {"format": CLAIMS, "candidate": identity(build), "signer": signer,
            "findings": findings, "advertised": advertised, "exclusions": exclusions}


def impact(previous, successor, findings, *, changes=()):
    """Identify direct causes. Even transferable dependencies need a fresh build binding."""
    old, new = read_candidate(previous), read_candidate(successor)
    rows = _index(old, ingress(findings))
    changed = {k for k in ROLES if old["artifacts"][k] != new["artifacts"][k]}
    obsolete = set(changes)
    require(all(map(address, obsolete)), "CLAIMS_REFERENCE")
    answer = []
    for name, (_, row) in sorted(rows.items()):
        s = row["scope"]
        deps = set(s["dependencies"])
        refs = {*(s[k] for k in SCOPE), *row["evidence"], *(old["artifacts"][k] for k in deps)}
        answer.append({"id": name, "affected_components": sorted(changed & deps),
                       "stale_references": sorted(obsolete & refs),
                       "requires_rebinding": old != new or bool(obsolete & refs)})
    return answer


def editor_support(report, domain, kind):
    """Private adapter for the full independent common-interface inference output."""
    from .editor_frame import FAMILIES
    require(kind in {"editor_improvement", "guidance"}
            and report["format"] == "scicert-editor-inference/1"
            and domain in (*FAMILIES, "both") and set(report["families"]) == set(FAMILIES),
            "CLAIMS_EDITOR_SCOPE")
    if report["costs_ok"] is not True or report["retained_transitions"] != [True, True]:
        return False
    for name in FAMILIES if domain == "both" else [domain]:
        f = report["families"][name]
        if f["eligible"] is not True or f["decision"][kind] is not True:
            return False
        contrasts = ["successive", "unchanged"]
        if kind == "guidance":
            contrasts += ["direction", "total", "permutation"]
        if not all(f["common"][f"{g}/{key}"]["passes"] is True for g in (1, 2) for key in contrasts):
            return False
    return True
