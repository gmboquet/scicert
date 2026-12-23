"""Compose exact, scoped scientific obligations from independently replayed children."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Mapping

from ..core.codec import canonical, raw_digest
from ..core.errors import require


@dataclass(frozen=True)
class ClaimSpec:
    name: str
    authority: str
    scope_sha256: str
    proposition_sha256: str
    assumptions_sha256: str
    needs: tuple[str, ...]


@dataclass(frozen=True)
class ClaimDisposition:
    authority: str
    scope_sha256: str
    proposition_sha256: str
    assumptions_sha256: str
    result: str
    open_obligations: tuple[str, ...]


def review_claim_chain(
    specifications: tuple[ClaimSpec, ...],
    selection: Mapping[str, str],
    originals: Mapping[str, bytes],
    reviewers: Mapping[str, Callable[[ClaimSpec, bytes, Mapping[str, dict]], ClaimDisposition]],
    roots: tuple[str, ...],
) -> dict:
    """Use the fixed topological claim roster and an independently approved selection.

    Each reviewer reconstructs its adopted subject from the original bytes,
    checks the selected authority and returns the normalized scope and premise
    identities. A submitted result string is not an input to this function.
    """
    names = {spec.name for spec in specifications}
    require(len(names) == len(specifications) and bool(roots)
            and len(roots) == len(set(roots)) and set(roots) <= names
            and selection.keys() <= names, "CLAIM_CHAIN_ROSTER")
    rows = {}
    for spec in specifications:
        require(len(set(spec.needs)) == len(spec.needs)
                and all(parent in rows for parent in spec.needs), "CLAIM_CHAIN_DEPENDENCY")
        parents = {name: rows[name] for name in spec.needs}
        raw = originals.get(selection.get(spec.name))
        if raw is not None:
            require(type(raw) is bytes and raw_digest(raw) == selection[spec.name], "CLAIM_CHAIN_ORIGINAL")
        children = [parents[parent]["receipt_sha256"] for parent in spec.needs]
        blocked = tuple(parent for parent in spec.needs if parents[parent]["result"] != "ESTABLISHED")
        if blocked or raw is None or spec.authority not in reviewers:
            result = "OPEN"
            outstanding = blocked + (() if raw is not None else ("ORIGINAL_UNAVAILABLE",)) + (
                () if spec.authority in reviewers else ("AUTHORITY_REVIEWER_UNAVAILABLE",)
            )
        else:
            disposition = reviewers[spec.authority](spec, raw, parents)
            require(
                (disposition.authority, disposition.scope_sha256, disposition.proposition_sha256,
                 disposition.assumptions_sha256) ==
                (spec.authority, spec.scope_sha256, spec.proposition_sha256, spec.assumptions_sha256),
                "CLAIM_CHAIN_SUBJECT_MISMATCH",
            )
            result = disposition.result
            outstanding = disposition.open_obligations
            require(result in {"OPEN", "REJECTED", "ESTABLISHED"}
                    and (result != "ESTABLISHED" or not outstanding), "CLAIM_CHAIN_RESULT")
        row = {
            "name": spec.name, "authority": spec.authority, "scope_sha256": spec.scope_sha256,
            "proposition_sha256": spec.proposition_sha256, "assumptions_sha256": spec.assumptions_sha256,
            "selected_original_sha256": selection.get(spec.name), "parent_receipts": children,
            "result": result, "open_obligations": list(outstanding),
        }
        rows[spec.name] = {**row, "receipt_sha256": raw_digest(canonical(row))}
    return {"schema": "scicert/claim-chain/1", "roots": {r: rows[r]["result"] for r in roots}, "claims": rows}
