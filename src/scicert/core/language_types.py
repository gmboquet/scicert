"""Bounded scientific claim typing on the existing language-v1 ``Type``.

This module adds only target-indexed ``Proposition``, ``AssumptionSet``,
``ClaimTarget`` and authority-indexed ``Evidence`` forms.  It deliberately
reuses the existing nominal type representation and exact comparison; it is not
another value, effect, or scientific type system.

The rules here establish typing distinctions only.  They do not parse or prove
a proposition, establish that assumptions hold, execute evidence, provide a
Lean denotation, or confer empirical, physical, or qualification authority.
"""
from __future__ import annotations

import json
from importlib.resources import files

from scicert.language.v1.ast import LanguageError, Span
from scicert.language.v1.types import Type, same_type_arguments


FORMAL_AUTHORITY = "formal"
EXECUTION_AUTHORITY = "execution"
EMPIRICAL_AUTHORITY = "empirical"
_TYPE_CONTRACT = json.loads(
    files("scicert.spec").joinpath("scientific-language-types.json").read_bytes()
)
EVIDENCE_AUTHORITIES = frozenset(_TYPE_CONTRACT["evidence_authorities"])
MAX_CLAIM_TEXT_BYTES = _TYPE_CONTRACT["limits"]["claim_text_utf8_bytes"]
MAX_ASSUMPTIONS = _TYPE_CONTRACT["limits"]["assumption_entries"]


def _has_shape(value, name: str, size: int) -> bool:
    return (type(value) is Type and type(value.name) is str and value.name == name
            and type(value.args) is tuple and len(value.args) == size)


def _claim_text(value, field: str, span: Span) -> str:
    if type(value) is not str or not value:
        raise LanguageError("PROPOSITION_TEXT", f"{field} must be nonempty exact text", span)
    try:
        size = len(value.encode("utf-8"))
    except UnicodeError:
        raise LanguageError("PROPOSITION_TEXT", f"{field} must contain Unicode scalars", span) from None
    if size > MAX_CLAIM_TEXT_BYTES:
        raise LanguageError(
            "PROPOSITION_RESOURCE_LIMIT",
            f"{field} exceeds {MAX_CLAIM_TEXT_BYTES} UTF-8 bytes",
            span,
        )
    return value


def proposition_type(subject: str, target: str, span: Span = Span()) -> Type:
    """Return a proposition indexed by exact subject and independent target text.

    The text is an identity payload, not a candidate-computed truth value.  No
    mathematical equivalence or target correctness is inferred by construction.
    """
    return Type("Proposition", (
        _claim_text(subject, "proposition subject", span),
        _claim_text(target, "proposition target", span),
    ))


def _proposition(value, span: Span) -> Type:
    if not _has_shape(value, "Proposition", 2):
        raise LanguageError("PROPOSITION_TYPE", "expected Proposition<subject, target>", span)
    _claim_text(value.args[0], "proposition subject", span)
    _claim_text(value.args[1], "proposition target", span)
    return value


def _proposition_key(value: Type) -> str:
    return json.dumps(
        value.export(), ensure_ascii=False, sort_keys=True, separators=(",", ":"),
    )


def assumption_set_type(assumptions, span: Span = Span()) -> Type:
    """Return a canonical, order-independent set of exact proposition types."""
    if type(assumptions) not in (tuple, list):
        raise LanguageError("ASSUMPTION_SET_TYPE", "assumptions must be a tuple or list", span)
    if len(assumptions) > MAX_ASSUMPTIONS:
        raise LanguageError(
            "ASSUMPTION_SET_RESOURCE_LIMIT",
            f"assumption set exceeds {MAX_ASSUMPTIONS} entries",
            span,
        )
    unique = {}
    for assumption in assumptions:
        proposition = _proposition(assumption, span)
        unique[_proposition_key(proposition)] = proposition
    return Type("AssumptionSet", (tuple(unique[key] for key in sorted(unique)),))


def _assumption_set(value, span: Span) -> Type:
    if not _has_shape(value, "AssumptionSet", 1) or type(value.args[0]) is not tuple:
        raise LanguageError("ASSUMPTION_SET_TYPE", "expected AssumptionSet<propositions>", span)
    canonical = assumption_set_type(value.args[0], span)
    if not same_type_arguments(value, canonical):
        raise LanguageError(
            "ASSUMPTION_SET_CANONICAL",
            "assumption set must be deduplicated and canonically ordered",
            span,
        )
    return value


def claim_target_type(proposition: Type, assumptions: Type, span: Span = Span()) -> Type:
    """Bind one exact proposition to all and only its declared assumptions."""
    return Type("ClaimTarget", (
        _proposition(proposition, span),
        _assumption_set(assumptions, span),
    ))


def _claim_target(value, span: Span) -> Type:
    if not _has_shape(value, "ClaimTarget", 2):
        raise LanguageError(
            "CLAIM_TARGET_TYPE", "expected ClaimTarget<Proposition, AssumptionSet>", span,
        )
    _proposition(value.args[0], span)
    _assumption_set(value.args[1], span)
    return value


def evidence_type(target: Type, authority: str, span: Span = Span()) -> Type:
    """Return evidence indexed by its complete claim target and authority."""
    _claim_target(target, span)
    if type(authority) is not str or authority not in EVIDENCE_AUTHORITIES:
        raise LanguageError(
            "EVIDENCE_AUTHORITY",
            f"evidence authority must be one of {', '.join(sorted(EVIDENCE_AUTHORITIES))}",
            span,
        )
    return Type("Evidence", (target, authority))


def _evidence(value, span: Span) -> Type:
    if not _has_shape(value, "Evidence", 2):
        raise LanguageError("EVIDENCE_TYPE", "expected Evidence<ClaimTarget, authority>", span)
    _claim_target(value.args[0], span)
    if type(value.args[1]) is not str or value.args[1] not in EVIDENCE_AUTHORITIES:
        raise LanguageError("EVIDENCE_AUTHORITY", "unknown evidence authority", span)
    return value


def check_formal_evidence(expected_target: Type, evidence: Type, span: Span = Span()) -> Type:
    """Check exact target/assumption matching and formal evidence authority.

    Returning the evidence type is a typing result, not a proof validity,
    execution-success, empirical-validity, or scientific-qualification verdict.
    """
    _claim_target(expected_target, span)
    _evidence(evidence, span)
    if evidence.args[1] != FORMAL_AUTHORITY:
        raise LanguageError(
            "EVIDENCE_AUTHORITY",
            "execution or empirical evidence cannot be used as formal evidence",
            span,
        )
    if not same_type_arguments(evidence.args[0], expected_target):
        raise LanguageError(
            "CLAIM_TARGET_MISMATCH",
            "evidence target or assumptions differ from the independent claim target",
            span,
        )
    return evidence


__all__ = [
    "EMPIRICAL_AUTHORITY",
    "EVIDENCE_AUTHORITIES",
    "EXECUTION_AUTHORITY",
    "FORMAL_AUTHORITY",
    "MAX_ASSUMPTIONS",
    "MAX_CLAIM_TEXT_BYTES",
    "assumption_set_type",
    "check_formal_evidence",
    "claim_target_type",
    "evidence_type",
    "proposition_type",
]
