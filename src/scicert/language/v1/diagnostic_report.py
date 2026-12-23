"""Source-linked findings. All output remains conditional and has no admission authority."""
from fractions import Fraction
import json

from .ast import LanguageError, Span, export
from .compiler import digest
from .exact_wire import format_rational

FORMAT = "scicert-source-diagnosis/1"
MAX_FINDINGS = 256
MAX_BYTES = 4_000_000


def unit(dimension):
    if dimension is None:
        return "unspecified"
    axes = ("m", "kg", "s", "A", "K", "mol", "cd")
    return " ".join(sym if power == 1 else f"{sym}^{power}"
                    for sym, power in zip(axes, dimension, strict=True) if power) or "1"


def interval(lo, hi, *, strict=False):
    """Strict applies to the upper bound when present, otherwise to the lower threshold."""
    def encode(value):
        return None if value is None else format_rational(Fraction(value))

    if lo is not None and hi is not None and Fraction(lo) > Fraction(hi):
        raise LanguageError("DIAGNOSTIC_INTERVAL", "Interval endpoints must be ordered")
    return {"lower": encode(lo), "upper": encode(hi), "strict": strict}


def finding(code, phase, message, *, span, source_sha256, quantity, units,
            required=None, observed=None, claims=(), alternatives=(), next_step,
            evidence=None, related=()):
    return {"code": code, "phase": phase, "message": message,
            "span": export(span) if isinstance(span, Span) else span, "source_sha256": source_sha256,
            "quantity": quantity, "units": units, "required": required, "observed": observed,
            "claims": list(claims), "alternatives": list(alternatives), "next_step": next_step,
            "related": export(related), "evidence": evidence or {}}


def report(source_sha256, findings, *, subject=None, refused=False, dependencies=()):
    items = []
    size = 0
    for entry in findings:
        size += len(_json(entry).encode())
        if len(items) >= MAX_FINDINGS or size > MAX_BYTES:
            raise LanguageError("DIAGNOSTIC_LIMIT", "Separate the affected decisions into smaller investigations")
        items.append(entry)
    body = {"format": FORMAT, "source_sha256": source_sha256, "subject": subject,
            "dependencies": sorted(dependencies), "findings": items,
            "status": "SOURCE_REFUSED" if refused else "ATTENTION_REQUIRED" if items else "NO_FINDINGS",
            "read_authorized": False, "candidate_validity": False,
            "proof_established": False, "scientific_validity": False}
    return {**body, "identity": digest(body)}


def _json(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":"))


def _range(bounds):
    if bounds is None:
        return "unavailable"
    lo, hi, strict = (bounds[k] for k in ("lower", "upper", "strict"))
    # A strict one-sided lower threshold excludes its finite endpoint.
    # A two-sided error magnitude has an inclusive zero and a strict ceiling.
    left = "(" if lo is None or strict and hi is None else "["
    right = ")" if strict or hi is None else "]"
    return f'{left}{lo or "-inf"}, {hi or "+inf"}{right}'


def render(result):
    """The human view uses the same signed bounds and named alternatives as JSON."""
    rows = [f'{result["status"]}  {result["source_sha256"]}  {result["identity"]}',
            "Diagnostic only. No authorization, verification or scientific conclusion."]
    for item in result["findings"]:
        loc = item["span"]
        where = (f'line {loc["line"]}, column {loc["column"]}, bytes [{loc["start"]}, {loc["end"]})'
                 if loc is not None else "location unreported")
        rows.extend([f'{item["phase"]}  {item["code"]}  {where}  {item["source_sha256"]}',
                     "  " + item["message"],
                     f'  {item["quantity"]} ({item["units"]})  required {_range(item["required"])}'
                     f'  observed {_range(item["observed"])}',
                     "  Affected claims  " + (", ".join(item["claims"]) or "undetermined")])
        for alt in item["alternatives"]:
            rows.append("  Possible explanation  " + alt)
        for site in item["related"]:
            rows.append("  Related source  " + _json(site))
        if item["evidence"]:
            rows.append("  Basis  " + _json(item["evidence"]))
        rows.append("  Next  " + item["next_step"])
    return "\n".join(rows)
