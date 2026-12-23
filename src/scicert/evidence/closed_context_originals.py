"""Open the exact declaration and request pairs of a closed scientific context."""

from ..core.codec import digest
from ..core.errors import require
from ..core.scientific_types import decode_declaration, resolve_context
from ..core.source_correspondence import decode_request, validate_declaration_request
from .geolean_handoff_common import fields


def resolve_closed_originals(records, *, read, blocked, budget, prefix):
    """Reconstruct the original context before any installed proof runs."""
    require(type(records) is list and records, prefix + "_RECORDS")
    originals, declarations = {}, []
    assumptions = set()
    for record in records:
        budget.tick()
        row = fields(record, ("source", "request"), prefix + "_RECORD")
        source, request_raw = (read(row[name], budget.limits.bytes) for name in ("source", "request"))
        declaration = decode_declaration(source, limits=budget.limits)
        request = decode_request(request_raw, source_digest=declaration.source_digest, limits=budget.limits)
        require(request.root_kind == "scientific-declaration", prefix + "_REQUEST")
        validate_declaration_request(declaration, request)
        require(declaration.identifier not in originals, "DUPLICATE_CONTEXT_DECLARATION", declaration.identifier)
        declarations.append(declaration)
        originals[declaration.identifier] = {"source": source, "request": request_raw}
        assumptions.update(request.assumptions)
    require(blocked.isdisjoint(assumptions), prefix + "_RESTRICTED")
    return resolve_context(declarations, limits=budget.limits), originals, sorted(assumptions)


def original_consumer_row(context, rows, identifier, kind, budget, *, code):
    """Reopen one consumer's selected source-indexed denotation."""
    require(type(identifier) is str and identifier in rows and rows[identifier]["constructor"] == kind, code)
    row = rows[identifier]
    value = context.consumer_view(identifier, kind)["denotation"]
    require(row["resolved_denotation_sha256"] == digest(value, budget.limits), code, identifier)
    identity = {key: row[key] for key in (
        "identifier", "source", "request", "conclusion_sha256", "resolved_denotation_sha256",
    )}
    return identity, value
