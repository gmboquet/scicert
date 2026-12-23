"""Authenticate the original compiled proof of a reconstructed GeoLean publication."""

from ..core.codec import canonical, decode
from ..core.errors import require
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, MAX_AXIOM_LOG_BYTES, authenticate, fields
from .spatial_transfer_geolean_intake import _COMMAND, _environment, _imports, _review_audits
from .workload_measurement import _digest


SIGNATURE_ROLES = ("handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256")
_PROOF_FILES = ("compiler_sha256", "proof_object_sha256", "import_inventory_sha256", "axiom_log_sha256")
_DERIVED = ("proof_source_sha256", "statement_sha256")


def attestation_statement(wire_format, handoff_pin, publication_pin, *, origin_attestation_sha256=None):
    body = {"format": wire_format + "-origin/1", "handoff_sha256": handoff_pin, "publication_sha256": publication_pin}
    if origin_attestation_sha256 is not None:
        body.update(format=wire_format + "-review/1", origin_attestation_sha256=origin_attestation_sha256)
    return body


def _review_proof(proof, publication, contents, environment_pin, read, blocked, occupied, *,
                  method_modules, wire_format, prefix):
    code = prefix + "_PROOF"
    require(proof["command"] == _COMMAND and type(proof["exit_code"]) is int and proof["exit_code"] == 0, code)
    require(all(proof[role] == publication[role] for role in _DERIVED), code)
    for pin in (*publication["statements"].values(), *(publication[role] for role in _DERIVED)):
        require(read(pin, LIMITS.bytes) == contents[pin], code)
    environment, compiler_pin = _environment(environment_pin, read, blocked, prefix=prefix)
    require(compiler_pin == proof["compiler_sha256"], prefix + "_COMPILER")
    import_bytes = read(proof["import_inventory_sha256"], LIMITS.bytes)
    count = _imports(import_bytes, method_modules[0], environment, environment_pin, blocked | occupied,
                     imports_format=wire_format + "-imports/1", prefix=prefix)
    modules = decode(import_bytes, LIMITS)["modules"]
    require(set(method_modules) <= modules.keys(), prefix + "_IMPORTS")
    for module, reference in modules.items():
        require(len(read(reference["sha256"], reference["bytes"])) == reference["bytes"], prefix + "_IMPORTS", module)
    sources = {}
    for module in method_modules:
        path = "project/lean/" + module.replace(".", "/") + ".lean"
        source = environment["inventory"].get(path, {})
        require(source.get("type") == "file" and source["bytes"] > 0 and source["sha256"] not in occupied
                and len(read(source["sha256"], source["bytes"])) == source["bytes"], prefix + "_IMPORTS", module)
        sources[module] = source["sha256"]
    read(proof["proof_object_sha256"])
    audits = _review_audits(read(proof["axiom_log_sha256"], MAX_AXIOM_LOG_BYTES),
                           (*publication["required_theorems"], *publication["statements"]),
                           scope=publication["formal_intake"], prefix=prefix)
    return {"compiler_version": environment["compiler"]["version"], "import_count": count, "method_sources": sources,
            "named_axiom_audits": audits}


def review_published_proof(selection, publication, contents, *, scope, roots, read, trust, now, max_age,
                           method_modules, wire_format, prefix):
    """Authenticate a replay and its independent review for the exact caller-rebuilt scope."""
    handoff_pin, origin_pin, review_pin = (selection[role] for role in SIGNATURE_ROLES)
    handoff_raw = read(handoff_pin, LIMITS.bytes)
    handoff = fields(decode(handoff_raw, LIMITS),
                     ("format", "task_id", "scope", "origin_issuer", "review_issuer", "proof"), prefix + "_HANDOFF")
    require(handoff["format"] == wire_format + "-handoff/1" and handoff["task_id"] == publication["producer"]
            and handoff["scope"] == scope and handoff_raw == canonical(handoff, LIMITS), prefix + "_HANDOFF")
    author, reviewer = handoff["origin_issuer"], handoff["review_issuer"]
    issuers = trust.issuers
    require(all(type(name) is str and name in issuers for name in (author, reviewer)), prefix + "_ISSUERS")
    require_independent_reviewer(issuers, reviewer, author)
    proof = fields(handoff["proof"], ("command", "exit_code", "started_at", "finished_at", *_DERIVED, *_PROOF_FILES),
                   prefix + "_PROOF")
    artifacts_pins = tuple(proof[role] for role in _PROOF_FILES)
    occupied = set(roots) | contents.keys()
    blocked = trust.withdrawn | trust.advisories
    require(all(map(_digest, artifacts_pins)) and len(set(artifacts_pins)) == len(artifacts_pins)
            and (occupied | blocked).isdisjoint(artifacts_pins), prefix + "_PROOF_ROOTS")
    occupied.update(artifacts_pins)
    auth = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=prefix)
    publication_pin = selection["publication_sha256"]
    originated, origin = authenticate(
        origin_pin, attestation_statement(wire_format, handoff_pin, publication_pin),
        signer=author, purpose="origin", **auth,
    )
    reviewed, review = authenticate(
        review_pin, attestation_statement(wire_format, handoff_pin, publication_pin, origin_attestation_sha256=origin_pin),
        signer=reviewer, purpose="review", **auth,
    )
    start, finish = (proof[role] for role in ("started_at", "finished_at"))
    require(type(start) is type(finish) is int and 0 <= start <= finish <= originated <= reviewed <= now,
            prefix + "_CHRONOLOGY")
    checked = _review_proof(
        proof, publication, contents, selection["proof_environment_sha256"], read, blocked, occupied,
        method_modules=method_modules, wire_format=wire_format, prefix=prefix,
    )
    return {
        "handoff_sha256": handoff_pin, "proof": {**proof, **checked},
        "origin": {"issuer": author, "attested_at": originated, **origin},
        "review": {"issuer": reviewer, "attested_at": reviewed, **review},
    }
