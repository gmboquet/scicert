"""Bound original-byte, signature, environment, and audit checks for external GeoLean handoffs."""

import re

from ..core import proof_environment
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import audit_declaration, axiom_reports
from .attestations import verify_attestation
from .workload_measurement import _digest

LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
MAX_ORIGINAL_BYTES = 64 * 1024 * 1024
MAX_TOTAL_BYTES = 512 * 1024 * 1024
MAX_AXIOM_LOG_BYTES = 2 * 1024 * 1024
MAX_IMPORT_MODULES = 4096
_GEOLEAN_ENVIRONMENT_FORMAT = proof_environment.GEOLEAN_FORMAT
_ENVIRONMENT_LIMITS = Limits(bytes=proof_environment.MAX_MANIFEST, depth=16, nodes=1_100_000)
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_ENVELOPE = {"subject", "purpose", "signer_id", "issued_at", "payload", "signature"}


def fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def original_reader(original, blocked, *, prefix, total_limit=MAX_TOTAL_BYTES):
    read, used_bytes = {}, 0

    def get(pin, limit=MAX_ORIGINAL_BYTES):
        nonlocal used_bytes
        require(_digest(pin), prefix + "_ORIGINAL")
        require(pin not in blocked, prefix + "_RESTRICTED")
        if pin not in read:
            try:
                raw = original(pin)
            except (KeyError, OSError) as error:
                raise VerificationError(prefix + "_ORIGINAL", path=pin) from error
            require(type(raw) is bytes and 0 < len(raw) <= limit and raw_digest(raw) == pin,
                    prefix + "_ORIGINAL", pin)
            used_bytes += len(raw)
            require(used_bytes <= total_limit, prefix + "_ORIGINAL_LIMIT")
            read[pin] = raw
        require(len(read[pin]) <= limit, prefix + "_ORIGINAL_LIMIT")
        return read[pin]

    return get


def verify_source_index(value, read, budget, *, prefix):
    """Resolve a GeoLean SourceIndex against the exact material bytes."""
    code = prefix + "_SOURCE_INDEX"
    ref = fields(value, ("sha256", "bytes"), code)
    size = ref["bytes"]
    require(type(size) is int and 0 < size <= budget.limits.bytes, code)
    budget.tick()
    require(len(read(ref["sha256"], size)) == size, prefix + "_SOURCE_LENGTH")
    return ref["sha256"]


def claim_statement_pins(expected_claims, roles, *, prefix):
    code = prefix + "_CLAIMS"
    fields(expected_claims, roles, code)
    statements = {}
    for role in roles:
        claim = fields(expected_claims[role], ("declaration", "statement_sha256"), code)
        name, pin = claim["declaration"], claim["statement_sha256"]
        require(type(name) is str and 0 < len(name) <= 256 and _NAME.fullmatch(name) and _digest(pin)
                and statements.setdefault(name, pin) == pin, code)
    return set(statements.values())


def authenticate(pin, body, *, signer, purpose, subject, trust, now, max_age, read, occupied, prefix):
    code = prefix + "_ATTESTATION"
    envelope = fields(decode(read(pin, LIMITS.bytes), LIMITS), _ENVELOPE, code)
    require((envelope["subject"], envelope["purpose"], envelope["signer_id"]) == (subject, purpose, signer), code)
    payload = canonical(body, LIMITS)
    refs = {}
    for role, size in (("payload", len(payload)), ("signature", 64)):
        reference = fields(envelope[role], ("sha256", "bytes", "media_type"), code)
        root = reference["sha256"]
        require(_digest(root) and type(reference["bytes"]) is int and reference["bytes"] == size
                and (role != "payload" or root == raw_digest(payload)), code)
        require(root not in occupied, prefix + "_ALIAS")
        refs[role] = root
        occupied.add(root)
    materials = {root: read(root, envelope[role]["bytes"]) for role, root in refs.items()}
    signed = verify_attestation(envelope, materials, trust.issuers, subject=subject, purpose=purpose,
                                evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn | trust.advisories)
    require(signed == body, code)
    issuer = trust.issuers[signer]
    require(raw_digest(bytes.fromhex(issuer["public_key"])) not in trust.withdrawn | trust.advisories,
            prefix + "_RESTRICTED")
    return envelope["issued_at"], {"attestation_sha256": pin, "payload_sha256": refs["payload"],
                                  "signature_sha256": refs["signature"]}


def proof_artifacts(binding, claims, read, *, reserved, blocked, imports_format, prefix, upstream_objects=()):
    env_pin = binding["proof_environment_sha256"]
    compiler_pin = binding["compiler_sha256"]
    env_raw = read(env_pin, _ENVIRONMENT_LIMITS.bytes)
    environment = decode(env_raw, _ENVIRONMENT_LIMITS)
    require(type(environment) is dict and environment.get("format") in (
        _GEOLEAN_ENVIRONMENT_FORMAT, proof_environment.FORMAT,
    ) and proof_environment.canonical(environment) == env_raw, prefix + "_ENVIRONMENT")
    # Both exporters use the same metadata schema. Keep the original bytes as the identity.
    proof_environment._metadata({**environment, "format": proof_environment.FORMAT})
    inventory = environment["inventory"]
    compiler = inventory[environment["compiler"]["relative_path"]]
    require(compiler["sha256"] == compiler_pin and 0 < compiler["bytes"] <= MAX_ORIGINAL_BYTES,
            prefix + "_ENVIRONMENT")
    require(len(read(compiler_pin, compiler["bytes"])) == compiler["bytes"], prefix + "_ENVIRONMENT")
    code = prefix + "_IMPORTS"
    imports = fields(decode(read(binding["import_inventory_sha256"], LIMITS.bytes), LIMITS),
                      ("format", "proof_environment_sha256", "compiler_sha256", "modules"), code)
    modules = imports["modules"]
    require(imports["format"] == imports_format and imports["proof_environment_sha256"] == env_pin
            and imports["compiler_sha256"] == compiler_pin and type(modules) is dict
            and 0 < len(modules) <= MAX_IMPORT_MODULES, code)
    sources, objects = set(), set()
    for name, entry in modules.items():
        require(type(name) is str and 0 < len(name) <= 256 and _NAME.fullmatch(name), code)
        fields(entry, ("source_sha256", "object_sha256"), code)
        require(all(_digest(pin) for pin in entry.values()), code)
        sources.add(entry["source_sha256"])
        objects.add(entry["object_sha256"])
    require(sources.isdisjoint(objects | reserved) and objects.isdisjoint(reserved.difference(upstream_objects)),
            prefix + "_ALIAS")
    require((sources | objects).isdisjoint(blocked), prefix + "_RESTRICTED")
    measured_sources = {(entry["sha256"], entry["bytes"]) for path, entry in inventory.items()
                        if path.endswith(".lean") and entry["type"] == "file"}
    measured_objects = {(entry["sha256"], entry["bytes"]) for path, entry in inventory.items()
                        if path.endswith(".olean") and entry["type"] == "file"}
    require(all((pin, len(read(pin))) in measured_sources for pin in sorted(sources))
            and all((pin, len(read(pin))) in measured_objects for pin in sorted(objects)), code)
    for pin in sorted(claims | {binding["proof_source_sha256"], binding["proof_object_sha256"]}):
        read(pin)
    return environment["compiler"]["version"], len(modules)


def named_axiom_audits(log_pin, reported, expected_claims, read, *, prefix):
    code = prefix + "_AXIOMS"
    fields(reported, expected_claims, code)
    try:
        log = read(log_pin, MAX_AXIOM_LOG_BYTES).decode("utf-8", errors="strict")
    except UnicodeDecodeError as error:
        raise VerificationError(code) from error
    audits = {}
    for role, claim in expected_claims.items():
        declaration = claim["declaration"]
        audit = audit_declaration(log, declaration)
        require(audit["passed"] and len(axiom_reports(log, declaration)) == 1 and reported[role] == audit,
                code, role)
        audits[role] = {"declaration": declaration, **audit}
    return audits
