"""Authenticate both GeoLean proofs returned for the exact W42 publication."""

import argparse
from io import BytesIO
from pathlib import Path
import re

from ..core import proof_environment
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import audit_declaration, axiom_reports
from ..core.store import ContentStore
from ..language.v1.cli import write_bytes_new
from ..policy.trust_snapshot import TrustSnapshot, read_trust_snapshot
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, MAX_AXIOM_LOG_BYTES, MAX_ORIGINAL_BYTES, authenticate, fields, original_reader
from .host_originals import HostOriginals
from .spatial_transfer_publication import _reopen_checked, render_geolean_source, reopen_originals
from .workload_measurement import _digest


_CODE = "SPATIAL_EXCHANGE_GEOLEAN"
_FORMAT = "scicert-spatial-exchange-geolean"
SELECTION = _FORMAT + "-selection/1"
HANDOFF = _FORMAT + "-handoff/1"
IMPORTS = _FORMAT + "-imports/1"
TASK = "GL-W42-SCI01-HANDOFF"
ENVIRONMENT_LIMITS = Limits(bytes=proof_environment.MAX_MANIFEST, depth=16, nodes=1_100_000)
METHODS = {
    "scalar": "GeoLean.FEM.ConservativeCellTransfer",
    "boundary": "GeoLean.FEM.MultiscaleTransferSource",
}
THEOREMS = {
    "scalar": tuple("GeoLean.SciCertSpatialExchangeInput." + name for name in (
        "selection_admitted", "delivered_means_match", "delivered_integral_matches",
        "original_integral_on_receiver", "real_integral_conserved",
    )),
    "boundary": tuple("GeoLean.MultiscaleTransferInput." + name for name in (
        "native_valid", "source_packet", "original_meaning", "conclusion", "pde_conclusion",
    )),
}
_PROOF_PINS = ("proof_source_sha256", "proof_object_sha256", "import_inventory_sha256", "axiom_log_sha256")
_ATTESTATION_PINS = ("handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256")
_COMMAND = ["lean", "-j", "1", "--tstack=65536", "-o", "<proof-object>", "<proof-source>"]


def return_statement(handoff_sha256, publication_sha256, *, origin_attestation_sha256=None):
    body = {
        "format": _FORMAT + ("-origin/1" if origin_attestation_sha256 is None else "-review/1"),
        "handoff_sha256": handoff_sha256, "publication_sha256": publication_sha256,
    }
    if origin_attestation_sha256 is not None:
        body["origin_attestation_sha256"] = origin_attestation_sha256
    return body


def _environment(pin, read, blocked, *, prefix=_CODE):
    code = prefix + "_ENVIRONMENT"
    raw = read(pin, ENVIRONMENT_LIMITS.bytes)
    value = decode(raw, ENVIRONMENT_LIMITS)
    proof_environment._metadata(value)
    require(value["format"] == proof_environment.GEOLEAN_FORMAT and proof_environment.canonical(value) == raw, code)
    compiler = value["inventory"][value["compiler"]["relative_path"]]
    compiler_pin = compiler["sha256"]
    require(compiler_pin not in blocked and len(read(compiler_pin)) == compiler["bytes"], code)
    return value, compiler_pin


def _imports(raw, method, environment, environment_pin, blocked, *, imports_format=IMPORTS, prefix=_CODE):
    code = prefix + "_IMPORTS"
    value = fields(decode(raw, LIMITS), ("format", "proof_environment_sha256", "modules"), code)
    require(value["format"] == imports_format and value["proof_environment_sha256"] == environment_pin, code)
    modules = value["modules"]
    require(type(modules) is dict and method in modules, code)
    used = set()
    for name, entry in modules.items():
        reference = fields(entry, ("path", "bytes", "sha256"), code)
        path = proof_environment.safe_path(reference["path"])
        module = name.split(".")
        require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", part) for part in module)
                and tuple(module[:-1] + [module[-1] + ".olean"]) == path.parts[-len(module):]
                and path not in used, code, name)
        used.add(path)
        original = environment["inventory"].get(str(path), {})
        require(original.get("type") == "file" and type(reference["bytes"]) is int and reference["bytes"] > 0
                and original["bytes"] == reference["bytes"] and original["sha256"] == reference["sha256"]
                and reference["sha256"] not in blocked, code, name)
    return len(modules)


def _review_audits(raw, declarations, *, scope, prefix=_CODE):
    code = prefix + "_AXIOM_AUDIT"
    try:
        log = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise VerificationError(code, path=scope) from error
    audits = {declaration: audit_declaration(log, declaration) for declaration in declarations}
    require(all(audit["passed"] and len(axiom_reports(log, declaration)) == 1
                for declaration, audit in audits.items()), code, scope)
    return audits


def _review_scope(scope, checked, manifest, contents, environment, *, read, blocked, occupied):
    code = _CODE + "_PROOF"
    fields(checked, ("command", "exit_code", "started_at", "finished_at", *_PROOF_PINS), code)
    require(type(checked["exit_code"]) is int and checked["exit_code"] == 0 and checked["command"] == _COMMAND,
            code, scope)
    pins = {checked[name] for name in _PROOF_PINS if _digest(checked[name])}
    require(len(pins) == len(_PROOF_PINS) and pins.isdisjoint(occupied | blocked), _CODE + "_PROOF_ROLES", scope)
    occupied.update(pins)
    source = render_geolean_source(manifest["roles"], contents, scope)
    require(read(checked["proof_source_sha256"]) == source, _CODE + "_SOURCE", scope)
    read(checked["proof_object_sha256"])
    environment_value, environment_pin = environment
    count = _imports(read(checked["import_inventory_sha256"], LIMITS.bytes), METHODS[scope],
                     environment_value, environment_pin, blocked)
    audits = _review_audits(read(checked["axiom_log_sha256"], MAX_AXIOM_LOG_BYTES), THEOREMS[scope], scope=scope)
    return {**checked, "import_count": count, "named_axiom_audits": audits}


def _review_return(selection_raw, selection_sha256, reopen, *, original, trust, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age) and callable(original), _CODE + "_TRUST")
    require(type(selection_raw) is bytes and raw_digest(selection_raw) == selection_sha256, _CODE + "_SELECTION")
    selection = fields(decode(selection_raw, LIMITS), (
        "format", "publication_sha256", "publication_approval_sha256", "geolean_revision",
        "proof_environment_sha256", *_ATTESTATION_PINS,
    ), _CODE + "_SELECTION")
    revision = selection["geolean_revision"]
    require(selection["format"] == SELECTION and canonical(selection, LIMITS) == selection_raw
            and type(revision) is str and re.fullmatch(r"[0-9a-f]{40}", revision), _CODE + "_SELECTION")
    blocked = trust.withdrawn | trust.advisories
    trust_pin = trust.identity()
    roots = [
        selection_sha256, trust_pin, *(selection[key] for key in (
            "publication_sha256", "publication_approval_sha256", "proof_environment_sha256", *_ATTESTATION_PINS,
        )),
    ]
    require(all(map(_digest, roots)) and len(roots) == len(set(roots)) and set(roots).isdisjoint(blocked),
            _CODE + "_SELECTION_ROOTS")
    occupied = set(roots)
    read = original_reader(original, blocked, prefix=_CODE)
    publication_pin, approval_pin = selection["publication_sha256"], selection["publication_approval_sha256"]
    manifest, contents = reopen(publication_pin, approval_pin, blocked=blocked)
    require((occupied - {approval_pin}).isdisjoint(contents)
            and manifest["checker_sha256"] not in occupied | contents.keys(), _CODE + "_PUBLICATION_ROLES")
    occupied.update(contents)
    occupied.add(manifest["checker_sha256"])
    environment_pin = selection["proof_environment_sha256"]
    context = {
        "publication_sha256": publication_pin, "publication_approval_sha256": approval_pin,
        "checker_sha256": manifest["checker_sha256"], "geolean_revision": revision,
        "proof_environment_sha256": environment_pin,
        **{key: manifest["roles"][key] for key in ("request_sha256", "proof_input_sha256", "exchange_sha256")},
    }
    handoff_pin = selection["handoff_sha256"]
    handoff = fields(decode(read(handoff_pin, LIMITS.bytes), LIMITS), (
        "format", "task_id", "context", "origin_issuer", "review_issuer", "compiler_sha256", "proofs",
    ), _CODE + "_HANDOFF")
    require(handoff["format"] == HANDOFF and handoff["task_id"] == TASK and handoff["context"] == context,
            _CODE + "_HANDOFF")
    author, reviewer = handoff["origin_issuer"], handoff["review_issuer"]
    issuers = trust.issuers
    require(all(type(name) is str and name in issuers for name in (author, reviewer)), _CODE + "_ISSUER")
    require_independent_reviewer(issuers, reviewer, author)
    origin_pin, review_pin = selection["origin_attestation_sha256"], selection["review_attestation_sha256"]
    authorization = dict(subject=handoff_pin, trust=trust, now=now, max_age=max_age, read=read,
                         occupied=occupied, prefix=_CODE)
    originated, origin = authenticate(origin_pin, return_statement(handoff_pin, publication_pin),
                                       signer=author, purpose="origin", **authorization)
    reviewed, review = authenticate(review_pin, return_statement(
        handoff_pin, publication_pin, origin_attestation_sha256=origin_pin,
    ), signer=reviewer, purpose="review", **authorization)
    environment, compiler_pin = _environment(environment_pin, read, blocked)
    require(compiler_pin == handoff["compiler_sha256"] and compiler_pin not in occupied, _CODE + "_COMPILER")
    occupied.add(compiler_pin)
    proofs = fields(handoff["proofs"], METHODS, _CODE + "_PROOF_SCOPE")
    result = {}
    for scope, proof in proofs.items():
        result[scope] = _review_scope(scope, proof, manifest, contents, (environment, environment_pin),
                                      read=read, blocked=blocked, occupied=occupied)
        started, finished = proof["started_at"], proof["finished_at"]
        require(type(started) is type(finished) is int and 0 <= started <= finished <= originated <= reviewed <= now,
                _CODE + "_TIME", scope)
    return {
        "format": _FORMAT + "-intake/1", "task_id": "GEOLEAN-IN-W42-SCI01",
        "status": "AUTHENTICATED_SCOPED_GEOLEAN_RETURN", "producer_task": TASK, **context,
        "selection_sha256": selection_sha256, "handoff_sha256": handoff_pin,
        "trust_snapshot_sha256": trust_pin, "compiler_sha256": compiler_pin,
        "compiler_version": environment["compiler"]["version"], "proofs": result,
        "origin": {"issuer": author, "attested_at": originated, **origin},
        "review": {"issuer": reviewer, "attested_at": reviewed, **review},
        "external_geolean_replay_authenticated": True, "local_kernel_replay_established": False,
        "physical_qualification_established": False,
    }


def review_return(selection_raw, selection_sha256, publication_path, *, original, trust, now, max_age):
    """Reopen both independently attested scopes without executing producer-supplied Lean."""
    def reopen(publication_pin, approval_pin, *, blocked):
        return _reopen_checked(publication_path, publication_pin, approval_pin, blocked=blocked)

    return _review_return(selection_raw, selection_sha256, reopen, original=original, trust=trust,
                          now=now, max_age=max_age)


def review_return_originals(selection_raw, selection_sha256, publication_raw, *, original, trust, now, max_age):
    """Consume the same signed return using an in-memory original-byte inventory."""
    def reopen(publication_pin, approval_pin, *, blocked):
        return reopen_originals(publication_raw, publication_pin, approval_pin, original=original, blocked=blocked)

    return _review_return(selection_raw, selection_sha256, reopen, original=original, trust=trust,
                          now=now, max_age=max_age)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("selection", "trust"):
        parser.add_argument(f"--{role}", type=Path, required=True)
        parser.add_argument(f"--{role}-sha256", required=True)
    for role in ("publication", "store", "output"):
        parser.add_argument(f"--{role}", type=Path, required=True)
    parser.add_argument("--evaluation-time", type=int, required=True)
    parser.add_argument("--max-age", type=int, required=True)
    args = parser.parse_args(argv)
    try:
        def pinned(path, pin):
            return HostOriginals(path.parent, diagnostic_prefix=_CODE).read(
                {"path": path.name, "sha256": pin}, limit=LIMITS.bytes,
            )

        trust = read_trust_snapshot(BytesIO(pinned(args.trust, args.trust_sha256)))
        require(args.store.is_dir(), _CODE + "_ORIGINAL_STORE")
        store = ContentStore(args.store)
        result = review_return(pinned(args.selection, args.selection_sha256), args.selection_sha256, args.publication,
                               original=lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
                               trust=trust, now=args.evaluation_time, max_age=args.max_age)
        write_bytes_new(args.output, canonical(result, LIMITS))
    except (OSError, TypeError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
