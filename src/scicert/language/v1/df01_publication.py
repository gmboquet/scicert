"""Carry one DF01 author preparation into the installed certificate and replay paths."""

from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.geolean_handoff_common import fields
from scicert.evidence.published_originals import (
    PublishedOriginals, open_publication, validate_file_inventory, write_publication,
)

from . import compiler
from .df01_certificate import FORMAT as STUDY_CERTIFICATE, certify_study, explain_record
from .df01_study import ROLE_FORMATS, prepare_study


PUBLICATION = "scicert-df01-author-preparation-publication/1"
CERTIFICATE = "scicert-df01-published-study-certificate/1"
MANIFEST = "df01-author-preparation.json"
_CODE = "DF03_PREPARATION_PUBLICATION"
_LIMITS = Limits(bytes=16_384, nodes=256)
_INPUTS = ("source", "provider", "module_lock", "request", *ROLE_FORMATS)
_ROLES = (*_INPUTS, "preparation")


def _study_arguments(originals):
    source, provider, lock, request = (originals[name] for name in _INPUTS[:4])
    return (source, provider, lock, request), {
        "provider_sha256": raw_digest(provider), "module_lock_sha256": raw_digest(lock),
        "approved_request_sha256": raw_digest(request),
        "originals": {raw_digest(originals[name]): originals[name] for name in ROLE_FORMATS},
    }


def _publication(material, preparation):
    roles = {role: raw_digest(material[role]) for role in _ROLES}
    require(len(set(roles.values())) == len(_ROLES), _CODE + "_ALIASES")
    objects = {roles[role]: material[role] for role in _ROLES}
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(data)}
             for pin, data in objects.items()}
    manifest = {
        "format": PUBLICATION, "status": "OPEN", "roles": roles, "files": files,
        "compilation_identity": preparation["compilation"]["identity"],
        "execution_identity": preparation["execution"]["identity"],
    }
    return manifest, objects


def publish_preparation(source, provider, lock, request, *, provider_sha256, module_lock_sha256,
                        approved_request_sha256, originals, output):
    """Write the original study and its generated preparation as one publication."""
    preparation = prepare_study(source, provider, lock, request, provider_sha256=provider_sha256,
                                module_lock_sha256=module_lock_sha256, approved_request_sha256=approved_request_sha256,
                                originals=originals)
    roles = {name: preparation["inputs"][name]["original_sha256"] for name in ROLE_FORMATS}
    require(originals.keys() == set(roles.values()), _CODE + "_ORIGINAL_SCOPE")
    material = {"source": source, "provider": provider, "module_lock": lock, "request": request,
                "preparation": compiler.canonical(preparation), **{name: originals[pin] for name, pin in roles.items()}}
    manifest, objects = _publication(material, preparation)
    validate_file_inventory(manifest["files"], max_files=len(_ROLES), max_file_bytes=compiler.MAX_WIRE_BYTES,
                            total_limit=compiler.MAX_WIRE_BYTES * 2, diagnostic_prefix=_CODE)
    write_publication(output, MANIFEST, canonical(manifest, _LIMITS), objects, manifest["files"])
    return manifest


def reopen_preparation(path, *, publication_sha256, restricted=frozenset()):
    """Reconstruct the selected package before any native proof preparation."""
    with open_publication(path, MANIFEST, manifest_limit=_LIMITS.bytes, diagnostic_prefix=_CODE) as (raw, directory):
        require(raw_digest(raw) == publication_sha256, _CODE + "_PIN")
        manifest = fields(decode(raw, _LIMITS),
                          ("format", "status", "roles", "files", "compilation_identity", "execution_identity"), _CODE)
        require(manifest["format"] == PUBLICATION and manifest["status"] == "OPEN", _CODE)
        roles = fields(manifest["roles"], _ROLES, _CODE + "_ROLES")
        files = manifest["files"]
        validate_file_inventory(files, max_files=len(_ROLES), max_file_bytes=compiler.MAX_WIRE_BYTES,
                                total_limit=compiler.MAX_WIRE_BYTES * 2, diagnostic_prefix=_CODE)
        require(all(type(pin) is str and pin in files for pin in roles.values())
                and len(set(roles.values())) == len(_ROLES) == len(files), _CODE + "_ROLES")
        require(restricted.isdisjoint({publication_sha256, *roles.values()}), _CODE + "_RESTRICTED")
        reader = PublishedOriginals(directory, files, max_file_bytes=compiler.MAX_WIRE_BYTES, diagnostic_prefix=_CODE)
        material = {role: reader[pin] for role, pin in roles.items()}
        arguments, options = _study_arguments(material)
        current = prepare_study(*arguments, **options)
        require(material["preparation"] == compiler.canonical(current), _CODE + "_PREPARATION")
        expected, _ = _publication(material, current)
        require(raw == canonical(expected, _LIMITS), _CODE + "_RECONSTRUCTION")
        reader.verify_remaining()
    return arguments, {**options, "preparation_original": material["preparation"],
                        "approved_preparation_sha256": roles["preparation"]}


def selected_certificate(retained, publication_sha256):
    """Bind a retained published certificate to the same independently selected package."""
    code = _CODE + "_REPLAY"
    record = fields(retained, ("format", "publication_sha256", "certificate"), code)
    require(record["format"] == CERTIFICATE and record["publication_sha256"] == publication_sha256
            and type(record["certificate"]) is dict and record["certificate"].get("format") == STUDY_CERTIFICATE, code)
    return record["certificate"]


def certify_preparation(arguments, options, *, publication_sha256, installation, proof_source, retained=None, budget=None):
    """Check the existing certificate and preserve the same original publication pin."""
    certificate = certify_study(*arguments, **options, installation=installation, proof_source=proof_source,
                                retained=retained, budget=budget)
    return {"format": CERTIFICATE, "publication_sha256": publication_sha256, "certificate": certificate}


def explain_publication_certificate(record):
    pin = record.get("publication_sha256")
    require(type(pin) is str and len(pin) == 71 and pin.startswith("sha256:"), _CODE + "_REPLAY")
    return explain_record(selected_certificate(record, pin)) + f"\nSelected author publication {pin}"
