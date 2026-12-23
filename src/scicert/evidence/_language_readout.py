"""Shared publication mechanics for host-selected, closed readout formats.

Each installed caller supplies its own fixed scheme. Manifest data can
select a declared role within that scheme, never a module or callable.
"""

import argparse
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
import sys

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..policy.trust_snapshot import read_trust_snapshot
from .geolean_handoff_common import fields
from .host_originals import HostOriginals
from .published_originals import PublishedOriginals, open_publication, validate_file_inventory, write_publication
from .workload_measurement import _digest


@dataclass(frozen=True)
class ReadoutScheme:
    approval: str
    publication: str
    manifest: str
    prefix: str
    diagnostic: str
    support_role: str
    roles: Mapping[str, str]
    load: Callable
    authorized_profile: str | None = None
    exact_originals: bool = True


_LIMITS = Limits(bytes=262_144, nodes=12_000)
_MATERIAL_LIMIT = 4_194_304
_TOTAL_LIMIT = 32 * 1024 * 1024
_MAX_ORIGINALS = 32
_CODE = "LANGUAGE_READOUT_INTAKE"
_ROOTS = ("host_approval_sha256", "trust_original_sha256", "readout_selection_sha256", "producer_registry_sha256")
_PROJECTION = ("code", "build", "environment")


class _Originals(Mapping):
    def __init__(self, reader, references, generated):
        self.reader = reader
        self.references = references
        self.generated = generated
        self.opened = {}

    def __getitem__(self, pin):
        if pin in self.generated:
            return self.generated[pin]
        raw = self.reader.read(self.references[pin], limit=_MATERIAL_LIMIT)
        self.opened[pin] = raw
        return raw

    def __iter__(self):
        yield from self.generated
        yield from self.references

    def __len__(self):
        return len(self.generated) + len(self.references)


def projection_originals(provider, prefix, build_identity, registry_identity):
    code = Path(provider.__file__).read_bytes()
    build = canonical({"format": prefix + "-readout-projection-build/1", "source_sha256": raw_digest(code),
                       "build": build_identity(), "registry": registry_identity()})
    environment = canonical({"format": prefix + "-readout-projection-runtime/1",
                             "interpreter": sys.implementation.name, "version": list(sys.version_info[:3]),
                             "cache_tag": sys.implementation.cache_tag})
    named = {"code": code, "build": build, "environment": environment}
    return {role: raw_digest(raw) for role, raw in named.items()}, {raw_digest(raw): raw for raw in named.values()}


def publish(path, pin, *, output, scheme, clock, build_identity, registry_identity):
    path = Path(path)
    code = scheme.diagnostic
    profiles = scheme.roles
    initial = HostOriginals(path.parent, diagnostic_prefix=code, total_limit=2 * _LIMITS.bytes)
    raw = initial.read({"path": path.name, "sha256": pin}, limit=_LIMITS.bytes)
    approval = fields(decode(raw, _LIMITS), ("format", "readout_format", "selection_sha256", "trust",
                                              "max_age", "originals"), code + "_APPROVAL")
    profile = approval["readout_format"]
    selection_pin = approval["selection_sha256"]
    max_age = approval["max_age"]
    require(approval["format"] == scheme.approval and type(profile) is str and profile in profiles
            and _digest(selection_pin) and type(max_age) is int and max_age >= 0, code + "_APPROVAL")
    trust_ref = fields(approval["trust"], ("path", "sha256"), code + "_TRUST")
    trust_pin = trust_ref["sha256"]
    references = approval["originals"]
    require(_digest(trust_pin) and type(references) is dict and 0 < len(references) <= _MAX_ORIGINALS
            and all(_digest(digest) and type(ref) is dict and ref.keys() == {"path", "sha256"}
                    and ref["sha256"] == digest for digest, ref in references.items())
            and selection_pin in references and pin != trust_pin and {pin, trust_pin}.isdisjoint(references),
            code + "_ORIGINALS")

    trust_raw = initial.read(trust_ref, limit=_LIMITS.bytes)
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=code + "_TRUST")
    now = int(clock())
    require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    unavailable = trust.withdrawn | trust.advisories
    require({pin, trust_pin, trust.identity(), *references}.isdisjoint(unavailable), code + "_RESTRICTED")

    provider, prepare = scheme.load()
    projection, generated = projection_originals(provider, scheme.prefix, build_identity, registry_identity)
    require(set(generated).isdisjoint({pin, trust_pin, *references}), code + "_ORIGINALS")
    source = HostOriginals(path.parent, diagnostic_prefix=code, total_limit=_TOTAL_LIMIT, unavailable=unavailable)
    original = _Originals(source, references, generated)
    selection = canonical({"format": profile, profiles[profile]: selection_pin,
                           "projection": projection}, _LIMITS)
    adopted = raw_digest(selection)
    authorized = profile == scheme.authorized_profile
    authority_options = {"trust": trust, "now": now, "max_age": max_age} if authorized else {}
    registry, materials, support = prepare(
        selection, adopted_sha256=adopted, attachments=original, unavailable=unavailable, **authority_options,
    )
    require(not (scheme.exact_originals or authorized) or original.opened.keys() == references.keys(), code + "_ORIGINALS")
    producer_registry = raw_digest(registry)
    contents = {pin: raw, trust_pin: trust_raw, adopted: selection, producer_registry: registry,
                **original.opened, **materials}
    require(unavailable.isdisjoint(contents), code + "_RESTRICTED")
    files = {key: {"path": "objects/" + key.removeprefix("sha256:"), "sha256": key, "bytes": len(value)}
             for key, value in sorted(contents.items())}
    validate_file_inventory(files, max_files=1100, max_file_bytes=_MATERIAL_LIMIT,
                            total_limit=_TOTAL_LIMIT, diagnostic_prefix=code)
    manifest = {
        "format": scheme.publication, "status": "RECORDED_READOUT_PREPARED",
        "host_approval_sha256": pin, "trust_original_sha256": trust_pin, "trust_snapshot_sha256": trust.identity(),
        "reviewed_at": now, "readout_selection_sha256": adopted, scheme.support_role: support,
        "producer_registry_sha256": producer_registry, "producer_originals": sorted(materials),
        "upstream_capture_originals": sorted(original.opened),
        "upstream_execution_reproduced": False, "scientific_qualification_established": False, "files": files,
    }
    write_publication(output, scheme.manifest, canonical(manifest), contents, files)
    return manifest


def run_cli(argv, prepare):
    parser = argparse.ArgumentParser(description="Prepare an independently selected installed language readout.")
    parser.add_argument("--approval", type=Path, required=True)
    parser.add_argument("--approval-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        result = prepare(args.approval, args.approval_sha256, output=args.output)
    except (VerificationError, LanguageError, OSError, TypeError, ValueError, KeyError) as error:
        parser.exit(2, f"{error}\n")
    print(canonical(result).decode())
    return 0


class _ReconstructionInputs(Mapping):
    """Do not let published readout outputs substitute for upstream evidence."""

    def __init__(self, archive, pins):
        self.archive = archive
        self.pins = pins
        self.opened = set()

    def __getitem__(self, pin):
        if pin not in self.pins:
            raise KeyError(pin)
        raw = self.archive[pin]
        self.opened.add(pin)
        return raw

    def __iter__(self):
        return iter(self.pins)

    def __len__(self):
        return len(self.pins)


def _pins(value, code):
    require(type(value) is list and all(map(_digest, value)) and value == sorted(set(value)), code)
    return set(value)


class _ReadoutEvidence(dict):
    """Bind a checked file intake to its registry and exact material set.

    Preserve dictionary access for historical consumers. The host checks
    the snapshot again before attaching it to an installed producer.
    """

    def __init__(self, evidence, registry_pin, material_pins):
        super().__init__(evidence)
        self._snapshot = canonical(evidence)
        self._registry = registry_pin
        self._materials = frozenset(material_pins)

    def matches(self, registry_pin, material_pins):
        return (self._registry == registry_pin and self._materials == frozenset(material_pins)
                and self._snapshot == canonical(dict(self)))


def reopen(path, pin, *, scheme, trust_raw, trust_sha256, now, max_age, replacement=None,
           review_replacement=None, review_authority=None):
    require(Path(path).name == scheme.manifest, _CODE + "_MANIFEST")
    require(replacement is None or review_replacement is not None, _CODE + "_REPLACEMENT_PUBLICATION")
    limits = _LIMITS
    require(_digest(pin) and type(trust_raw) is bytes and 0 < len(trust_raw) <= limits.bytes
            and raw_digest(trust_raw) == trust_sha256, _CODE + "_TRUST")
    current = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
    require(current.fresh(now, max_age), _CODE + "_TRUST")
    with open_publication(path, scheme.manifest, manifest_limit=limits.bytes, diagnostic_prefix=_CODE) as (raw, directory):
        def open_originals(inventory):
            return PublishedOriginals(directory, inventory, max_file_bytes=_MATERIAL_LIMIT,
                                      diagnostic_prefix=_CODE)

        registry, materials, evidence = reconstruct(
            raw, pin, open_originals, scheme=scheme, current=current, trust_sha256=trust_sha256,
            now=now, max_age=max_age, replacement=replacement, review_replacement=review_replacement,
            review_authority=review_authority,
        )
    return registry, materials, _ReadoutEvidence(evidence, raw_digest(registry), materials)


def reconstruct(raw, pin, open_originals, *, scheme, current, trust_sha256, now, max_age,
                replacement=None, expected_projection=None, review_replacement=None, review_authority=None):
    limits = _LIMITS
    profiles = scheme.roles
    support_role = scheme.support_role

    require(raw_digest(raw) == pin, _CODE + "_MANIFEST_PIN")
    manifest = fields(decode(raw, limits), (
        "format", "status", *_ROOTS, "trust_snapshot_sha256", "reviewed_at", support_role,
        "producer_originals", "upstream_capture_originals", "upstream_execution_reproduced",
        "scientific_qualification_established", "files",
    ), _CODE + "_MANIFEST")
    require(manifest["format"] == scheme.publication and manifest["status"] == "RECORDED_READOUT_PREPARED"
            and manifest["upstream_execution_reproduced"] is manifest["scientific_qualification_established"] is False
            and type(manifest["reviewed_at"]) is int and 0 <= manifest["reviewed_at"] <= now, _CODE + "_MANIFEST")
    inventory = manifest["files"]
    validate_file_inventory(inventory, max_files=1100, max_file_bytes=_MATERIAL_LIMIT,
                            total_limit=_TOTAL_LIMIT, diagnostic_prefix=_CODE)
    approval_pin, historical_pin, selection_pin, registry_pin = (manifest[key] for key in _ROOTS)
    require(all(map(_digest, (approval_pin, historical_pin, selection_pin, registry_pin))), _CODE + "_ORIGINAL_SCOPE")
    roots = {approval_pin, historical_pin, selection_pin, registry_pin}
    upstream = _pins(manifest["upstream_capture_originals"], _CODE + "_UPSTREAM")
    produced = _pins(manifest["producer_originals"], _CODE + "_PRODUCER")
    require(len(roots) == len(_ROOTS) and roots.isdisjoint(upstream | produced)
            and inventory.keys() == roots | upstream | produced, _CODE + "_ORIGINAL_SCOPE")
    blocked = current.withdrawn | current.advisories
    require(blocked.isdisjoint({pin, trust_sha256, current.identity(), *inventory}), _CODE + "_RESTRICTED")
    originals = open_originals(inventory)
    historical = read_trust_snapshot(BytesIO(originals.read(historical_pin, limit=limits.bytes)),
                                     error_code=_CODE + "_TRUST")
    blocked |= historical.withdrawn | historical.advisories
    require(blocked.isdisjoint({pin, trust_sha256, current.identity(), historical.identity(), *inventory}),
            _CODE + "_RESTRICTED")
    approval = fields(decode(originals.read(approval_pin, limit=limits.bytes), limits), (
        "format", "readout_format", "selection_sha256", "trust", "max_age", "originals",
    ), _CODE + "_APPROVAL")
    approval_trust = fields(approval["trust"], ("path", "sha256"), _CODE + "_APPROVAL")
    profile = approval["readout_format"]
    authorized = profile == scheme.authorized_profile
    references = approval["originals"]
    require(approval["format"] == scheme.approval and type(profile) is str and profile in profiles
            and approval_trust["sha256"] == historical_pin
            and historical.identity() == manifest["trust_snapshot_sha256"]
            and type(approval["max_age"]) is int and approval["max_age"] >= 0
            and historical.fresh(manifest["reviewed_at"], approval["max_age"])
            and type(references) is dict and 0 < len(references) <= _MAX_ORIGINALS
            and all(_digest(digest) and type(ref) is dict and ref.keys() == {"path", "sha256"}
                    and ref["sha256"] == digest for digest, ref in references.items())
            and upstream <= references.keys() and (not (scheme.exact_originals or authorized) or references.keys() == upstream)
            and _digest(approval["selection_sha256"]) and approval["selection_sha256"] in upstream,
            _CODE + "_APPROVAL")
    require(blocked.isdisjoint(references), _CODE + "_RESTRICTED")
    upstream_role = profiles[profile]
    selection_raw = originals.read(selection_pin, limit=limits.bytes)
    selection = fields(decode(selection_raw, limits), ("format", upstream_role, "projection"), _CODE + "_SELECTION")
    projection = fields(selection["projection"], _PROJECTION, _CODE + "_SELECTION")
    require(all(map(_digest, projection.values())), _CODE + "_SELECTION")
    projection_pins = set(projection.values())
    require(selection["format"] == profile and selection[upstream_role] == approval["selection_sha256"]
            and len(projection_pins) == len(_PROJECTION) and projection_pins <= produced
            and projection_pins.isdisjoint(references), _CODE + "_SELECTION")
    projection_build = fields(decode(originals.read(projection["build"], limit=limits.bytes), limits),
                              ("format", "source_sha256", "build", "registry"), _CODE + "_PROJECTION")
    require(projection_build["format"] == scheme.prefix + "-readout-projection-build/1"
            and projection_build["source_sha256"] == projection["code"]
            and all(map(_digest, (projection_build["build"], projection_build["registry"]))),
            _CODE + "_PROJECTION")
    require(blocked.isdisjoint((projection_build["build"], projection_build["registry"])), _CODE + "_RESTRICTED")
    if expected_projection is not None:
        require((projection["code"], projection_build["build"], projection_build["registry"]) == expected_projection,
                _CODE + "_CURRENT_PROJECTION")
    inputs = _ReconstructionInputs(originals, upstream | projection_pins)
    authority_options = ({
        "trust": historical, "now": manifest["reviewed_at"], "max_age": approval["max_age"],
    } if authorized else {})
    _, prepare = scheme.load()
    registry, materials, support = prepare(selection_raw, adopted_sha256=selection_pin,
                                           attachments=inputs, unavailable=blocked, **authority_options)
    require(inputs.opened == inputs.pins and set(materials) == produced and support == manifest[support_role]
            and registry == originals.read(registry_pin)
            and all(raw == originals[material] for material, raw in materials.items()), _CODE + "_RECONSTRUCTION")
    originals.verify_remaining()
    evidence = {"publication_sha256": pin, "host_approval_sha256": approval_pin,
                "published_trust_sha256": historical_pin, "readout_selection_sha256": selection_pin,
                "upstream_capture_originals": sorted(upstream), "support_sha256": support}
    if authorized:
        require(review_authority is not None, _CODE + "_AUTHORITY")
        review_authority(approval, inputs, evidence, materials, support, blocked, current=current,
                         historical=historical, now=now, max_age=max_age)
    if replacement is not None:
        require(review_replacement is not None, _CODE + "_REPLACEMENT_PUBLICATION")
        evidence["producer_registry_sha256"] = registry_pin
        evidence.update(review_replacement(replacement, pin, evidence, current=current, historical=historical,
                                           now=now, max_age=max_age))
    return registry, materials, evidence
