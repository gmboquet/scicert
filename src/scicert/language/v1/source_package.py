"""Content-pinned, out-of-tree SciCert source packages.

Publish the bytes returned by author_manifest. A consumer supplies an independent
digest of that manifest and explicit source search roots to load_source_package.
The returned package contains an immutable snapshot of the library root and all
reachable source modules. Their names, exact versions, import edges, byte hashes,
and any installed scientific package interfaces are bound by the manifest.
Loading performs source resolution only.
"""
from __future__ import annotations

from dataclasses import dataclass, field

from scicert.campaign.admission import PublicAdmissionAdapter
from scicert.core.codec import canonical, raw_digest

from . import modules
from .ast import LanguageError
from .parser import parse

FORMAT = "scicert-source-package/1"


def _manifest(resolution):
    lock = resolution.lock
    return {"format": FORMAT, "root": lock["root"], "modules": lock["modules"],
            "module_lock_sha256": modules.digest(lock)}


def _document(manifest, expected_digest):
    if type(manifest) is not bytes or len(manifest) > modules.MAX_LOCK_BYTES:
        raise LanguageError("SOURCE_PACKAGE_MANIFEST", "supply bounded original manifest bytes")
    if type(expected_digest) is not str or modules.source_digest(manifest) != expected_digest:
        raise LanguageError("SOURCE_PACKAGE_DIGEST",
                            "Restore the exact manifest bytes selected by the host, including whitespace. "
                            "A reconstructed module lock digest cannot replace the manifest pin.")
    doc = modules._artifact_document(manifest, label="source package manifest")
    if doc.get("format") != FORMAT:
        raise LanguageError("SOURCE_PACKAGE_MANIFEST",
                            f"Expected {FORMAT}. Preserve the original manifest with its reader. "
                            "Author a separate manifest from the original sources and obtain a fresh selection.")
    if (set(doc) != {"format", "root", "modules", "module_lock_sha256"}
            or type(doc["root"]) is not dict or set(doc["root"]) != {"name", "version", "source_sha256"}
            or type(doc["modules"]) is not list or not 1 <= len(doc["modules"]) <= modules.MAX_MODULES):
        raise LanguageError("SOURCE_PACKAGE_MANIFEST", "expected a versioned source package and complete module inventory")
    modules.ModuleIdentity(**doc["root"])
    if (type(doc["module_lock_sha256"]) is not str
            or not modules._DIGEST.fullmatch(doc["module_lock_sha256"])):
        raise LanguageError("SOURCE_PACKAGE_CLOSURE",
                            "Restore the complete module lock identity from the selected manifest.")
    return doc


def _compare_manifest(doc, resolution):
    rebuilt = _manifest(resolution)
    if modules._canonical_artifact(doc) != modules._canonical_artifact(rebuilt):
        raise LanguageError("SOURCE_PACKAGE_CLOSURE",
                            "Cannot reuse this package because " + modules._closure_difference(doc, rebuilt) +
                            ". Restore the selected sources and interfaces or obtain a new package selection.")


def author_manifest(name, version, *, search_roots):
    """Resolve a library from explicit local roots and return its reproducible manifest bytes."""
    resolution = modules.ModuleLoader(search_roots).load_module(name, version)
    return modules._canonical_artifact(_manifest(resolution))


@dataclass(frozen=True, slots=True)
class SourcePackage:
    """Original bytes in dependency-first order. The library's public entry module is last."""
    manifest: bytes = field(repr=False)
    expected_digest: str
    sources: tuple[bytes, ...] = field(repr=False)

    def __post_init__(self):
        self.validate()

    def validate(self):
        """Recheck the source snapshot and any current installed interfaces against the independent pin."""
        doc = _document(self.manifest, self.expected_digest)
        if (type(self.sources) is not tuple or not 1 <= len(self.sources) <= modules.MAX_MODULES
                or any(type(raw) is not bytes for raw in self.sources)):
            raise LanguageError("SOURCE_PACKAGE_SOURCES", "supply the bounded original source closure")
        actual = modules.resolve(self.sources[-1], self.sources[:-1])
        _compare_manifest(doc, actual)
        if (tuple(row.source_sha256 for row in actual.dependency_order)
                != tuple(modules.source_digest(raw) for raw in self.sources)):
            raise LanguageError("SOURCE_PACKAGE_CLOSURE",
                                "Restore the dependency-first source order with the package entry module last.")

    @property
    def root_source(self):
        return self.sources[-1]

    @property
    def dependencies(self):
        """Dependency sources when using the package's own root as a study."""
        return self.sources[:-1]

    @property
    def identity(self):
        root = _document(self.manifest, self.expected_digest)["root"]
        return {"name": root["name"], "version": root["version"], "manifest_sha256": self.expected_digest}

    def __iter__(self):
        """Use all sources as original dependency bytes for a consumer module."""
        self.validate()
        return iter(self.sources)


def load_source_package(manifest, *, expected_digest, search_roots):
    """Read the published graph by exact name and version and verify its externally pinned manifest."""
    doc = _document(manifest, expected_digest)
    loader = modules.ModuleLoader(search_roots)
    resolution = loader.load_module(doc["root"]["name"], doc["root"]["version"])
    _compare_manifest(doc, resolution)
    # Re-read through the same rooted loader. The constructor compares the
    # captured bytes and the second graph against the manifest, so an edit
    # between these reads cannot silently replace a dependency.
    sources = tuple(loader._find(row.name, row.version)[0] for row in resolution.dependency_order[:-1])
    return SourcePackage(manifest, expected_digest, (*sources, resolution.root.source))


def host_build_artifact():
    """Original artifact for the profile build field of an interpreted source-package release."""
    from .scientific import _unchanged_checker_build
    return canonical({"format": "scicert-source-package-host/1", "scicert_build": _unchanged_checker_build()})


@dataclass(frozen=True, slots=True)
class SourcePackagePolicy:
    """Host selection of signed method/profile bindings for all external source libraries in a study."""
    adapter: PublicAdmissionAdapter
    bindings: tuple[str, ...]

    def __post_init__(self):
        if (type(self.adapter) is not PublicAdmissionAdapter or type(self.bindings) is not tuple
                or not 1 <= len(self.bindings) <= modules.MAX_MODULES
                or any(type(pin) is not str or not modules._DIGEST.fullmatch(pin) for pin in self.bindings)
                or len(set(self.bindings)) != len(self.bindings)):
            raise LanguageError("SOURCE_PACKAGE_POLICY", "supply a host admission adapter and distinct binding digests")

    def authorize(self, roster):
        reviewed = PublicAdmissionAdapter.reviewed_package_sources(self.adapter, self.bindings)
        if set(reviewed) != {entry["manifest_sha256"] for entry in roster}:
            raise LanguageError("SOURCE_PACKAGE_ADMISSION", "the source packages differ from the host's reviewed selection")
        installed = raw_digest(host_build_artifact())
        if any(review["build_artifact"] != installed for review in reviewed.values()):
            raise LanguageError("SOURCE_PACKAGE_BUILD", "the installed SciCert implementation differs from the reviewed build")
        return [{**entry, "admission": reviewed[entry["manifest_sha256"]]} for entry in roster]


def _package_inputs(packages, dependencies, *, root_source=None, policy=None):
    """Merge exact shared modules, while retaining each separately selected manifest identity."""
    if isinstance(dependencies, (str, bytes)) or isinstance(packages, (str, bytes, SourcePackage)):
        raise LanguageError("SOURCE_PACKAGE_INPUTS", "supply source packages and original dependency bytes as separate iterables")
    roster, sources = {}, {}
    total = 0

    def add(raw, *, require_covered=False):
        nonlocal total
        if type(raw) is not bytes or len(raw) > modules.MAX_SOURCE_BYTES:
            raise LanguageError("MODULE_RESOURCE_LIMIT", "expected a bounded original source file")
        if raw == root_source:
            return
        module = parse(raw)
        key = module.name, module.version
        if key in sources:
            if sources[key] != raw:
                raise LanguageError("MODULE_IDENTITY_CONFLICT", f"conflicting sources for {module.name}@{module.version}")
            return
        if require_covered:
            raise LanguageError("SOURCE_PACKAGE_UNREVIEWED_MODULE", f"{module.name}@{module.version} is outside the reviewed packages")
        total += len(raw)
        if len(sources) + 1 >= modules.MAX_MODULES or total > modules.MAX_TOTAL_BYTES:
            raise LanguageError("MODULE_RESOURCE_LIMIT", "combined source packages exceed the consumer module budget")
        sources[key] = raw

    for count, package in enumerate(packages, 1):
        if count > modules.MAX_MODULES or type(package) is not SourcePackage:
            raise LanguageError("SOURCE_PACKAGE_INPUTS", "supply locally loaded, content-pinned source packages")
        identity = package.identity
        key = identity["name"], identity["version"]
        if key in roster:
            if roster[key] != identity:
                raise LanguageError("SOURCE_PACKAGE_CONFLICT", f"conflicting package pins for {key[0]}@{key[1]}")
            continue
        roster[key] = identity
        for raw in package:
            add(raw)
    for count, raw in enumerate(dependencies, 1):
        if count >= modules.MAX_MODULES:
            raise LanguageError("MODULE_RESOURCE_LIMIT", "too many explicit dependency files")
        add(raw, require_covered=policy is not None)
    ordered = [roster[key] for key in sorted(roster)]
    if policy is not None:
        if type(policy) is not SourcePackagePolicy:
            raise LanguageError("SOURCE_PACKAGE_POLICY", "supply a host-selected source package policy")
        ordered = policy.authorize(ordered)
    return tuple(sources[key] for key in sorted(sources)), ordered


def package_dependencies(*packages, dependencies=()):
    """Merge snapshots for existing compiler APIs, deduplicating identical shared modules."""
    return _package_inputs(packages, dependencies)[0]


__all__ = ["FORMAT", "SourcePackage", "SourcePackagePolicy", "author_manifest", "host_build_artifact",
           "load_source_package", "package_dependencies"]
