"""Bounded, source-bound scientific module resolution and admission.

This slice resolves independently supplied, already parsed modules.  It does not
add import syntax, load files, execute code, or establish compilation or profile
qualification.  Every edge pins the exact module and original source identities,
its source-derived interface/effect identities, and a semantic version.  A
historical semantic version is admitted only through an exact, host-approved
adapter descriptor which cannot change the source, interface, or effects.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import re

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.profile_registry import ProfileRegistry
from scicert.language import syntax as ast
from scicert.policy.trust_snapshot import TrustSnapshot


MODULE_FORMAT = "scicert-language-module/0.1"
INTERFACE_FORMAT = "scicert-language-module-interface/0.1"
EFFECT_FORMAT = "scicert-language-module-effects/0.1"
DEPENDENCY_FORMAT = "scicert-language-module-dependency/0.1"
ADAPTER_FORMAT = "scicert-language-historical-adapter/0.1"
RESOLUTION_FORMAT = "scicert-language-module-resolution/0.1"
CURRENT_SEMANTIC_VERSION = "scicert-language-semantics/0.1"

_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_VERSION = re.compile(r"(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)")
_PATH_COMPONENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_AXIOM = re.compile(r"[A-Za-z][A-Za-z0-9_.]{0,127}")
_STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def _identity(document: dict[str, object]) -> str:
    return raw_digest(canonical(document))


def _digest(value: object, code: str) -> str:
    require(type(value) is str and _DIGEST.fullmatch(value) is not None, code)
    return value


def _version(value: object, code: str = "MODULE_VERSION") -> str:
    require(type(value) is str and len(value) <= 64 and _VERSION.fullmatch(value) is not None, code)
    require(all(int(part) <= 2**31 - 1 for part in value.split(".")), code)
    return value


def _semantic_version(value: object, code: str = "SEMANTIC_VERSION") -> str:
    require(
        type(value) is str and 1 <= len(value) <= 128
        and all(0x21 <= ord(character) <= 0x7E for character in value),
        code,
    )
    return value


def _path(value: object, code: str = "MODULE_PATH") -> tuple[str, ...]:
    require(
        type(value) is tuple and 1 <= len(value) <= 16
        and all(type(part) is str and _PATH_COMPONENT.fullmatch(part) is not None for part in value),
        code,
    )
    return value


def _sorted_digests(values: object, code: str) -> tuple[str, ...]:
    require(type(values) is tuple, code)
    for value in values:
        _digest(value, code)
    require(len(values) == len(set(values)), code, "duplicate identities are not accepted")
    require(tuple(sorted(values)) == values, code, "identities must be canonically sorted")
    return values


def _source_bound_module(module: ast.Module) -> ast.Module:
    require(type(module) is ast.Module, "MODULE_AST_REQUIRED")
    source = module.source
    require(type(source) is ast.SourceIdentity, "MODULE_SOURCE_REQUIRED")
    require(type(source.raw) is bytes and type(source.text) is str, "MODULE_SOURCE_TYPE")
    require(type(source.byte_length) is int and source.byte_length == len(source.raw), "MODULE_SOURCE_LENGTH")
    require(raw_digest(source.raw) == source.sha256, "MODULE_SOURCE_IDENTITY")
    try:
        reparsed = ast.parse_module(source.raw)
    except (ast.ParseError, TypeError, ValueError) as error:
        raise VerificationError("MODULE_SOURCE_BINDING", "original bytes do not parse") from error
    require(reparsed == module, "MODULE_SOURCE_BINDING", "parsed module differs from its original bytes")
    _path(module.module.path)
    _version(module.module.version)
    return module


def _annotation_export(annotation: ast.Annotation) -> dict[str, object]:
    if type(annotation) is ast.RealAnnotation:
        return {"kind": "Real"}
    if type(annotation) is ast.BoolAnnotation:
        return {"kind": "Bool"}
    if type(annotation) is ast.QuantityAnnotation:
        return {"kind": "Quantity", "unit": annotation.unit}
    if type(annotation) is ast.IntervalAnnotation:
        return {"kind": "Interval", "element": _annotation_export(annotation.element)}
    if type(annotation) is ast.ArrayAnnotation:
        return {"kind": "Array", "element": _annotation_export(annotation.element)}
    raise VerificationError("MODULE_INTERFACE_ANNOTATION")


@dataclass(frozen=True, slots=True)
class InterfaceEntry:
    name: str
    kind: str
    parameters: tuple[tuple[str, ast.Annotation], ...]
    result: ast.Annotation
    effects: tuple[str, ...]

    @classmethod
    def from_declaration(cls, declaration: ast.Declaration) -> InterfaceEntry:
        if type(declaration) is ast.FunctionDeclaration:
            kind = "function"
            parameters = tuple((item.name, item.annotation) for item in declaration.parameters)
            result = declaration.return_annotation
        elif type(declaration) is ast.LetDeclaration:
            kind, parameters, result = "let", (), declaration.annotation
        elif type(declaration) is ast.ScientificDeclaration:
            kind, parameters, result = declaration.kind, (), declaration.annotation
        else:
            raise VerificationError("MODULE_INTERFACE_DECLARATION")
        return cls(
            declaration.name, kind, parameters, result,
            tuple(sorted(item.name for item in declaration.effects)),
        )

    def export(self) -> dict[str, object]:
        return {
            "name": self.name,
            "kind": self.kind,
            "parameters": [
                {"name": name, "type": _annotation_export(annotation)}
                for name, annotation in self.parameters
            ],
            "result": _annotation_export(self.result),
            "effects": list(self.effects),
        }


@dataclass(frozen=True, slots=True)
class ModuleInterface:
    entries: tuple[InterfaceEntry, ...]

    def __post_init__(self) -> None:
        require(type(self.entries) is tuple, "MODULE_INTERFACE_ENTRIES")
        require(all(type(entry) is InterfaceEntry for entry in self.entries), "MODULE_INTERFACE_ENTRY")
        names = tuple(entry.name for entry in self.entries)
        require(tuple(sorted(names)) == names and len(names) == len(set(names)), "MODULE_INTERFACE_ORDER")

    @classmethod
    def from_module(cls, module: ast.Module) -> ModuleInterface:
        return cls(tuple(sorted(
            (InterfaceEntry.from_declaration(item) for item in module.declarations),
            key=lambda item: item.name,
        )))

    @property
    def sha256(self) -> str:
        return _identity(self.export())

    def export(self) -> dict[str, object]:
        return {"format": INTERFACE_FORMAT, "entries": [entry.export() for entry in self.entries]}


@dataclass(frozen=True, slots=True)
class HistoricalVersionAdapter:
    """An exact compatibility declaration, not an executable migration.

    ``preservation_evidence`` is pinned but not proved by this module.  The host
    must separately approve the adapter identity before resolution accepts it.
    """

    historical_module: str
    historical_source: str
    from_semantic_version: str
    to_semantic_version: str
    interface_sha256: str
    effect_sha256: str
    preservation_evidence: str

    def __post_init__(self) -> None:
        _digest(self.historical_module, "ADAPTER_MODULE_IDENTITY")
        _digest(self.historical_source, "ADAPTER_SOURCE_IDENTITY")
        _semantic_version(self.from_semantic_version, "ADAPTER_SEMANTIC_VERSION")
        _semantic_version(self.to_semantic_version, "ADAPTER_SEMANTIC_VERSION")
        require(self.from_semantic_version != self.to_semantic_version, "ADAPTER_SEMANTIC_VERSION")
        _digest(self.interface_sha256, "ADAPTER_INTERFACE_IDENTITY")
        _digest(self.effect_sha256, "ADAPTER_EFFECT_IDENTITY")
        _digest(self.preservation_evidence, "ADAPTER_EVIDENCE_IDENTITY")

    @property
    def identity(self) -> str:
        return _identity(self.export())

    def export(self) -> dict[str, object]:
        return {
            "format": ADAPTER_FORMAT,
            "historical_module": self.historical_module,
            "historical_source": self.historical_source,
            "from_semantic_version": self.from_semantic_version,
            "to_semantic_version": self.to_semantic_version,
            "interface_sha256": self.interface_sha256,
            "effect_sha256": self.effect_sha256,
            "preservation_evidence": self.preservation_evidence,
            "relation": "exact-semantics-preserved",
        }


@dataclass(frozen=True, slots=True)
class DependencyDeclaration:
    path: tuple[str, ...]
    version: str
    module_sha256: str
    source_sha256: str
    interface_sha256: str
    effect_sha256: str
    semantic_version: str
    adapter: HistoricalVersionAdapter | None = None
    pinning: str = "explicit"

    def __post_init__(self) -> None:
        _path(self.path, "DEPENDENCY_PATH")
        _version(self.version, "DEPENDENCY_VERSION")
        _digest(self.module_sha256, "DEPENDENCY_MODULE_IDENTITY")
        _digest(self.source_sha256, "DEPENDENCY_SOURCE_IDENTITY")
        _digest(self.interface_sha256, "DEPENDENCY_INTERFACE_IDENTITY")
        _digest(self.effect_sha256, "DEPENDENCY_EFFECT_IDENTITY")
        _semantic_version(self.semantic_version, "DEPENDENCY_SEMANTIC_VERSION")
        require(self.adapter is None or type(self.adapter) is HistoricalVersionAdapter, "DEPENDENCY_ADAPTER")
        require(self.pinning in {"explicit", "resolver-supplied-import"}, "DEPENDENCY_PINNING")
        require(self.pinning == "explicit" or self.adapter is None, "DEPENDENCY_ADAPTER")

    @classmethod
    def for_module(
        cls, module: ModuleArtifact, *, semantic_version: str | None = None,
        adapter: HistoricalVersionAdapter | None = None,
    ) -> DependencyDeclaration:
        require(type(module) is ModuleArtifact, "MODULE_ARTIFACT_REQUIRED")
        return cls(
            module.path, module.version, module.identity, module.source_sha256,
            module.interface.sha256, module.effect_sha256,
            module.semantic_version if semantic_version is None else semantic_version,
            adapter,
        )

    @classmethod
    def for_import(
        cls, declaration: ast.ImportDeclaration, module: ModuleArtifact,
    ) -> DependencyDeclaration:
        """Pin a parsed path/version import to one exact supplied candidate."""
        require(type(declaration) is ast.ImportDeclaration, "IMPORT_DECLARATION_REQUIRED")
        require(type(module) is ModuleArtifact, "MODULE_ARTIFACT_REQUIRED")
        require(declaration.path == module.path, "IMPORT_PATH_MISMATCH")
        require(declaration.version == module.version, "IMPORT_VERSION_MISMATCH")
        return cls(
            module.path, module.version, module.identity, module.source_sha256,
            module.interface.sha256, module.effect_sha256, module.semantic_version,
            pinning="resolver-supplied-import",
        )

    @property
    def key(self) -> tuple[tuple[str, ...], str]:
        return self.path, self.version

    def export(self) -> dict[str, object]:
        return {
            "format": DEPENDENCY_FORMAT,
            "path": list(self.path),
            "version": self.version,
            "module_sha256": self.module_sha256,
            "source_sha256": self.source_sha256,
            "interface_sha256": self.interface_sha256,
            "effect_sha256": self.effect_sha256,
            "semantic_version": self.semantic_version,
            "adapter": None if self.adapter is None else self.adapter.export(),
            "adapter_identity": None if self.adapter is None else self.adapter.identity,
            "pinning": self.pinning,
        }


@dataclass(frozen=True, slots=True)
class ModuleArtifact:
    module: ast.Module
    interface: ModuleInterface
    dependencies: tuple[DependencyDeclaration, ...] = ()
    semantic_version: str = CURRENT_SEMANTIC_VERSION
    proof_obligations: tuple[str, ...] = ()
    profile_dependencies: tuple[str, ...] = ()
    axioms: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        _source_bound_module(self.module)
        _semantic_version(self.semantic_version)
        require(type(self.interface) is ModuleInterface, "MODULE_INTERFACE_REQUIRED")
        require(self.interface == ModuleInterface.from_module(self.module), "MODULE_INTERFACE_BINDING")
        require(type(self.dependencies) is tuple, "MODULE_DEPENDENCIES")
        require(all(type(item) is DependencyDeclaration for item in self.dependencies), "MODULE_DEPENDENCY")
        expected = tuple(sorted(self.dependencies, key=lambda item: (item.path, item.version, item.module_sha256)))
        require(self.dependencies == expected, "MODULE_DEPENDENCY_ORDER")
        paths = [item.path for item in self.dependencies]
        require(len(paths) == len(set(paths)), "DUPLICATE_DEPENDENCY")
        _sorted_digests(self.proof_obligations, "PROOF_OBLIGATIONS")
        _sorted_digests(self.profile_dependencies, "MODULE_PROFILE_DEPENDENCIES")
        require(type(self.axioms) is tuple, "MODULE_AXIOMS")
        require(all(type(item) is str and _AXIOM.fullmatch(item) is not None for item in self.axioms), "MODULE_AXIOM")
        require(tuple(sorted(set(self.axioms))) == self.axioms, "MODULE_AXIOM_ORDER")

    @property
    def path(self) -> tuple[str, ...]:
        return self.module.module.path

    @property
    def version(self) -> str:
        return self.module.module.version

    @property
    def key(self) -> tuple[tuple[str, ...], str]:
        return self.path, self.version

    @property
    def source_sha256(self) -> str:
        return self.module.source.sha256

    @property
    def effects(self) -> tuple[str, ...]:
        return tuple(sorted({effect for entry in self.interface.entries for effect in entry.effects}))

    @property
    def effect_sha256(self) -> str:
        return _identity({"format": EFFECT_FORMAT, "effects": list(self.effects)})

    @property
    def identity(self) -> str:
        return _identity(self.export())

    def export(self) -> dict[str, object]:
        return {
            "format": MODULE_FORMAT,
            "language_version": self.module.language_version,
            "path": list(self.path),
            "version": self.version,
            "source_sha256": self.source_sha256,
            "source_byte_length": self.module.source.byte_length,
            "semantic_version": self.semantic_version,
            "interface": self.interface.export(),
            "interface_sha256": self.interface.sha256,
            "effects": list(self.effects),
            "effect_sha256": self.effect_sha256,
            "dependencies": [item.export() for item in self.dependencies],
            "proof_obligations": list(self.proof_obligations),
            "profile_dependencies": list(self.profile_dependencies),
            "axioms": list(self.axioms),
        }


def describe_module(
    module: ast.Module, *, dependencies: tuple[DependencyDeclaration, ...] = (),
    supplied_modules: tuple[ModuleArtifact, ...] = (),
    semantic_version: str = CURRENT_SEMANTIC_VERSION,
    proof_obligations: tuple[str, ...] = (), profile_dependencies: tuple[str, ...] = (),
    axioms: tuple[str, ...] = (),
) -> ModuleArtifact:
    """Bind a parsed module and fully pin its explicit and source imports.

    Source syntax supplies only path/version.  A unique exact candidate must be
    supplied independently here; no candidate means the import remains dangling
    and cannot be admitted.  Candidate source/interface/effect/semantic hashes
    are copied into the ordinary dependency declaration checked by the resolver.
    """
    require(type(module) is ast.Module, "MODULE_AST_REQUIRED")
    require(type(dependencies) is tuple and type(supplied_modules) is tuple, "MODULE_DEPENDENCIES")
    require(all(type(item) is ModuleArtifact for item in supplied_modules), "MODULE_ARTIFACT_REQUIRED")
    imported: list[DependencyDeclaration] = []
    for declaration in module.imports:
        candidates = [
            candidate for candidate in supplied_modules
            if candidate.path == declaration.path and candidate.version == declaration.version
        ]
        require(bool(candidates), "DANGLING_DEPENDENCY", ".".join(declaration.path))
        require(len(candidates) == 1, "IMPORT_CONFLICT", ".".join(declaration.path))
        imported.append(DependencyDeclaration.for_import(declaration, candidates[0]))
    combined = tuple(sorted(
        (*dependencies, *imported),
        key=lambda item: (item.path, item.version, item.module_sha256),
    ))
    return ModuleArtifact(
        module, ModuleInterface.from_module(module), combined, semantic_version,
        proof_obligations, profile_dependencies, axioms,
    )


@dataclass(frozen=True, slots=True)
class ResolutionLimits:
    max_modules: int = 128
    max_dependencies: int = 512
    max_depth: int = 64
    max_source_bytes: int = 1_000_000
    max_total_source_bytes: int = 8_000_000
    max_interface_entries: int = 1_024
    max_proof_obligations: int = 256

    def __post_init__(self) -> None:
        for name in self.__slots__:
            value = getattr(self, name)
            require(type(value) is int and value > 0, "RESOURCE_LIMIT", name)


@dataclass(frozen=True, slots=True)
class AdmissionPolicy:
    allowed_effects: frozenset[str] = frozenset({"pure"})
    allowed_semantic_versions: frozenset[str] = frozenset({CURRENT_SEMANTIC_VERSION})
    allowed_language_versions: frozenset[str] = frozenset({ast.LANGUAGE_VERSION})
    allowed_axioms: frozenset[str] = _STANDARD_AXIOMS
    approved_adapters: frozenset[str] = frozenset()
    required_proof_obligations: frozenset[str] = frozenset()

    def __post_init__(self) -> None:
        for name in (
            "allowed_effects", "allowed_semantic_versions", "allowed_language_versions",
            "allowed_axioms", "approved_adapters", "required_proof_obligations",
        ):
            require(type(getattr(self, name)) is frozenset, "ADMISSION_POLICY", name)
        require(self.allowed_effects <= ast.EFFECT_NAMES, "ADMISSION_EFFECTS")
        require(bool(self.allowed_semantic_versions), "ADMISSION_SEMANTIC_VERSIONS")
        for value in self.allowed_semantic_versions:
            _semantic_version(value, "ADMISSION_SEMANTIC_VERSION")
        for value in self.allowed_language_versions:
            _semantic_version(value, "ADMISSION_LANGUAGE_VERSION")
        require(all(type(item) is str and _AXIOM.fullmatch(item) is not None for item in self.allowed_axioms), "ADMISSION_AXIOMS")
        for value in self.approved_adapters:
            _digest(value, "ADMISSION_ADAPTER_IDENTITY")
        for value in self.required_proof_obligations:
            _digest(value, "ADMISSION_PROOF_OBLIGATION")

    def export(self) -> dict[str, object]:
        return {
            "allowed_effects": sorted(self.allowed_effects),
            "allowed_semantic_versions": sorted(self.allowed_semantic_versions),
            "allowed_language_versions": sorted(self.allowed_language_versions),
            "allowed_axioms": sorted(self.allowed_axioms),
            "approved_adapters": sorted(self.approved_adapters),
            "required_proof_obligations": sorted(self.required_proof_obligations),
        }


@dataclass(frozen=True, slots=True)
class ResolvedDependency:
    importer: str | None
    declaration: DependencyDeclaration
    resolved_module: str

    def export(self) -> dict[str, object]:
        return {
            "importer": self.importer,
            "dependency": self.declaration.export(),
            "resolved_module": self.resolved_module,
        }


@dataclass(frozen=True, slots=True)
class ModuleResolution:
    modules: tuple[ModuleArtifact, ...]
    roots: tuple[DependencyDeclaration, ...]
    edges: tuple[ResolvedDependency, ...]
    policy: AdmissionPolicy
    trust_snapshot: str | None

    @property
    def effects(self) -> tuple[str, ...]:
        return tuple(sorted({effect for module in self.modules for effect in module.effects}))

    @property
    def proof_obligations(self) -> tuple[str, ...]:
        return tuple(sorted({item for module in self.modules for item in module.proof_obligations}))

    @property
    def profile_dependencies(self) -> tuple[str, ...]:
        return tuple(sorted({item for module in self.modules for item in module.profile_dependencies}))

    @property
    def identity(self) -> str:
        return _identity(self.export(include_identity=False))

    def export(self, *, include_identity: bool = True) -> dict[str, object]:
        document: dict[str, object] = {
            "format": RESOLUTION_FORMAT,
            "roots": [item.export() for item in self.roots],
            "modules": [item.export() for item in self.modules],
            "module_identities": [item.identity for item in self.modules],
            "edges": [item.export() for item in self.edges],
            "effects": list(self.effects),
            "proof_obligations": list(self.proof_obligations),
            "proof_obligation_status": "PINNED_NOT_DISCHARGED",
            "profile_dependencies": list(self.profile_dependencies),
            "policy": self.policy.export(),
            "trust_snapshot": self.trust_snapshot,
            "scope": "module-resolution-admission-only",
            "qualification_status": "NOT_QUALIFIED",
            "source_import_syntax": "PATH_VERSION_WITH_RESOLVER_SUPPLIED_IDENTITY_PINS",
            "filesystem_or_package_discovery": False,
            "runtime_loading": False,
            "verified_compilation": False,
        }
        if include_identity:
            document["identity"] = self.identity
        return document


def _module_sort_key(module: ModuleArtifact) -> tuple[object, ...]:
    return module.path, module.version, module.source_sha256, module.identity


def _dependency_sort_key(dependency: DependencyDeclaration) -> tuple[object, ...]:
    return dependency.path, dependency.version, dependency.module_sha256, dependency.source_sha256


def _cycle(stack: list[tuple[tuple[str, ...], str]], key: tuple[tuple[str, ...], str]) -> VerificationError:
    start = stack.index(key) if key in stack else 0
    chain = [*stack[start:], key]
    text = " -> ".join(f"{'.'.join(path)}@{version}" for path, version in chain)
    return VerificationError("MODULE_CYCLE", text)


def resolve_modules(
    modules: tuple[ModuleArtifact, ...] | list[ModuleArtifact],
    roots: tuple[DependencyDeclaration, ...] | list[DependencyDeclaration],
    *, limits: ResolutionLimits = ResolutionLimits(),
    policy: AdmissionPolicy = AdmissionPolicy(),
    profile_registry: ProfileRegistry | None = None,
    trust: TrustSnapshot | None = None,
) -> ModuleResolution:
    """Resolve and admit one deterministic dependency-first closure.

    Exactly one version of a path may occur in the selected closure.  Supplied
    modules outside that closure are indexed but do not grant effects, axioms,
    profiles, or semantic versions.  All failures raise ``VerificationError``.
    """
    require(type(limits) is ResolutionLimits and type(policy) is AdmissionPolicy, "RESOLUTION_CONFIGURATION")
    require(type(modules) in (tuple, list) and type(roots) in (tuple, list), "RESOLUTION_INPUT")
    require(all(type(item) is ModuleArtifact for item in modules), "MODULE_ARTIFACT_REQUIRED")
    require(all(type(item) is DependencyDeclaration for item in roots), "ROOT_DEPENDENCY_REQUIRED")
    require(bool(roots), "ROOT_DEPENDENCY_REQUIRED")
    require(len(modules) <= limits.max_modules, "RESOURCE_LIMIT", "module count")
    require(len(roots) <= limits.max_dependencies, "RESOURCE_LIMIT", "root dependency count")
    require(profile_registry is None or isinstance(profile_registry, ProfileRegistry), "PROFILE_REGISTRY_REQUIRED")
    require(trust is None or type(trust) is TrustSnapshot, "TRUST_SNAPSHOT_REQUIRED")
    require((profile_registry is None) == (trust is None), "PROFILE_ADMISSION_CONTEXT")

    ordered_input = sorted(modules, key=_module_sort_key)
    index: dict[tuple[tuple[str, ...], str], ModuleArtifact] = {}
    dependency_count = len(roots)
    total_source_bytes = 0
    for module in ordered_input:
        previous = index.get(module.key)
        if previous is not None:
            require(previous.identity != module.identity, "DUPLICATE_MODULE", ".".join(module.path))
            raise VerificationError("MODULE_CONFLICT", ".".join(module.path))
        index[module.key] = module
        dependency_count += len(module.dependencies)
        require(dependency_count <= limits.max_dependencies, "RESOURCE_LIMIT", "dependency count")
        total_source_bytes += module.module.source.byte_length
        require(total_source_bytes <= limits.max_total_source_bytes, "RESOURCE_LIMIT", "total source bytes")
        require(module.module.source.byte_length <= limits.max_source_bytes, "RESOURCE_LIMIT", "source bytes")
        require(len(module.interface.entries) <= limits.max_interface_entries, "RESOURCE_LIMIT", "interface entries")
        require(len(module.proof_obligations) <= limits.max_proof_obligations, "RESOURCE_LIMIT", "proof obligations")

    ordered_roots = tuple(sorted(roots, key=_dependency_sort_key))
    root_paths = [item.path for item in ordered_roots]
    require(len(root_paths) == len(set(root_paths)), "DUPLICATE_DEPENDENCY", "root")

    selected: dict[tuple[str, ...], tuple[tuple[str, ...], str]] = {}
    states: dict[tuple[tuple[str, ...], str], int] = {}
    ordered: list[ModuleArtifact] = []
    edges: list[ResolvedDependency] = []
    stack: list[tuple[tuple[str, ...], str]] = []

    def match(dependency: DependencyDeclaration) -> tuple[ModuleArtifact, HistoricalVersionAdapter | None]:
        key = dependency.key
        if key in stack:
            raise _cycle(stack, key)
        require(key in index, "DANGLING_DEPENDENCY", f"{'.'.join(dependency.path)}@{dependency.version}")
        module = index[key]
        require(module.identity == dependency.module_sha256, "DEPENDENCY_MODULE_IDENTITY", ".".join(dependency.path))
        require(module.source_sha256 == dependency.source_sha256, "DEPENDENCY_SOURCE_IDENTITY", ".".join(dependency.path))
        require(module.interface.sha256 == dependency.interface_sha256, "DEPENDENCY_INTERFACE_IDENTITY", ".".join(dependency.path))
        require(module.effect_sha256 == dependency.effect_sha256, "DEPENDENCY_EFFECT_IDENTITY", ".".join(dependency.path))
        require(dependency.semantic_version in policy.allowed_semantic_versions, "SEMANTIC_VERSION_NOT_ADMITTED")
        adapter = dependency.adapter
        if module.semantic_version == dependency.semantic_version:
            require(adapter is None, "HISTORICAL_ADAPTER_NOT_REQUIRED")
            return module, None
        require(adapter is not None, "SEMANTIC_VERSION_MISMATCH", ".".join(dependency.path))
        require(adapter.identity in policy.approved_adapters, "HISTORICAL_ADAPTER_NOT_APPROVED", adapter.identity)
        require(adapter.historical_module == module.identity, "ADAPTER_MODULE_IDENTITY")
        require(adapter.historical_source == module.source_sha256, "ADAPTER_SOURCE_IDENTITY")
        require(adapter.from_semantic_version == module.semantic_version, "ADAPTER_SOURCE_SEMANTIC_VERSION")
        require(adapter.to_semantic_version == dependency.semantic_version, "ADAPTER_TARGET_SEMANTIC_VERSION")
        require(adapter.interface_sha256 == module.interface.sha256, "ADAPTER_INTERFACE_IDENTITY")
        require(adapter.effect_sha256 == module.effect_sha256, "ADAPTER_EFFECT_IDENTITY")
        return module, adapter

    def visit(module: ModuleArtifact, depth: int) -> None:
        key = module.key
        if states.get(key) == 2:
            return
        if key in stack:
            raise _cycle(stack, key)
        require(depth <= limits.max_depth, "DEPTH_LIMIT", ".".join(module.path))
        previous = selected.get(module.path)
        require(previous is None or previous == key, "MODULE_VERSION_CONFLICT", ".".join(module.path))
        require(module.module.language_version in policy.allowed_language_versions, "LANGUAGE_VERSION_NOT_ADMITTED")
        require(set(module.effects) <= policy.allowed_effects, "EFFECT_NOT_ADMITTED", ".".join(module.path))
        require(set(module.axioms) <= policy.allowed_axioms, "AXIOM_NOT_ADMITTED", ".".join(module.path))

        selected[module.path] = key
        states[key] = 1
        stack.append(key)
        for dependency in module.dependencies:
            dependency_module, _ = match(dependency)
            visit(dependency_module, depth + 1)
            edges.append(ResolvedDependency(module.identity, dependency, dependency_module.identity))
        stack.pop()
        states[key] = 2
        ordered.append(module)

    for root in ordered_roots:
        module, _ = match(root)
        visit(module, 1)
        edges.append(ResolvedDependency(None, root, module.identity))

    closure_obligations = {item for module in ordered for item in module.proof_obligations}
    require(policy.required_proof_obligations <= closure_obligations, "MISSING_PROOF_OBLIGATION")
    profiles = sorted({item for module in ordered for item in module.profile_dependencies})
    if profiles:
        require(profile_registry is not None and trust is not None, "PROFILE_ADMISSION_REQUIRED")
        for identity in profiles:
            ProfileRegistry.require_active(profile_registry, identity, trust)

    unique_edges = {(edge.importer, edge.declaration, edge.resolved_module): edge for edge in edges}
    ordered_edges = tuple(sorted(
        unique_edges.values(),
        key=lambda edge: (
            "" if edge.importer is None else edge.importer,
            _dependency_sort_key(edge.declaration), edge.resolved_module,
        ),
    ))
    return ModuleResolution(
        tuple(ordered), ordered_roots, ordered_edges, policy,
        None if trust is None else trust.identity(),
    )


__all__ = [
    "ADAPTER_FORMAT", "CURRENT_SEMANTIC_VERSION", "DEPENDENCY_FORMAT", "EFFECT_FORMAT",
    "INTERFACE_FORMAT", "MODULE_FORMAT", "RESOLUTION_FORMAT", "AdmissionPolicy",
    "DependencyDeclaration", "HistoricalVersionAdapter", "InterfaceEntry", "ModuleArtifact",
    "ModuleInterface", "ModuleResolution", "ResolutionLimits", "ResolvedDependency",
    "describe_module", "resolve_modules",
]
