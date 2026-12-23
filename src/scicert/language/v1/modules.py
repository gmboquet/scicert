"""Deterministic local modules and scope-preserving source-tree linking.

``resolve`` remains byte-only: only explicitly supplied source bytes participate.
``ModuleLoader`` is the separate opt-in filesystem boundary and reads solely from
explicit search roots. Neither route performs network requests, foreign execution,
or scientific qualification. Locks bind original sources and the linked-tree
transformation; they are not proofs of semantic preservation.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
from typing import Iterable

from .ast import LanguageError, Module, Node, Span, export
from .parser import parse
from .types import NUMERIC


_PACKAGE_PREFIX = "scicert.packages."
LOCK_FORMAT = 'scicert-v1-local-module-lock/1'
MODULE_IDENTITY_FORMAT = 'scicert-v1-module-identity/1'
MAX_MODULES = 128
MAX_SOURCE_BYTES = 1_000_000
MAX_TOTAL_BYTES = 4_000_000
MAX_LOCK_BYTES = 16_000_000
MAX_LINKED_DECLARATIONS = 16_384
_MODULE_PART = re.compile(r'[A-Za-z_][A-Za-z_0-9]*\Z')
_FILE_VERSION = re.compile(r'[A-Za-z0-9][A-Za-z0-9._-]{0,63}\Z')
_DIGEST = re.compile(r'sha256:[0-9a-f]{64}\Z')
# Validate original declarations before alpha-renaming. Otherwise an imported
# declaration could impersonate a primitive and lose that violation in linking.
# Keep this ingress check independent of checker.py to avoid a module cycle.
RESERVED_NAMES = frozenset(NUMERIC | {
    'Bool', 'String', 'Array', 'Vector', 'Tensor', 'Quantity', 'AffinePoint', 'Complex', 'Type', 'Function', 'GenericFunction', 'Record',
    'Proposition', 'AssumptionSet', 'ClaimTarget', 'Evidence',
    'weighted_composition', 'interval_distance', 'weighted_quantile', 'weighted_crps', 'weighted_crps_bounds',
    'sqrt_bounds', 'norm_bounds', 'energy_score_bounds', 'log_bounds', 'exp_bounds', 'log_mixture_bounds',
    'bootstrap_mean_bounds', 'select_where', 'oscillator_bounds', 'replace_fields',
    'range', 'len', 'sum', 'mean', 'min', 'max', 'abs', 'affine_point', 'point_coordinate',
    'complex', 'conjugate', 'real_part', 'imag_part', 'norm_squared', 'same_phase',
    'QuantityProduct', 'QuantityRatio', 'quantity_of', 'magnitude_in',
    'proposition', 'assumption_set', 'claim_target', 'evidence', 'formal_evidence_matches',
})


def digest(value):
    return 'sha256:' + sha256(json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()


def source_digest(source):
    """Return the canonical identity of exact source bytes, never a host path."""
    if type(source) is not bytes:
        raise TypeError('module source must be bytes')
    return 'sha256:' + sha256(source).hexdigest()


def _error(code, message, node=None, *, source_sha256=None):
    error = LanguageError(code, message, node.span if node else Span())
    if source_sha256 is not None:
        error.source_sha256 = source_sha256
    raise error


def _parse_module_source(raw):
    try:
        return parse(raw)
    except LanguageError as error:
        if len(raw) <= MAX_SOURCE_BYTES:
            error.source_sha256 = source_digest(raw)
        raise


def _name_parts(name):
    if type(name) is not str:
        _error('MODULE_NAME', 'module name must be a qualified source identifier')
    parts = tuple(name.split('.'))
    if not 1 <= len(parts) <= 32 or any(_MODULE_PART.fullmatch(part) is None for part in parts):
        _error('MODULE_NAME', 'module name must have 1 to 32 source identifier components')
    return parts


@dataclass(frozen=True)
class ModuleIdentity:
    """Path-independent, source-pinned identity of one parsed module."""

    name: str
    version: str
    source_sha256: str
    language: str = '1.0'

    def __post_init__(self):
        _name_parts(self.name)
        if type(self.version) is not str:
            _error('MODULE_VERSION', 'module version must be a nonempty bounded string')
        try:
            version_bytes = self.version.encode('utf-8')
        except UnicodeError:
            _error('MODULE_VERSION', 'module version must contain Unicode scalar values')
        if not 1 <= len(version_bytes) <= 256:
            _error('MODULE_VERSION', 'module version must be a nonempty bounded string')
        if any(ord(character) < 32 or ord(character) == 127 for character in self.version):
            _error('MODULE_VERSION', 'module version cannot contain control characters')
        if self.language != '1.0':
            _error('UNSUPPORTED_LANGUAGE_VERSION', f'module {self.name} requires language {self.language}')
        if type(self.source_sha256) is not str or _DIGEST.fullmatch(self.source_sha256) is None:
            _error('MODULE_SOURCE_IDENTITY', 'module content digest must be canonical SHA-256')

    @classmethod
    def from_module(cls, module):
        if not isinstance(module, Module) or type(module.source) is not bytes:
            raise TypeError('a parsed source-backed Module is required')
        reparsed = parse(module.source)
        if reparsed != module:
            _error('MODULE_SOURCE_BINDING', 'parsed module differs from its original source bytes')
        return cls(module.name, module.version, source_digest(module.source), module.language)

    @classmethod
    def from_source(cls, source):
        if type(source) is not bytes:
            raise TypeError('module source must be bytes')
        return cls.from_module(parse(source))

    @property
    def content_digest(self):
        return self.source_sha256

    @property
    def module_sha256(self):
        return digest(self.export())

    @property
    def identity(self):
        return self.module_sha256

    def export(self):
        return {
            'format': MODULE_IDENTITY_FORMAT,
            'language': self.language,
            'name': self.name,
            'version': self.version,
            'source_sha256': self.source_sha256,
        }


@dataclass(frozen=True)
class Resolution:
    root: Module
    module: Module
    _lock_json: str
    module_identities: tuple[ModuleIdentity, ...] = ()
    # Retain the bounded byte objects by reference. Never serialize these into
    # the lock, expose their content in repr, or recover them from a search path.
    _dependency_sources: tuple[bytes, ...] = field(default=(), repr=False, compare=False)

    @property
    def lock(self):
        # Consumers receive an independent wire object, not mutable shared state.
        return json.loads(self._lock_json)

    def linked_ast_bytes(self):
        """Canonical original of the resolved tree measured by the lock."""
        return _canonical_artifact(export(self.module))

    @property
    def dependency_order(self):
        """Canonical dependency-first identities; shared dependencies occur once."""
        return self.module_identities

    @property
    def root_identity(self):
        return ModuleIdentity.from_module(self.root)

    def validate(self, artifact):
        return validate_resolution(self, artifact)


def _canonical_artifact(value):
    try:
        raw = json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                         allow_nan=False).encode('utf-8')
    except (TypeError, ValueError, RecursionError, UnicodeError) as error:
        raise LanguageError('MODULE_ARTIFACT_INVALID', 'module artifact is not bounded canonical JSON data') from error
    if len(raw) > MAX_LOCK_BYTES:
        _error('MODULE_RESOURCE_LIMIT', 'module lock exceeds the host byte budget')
    return raw


def _artifact_document(artifact, *, label='module lock'):
    if type(artifact) is dict:
        return artifact
    if type(artifact) not in (bytes, str):
        _error('MODULE_ARTIFACT_FORMAT', f'{label} must be a JSON object, object bytes, or object text')
    try:
        byte_length = len(artifact.encode('utf-8')) if type(artifact) is str else len(artifact)
    except UnicodeError:
        _error('MODULE_ARTIFACT_INVALID', f'{label} text must contain Unicode scalar values')
    if byte_length > MAX_LOCK_BYTES:
        _error('MODULE_RESOURCE_LIMIT', f'{label} exceeds the host byte budget')
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                _error('MODULE_ARTIFACT_INVALID', f'duplicate JSON field in {label}')
            result[key] = value
        return result
    def exact_only(value):
        _error('MODULE_ARTIFACT_INVALID', f'non-exact JSON number in {label} is not admitted')
    try:
        document = json.loads(artifact, object_pairs_hook=pairs,
                              parse_float=exact_only, parse_constant=exact_only)
    except LanguageError:
        raise
    except (json.JSONDecodeError, UnicodeError, RecursionError, ValueError) as error:
        raise LanguageError('MODULE_ARTIFACT_INVALID', f'{label} is not valid bounded JSON') from error
    if type(document) is not dict:
        _error('MODULE_ARTIFACT_FORMAT', f'{label} must be a JSON object')
    return document


def _closure_difference(actual, expected):
    """Identify the first incompatible part of a lock or source manifest.

    Use only fixed labels and bounded positions in diagnostics. A supplied
    filename, digest, name or version does not establish the cause of a change.
    """
    if set(actual) != set(expected):
        return "the document fields changed"
    for flag in ("semantic_preservation_proved", "scientific_qualification_established"):
        if flag in expected and actual[flag] is not False:
            return f"{flag} must remain false"
    if actual["root"] != expected["root"]:
        return "the root name, version or original source bytes changed"
    rows = actual["modules"]
    if type(rows) is not list or len(rows) != len(expected["modules"]):
        return "the dependency inventory changed"
    for index, (row, wanted) in enumerate(zip(rows, expected["modules"])):
        label = f"module at index {index}"
        if type(row) is not dict or row.keys() != wanted.keys():
            return f"{label} has changed fields"
        if row["name"] != wanted["name"] or row["version"] != wanted["version"]:
            return f"{label} differs in name, exact version or dependency order"
        if (row["source_sha256"] != wanted["source_sha256"] or
                type(row["source_bytes"]) is not int or row["source_bytes"] != wanted["source_bytes"]):
            return f"{label} differs in original bytes, length or digest"
        edges = row["imports"]
        if type(edges) is not list or len(edges) != len(wanted["imports"]):
            return f"{label} has a different import inventory"
        for edge, target in zip(edges, wanted["imports"]):
            if type(edge) is not dict:
                return f"{label} has an invalid import"
            if edge.get("package_interface_sha256") != target.get("package_interface_sha256"):
                return f"{label} differs in the installed package interface"
            if edge.get("only") != target.get("only"):
                return f"{label} differs in the selective import list"
            if edge != target:
                return f"{label} differs in import identity, namespace or order"
    if actual.get("symbols") != expected.get("symbols"):
        return "the linked symbol table or source positions changed"
    if actual.get("linked_ast_sha256") != expected.get("linked_ast_sha256"):
        return "the linked syntax tree identity changed"
    if actual.get("module_lock_sha256") != expected.get("module_lock_sha256"):
        return "the reconstructed module lock identity changed"
    return "the canonical JSON values or their types changed"


def _validate_rebuilt(rebuilt, artifact):
    document = _artifact_document(artifact)
    if document.get("format") != LOCK_FORMAT:
        _error("MODULE_ARTIFACT_FORMAT",
               f"Expected {LOCK_FORMAT}. Preserve other versions with their original reader. "
               "Use lock-modules on the original sources to create a separate current lock.")
    expected = rebuilt.lock
    encoded = _canonical_artifact(document)
    if encoded != _canonical_artifact(expected):
        _error("MODULE_ARTIFACT_MISMATCH",
               "Cannot reuse this module lock because " + _closure_difference(document, expected) +
               ". Restore the selected original closure or create a separate lock and repeat affected checks.")
    return expected


def validate_resolution(resolution, artifact):
    """Reconstruct even a supplied Resolution from its original source bytes.

    A cached lock cannot authenticate itself. The comparison includes the
    stored linked tree, independently rebuilt dependencies and installed
    interfaces. The returned JSON view is independent of both inputs.
    """
    if not isinstance(resolution, Resolution):
        raise TypeError("a module Resolution is required")
    if (type(resolution.root) is not Module or type(resolution.module) is not Module
            or type(resolution._dependency_sources) is not tuple):
        _error("MODULE_ARTIFACT_MISMATCH", "Resolve the original source bytes and all dependencies again.")
    rebuilt = resolve(resolution.root.source, resolution._dependency_sources)
    if (resolution._lock_json != rebuilt._lock_json
            or resolution.module_identities != rebuilt.module_identities
            or resolution.root != rebuilt.root or resolution.module != rebuilt.module):
        _error("MODULE_ARTIFACT_MISMATCH",
               "The cached resolution differs from the original source closure. "
               "Resolve the original sources again before comparing the selected lock.")
    return _validate_rebuilt(rebuilt, artifact)


def validate_lock(source, artifact, dependencies=()):
    """Byte-only convenience wrapper for source-bound lock validation."""
    return _validate_rebuilt(resolve(source, dependencies), artifact)


def has_selective_imports(lock):
    return any('only' in edge for row in lock['modules'] for edge in row['imports'])


def _key(module):
    return module.name, module.version


def _all_names(value):
    names = set()
    if isinstance(value, Node):
        for key, child in value.fields.items():
            if key in {'name', 'collect', 'binding'} and isinstance(child, str):
                names.update(child.split('.'))
                names.add(child)
            names.update(_all_names(child))
    elif isinstance(value, (tuple, list)):
        for child in value:
            names.update(_all_names(child))
    return names


def _expression_path(node):
    if node.kind == 'name':
        return (node['name'],)
    if node.kind == 'field':
        prefix = _expression_path(node['value'])
        if prefix:
            return (*prefix, node['name'])
    return None


class _Linker:
    def __init__(self, module, renames, namespaces, exports, *, inaccessible=(),
                 selections=None, references=None):
        self.module, self.renames, self.namespaces, self.exports = module, renames, namespaces, exports
        self.inaccessible = inaccessible
        self.selections = {prefix: frozenset(node['only']) for prefix, node in (selections or {}).items()}
        self._linked_references = references

    def reference(self, name, locals, node):
        parts = tuple(name.split('.'))
        if parts[0] in locals:
            return name
        for prefix, target in self.namespaces.items():
            if parts[:len(prefix)] == prefix:
                if len(parts) == len(prefix):
                    _error('MODULE_NAMESPACE_VALUE', 'an imported namespace is not a value or type', node)
                exported = parts[len(prefix)]
                if exported not in self.exports[target]:
                    _error('MODULE_UNKNOWN_EXPORT', f'{".".join(prefix)} has no export {exported}', node)
                if prefix in self.selections and exported not in self.selections[prefix]:
                    _error('MODULE_UNSELECTED_EXPORT',
                           f'{".".join(prefix)} does not select {exported}', node,
                           source_sha256=self.module.source_sha256)
                linked = self.exports[target][exported]
                if self._linked_references is not None:
                    self._linked_references.add(linked)
                return '.'.join((linked, *parts[len(prefix)+1:]))
        if parts[0] in self.renames:
            linked = self.renames[parts[0]]
            if self._linked_references is not None:
                self._linked_references.add(linked)
            return '.'.join((linked, *parts[1:]))
        if parts[0] in self.inaccessible:
            _error('MODULE_UNQUALIFIED_REFERENCE',
                   f'{self.module.name} cannot read {parts[0]} from its importing module', node)
        return name

    def annotation(self, node, locals=frozenset()):
        if node is None:
            return None
        fields = dict(node.fields)
        if node.kind == 'type':
            fields['name'] = self.reference(node['name'], locals, node)
            args = []
            for arg in node['args']:
                if isinstance(arg, Node):
                    args.append(self.annotation(arg, locals))
                elif isinstance(arg, tuple):
                    args.append(tuple(self.reference(axis, locals, node) if isinstance(axis, str) else axis for axis in arg))
                else:
                    # Strings in type arguments are nominal indices or unit text.
                    args.append(arg)
            fields['args'] = tuple(args)
        elif node.kind == 'function_type':
            fields['parameters'] = tuple(self.annotation(p, locals) for p in node['parameters'])
            fields['result'] = self.annotation(node['result'], locals)
        return Node(node.kind, fields, node.span)

    def parameter(self, node, locals):
        return Node(node.kind, {**node.fields, 'type': self.annotation(node['type'], locals)}, node.span)

    def expression(self, node, locals=frozenset()):
        path = _expression_path(node)
        if path:
            new = self.reference('.'.join(path), locals, node)
            if new != '.'.join(path):
                parts = new.split('.')
                value = Node('name', {'name': parts[0]}, node.span)
                for part in parts[1:]:
                    value = Node('field', {'value': value, 'name': part}, node.span)
                return value
            return node
        fields = dict(node.fields)
        if node.kind == 'lambda':
            return self.function(node, locals)
        if node.kind == 'match':
            fields['value'] = self.expression(node['value'], locals)
            arms = []
            for arm in node['arms']:
                pattern = arm['pattern']
                bound = frozenset(pattern.get('bindings', ()))
                if pattern.kind == 'pattern':
                    pattern = Node('pattern', {**pattern.fields, 'name': self.reference(pattern['name'], locals, pattern)}, pattern.span)
                arms.append(Node('arm', {'pattern': pattern, 'value': self.expression(arm['value'], locals | bound)}, arm.span))
            fields['arms'] = tuple(arms)
            return Node(node.kind, fields, node.span)
        for key, value in fields.items():
            if isinstance(value, Node):
                fields[key] = self.expression(value, locals)
            elif isinstance(value, tuple):
                fields[key] = tuple(self.expression(v, locals) if isinstance(v, Node) else v for v in value)
        return Node(node.kind, fields, node.span)

    def function(self, node, outer=frozenset()):
        fields = dict(node.fields)
        generic_names = frozenset(p['name'] for p in node.get('generics', ()))
        parameter_names = frozenset(p['name'] for p in node['parameters'])
        type_scope = outer | generic_names
        if 'generics' in fields:
            fields['generics'] = tuple(self.parameter(p, type_scope) for p in node['generics'])
        fields['parameters'] = tuple(self.parameter(p, type_scope) for p in node['parameters'])
        fields['result'] = self.annotation(node['result'], type_scope | parameter_names)
        scope = type_scope | parameter_names
        if 'limit' in fields:
            fields['limit'] = self.expression(node['limit'], scope) if node['limit'] else None
        if 'body' in fields:
            fields['body'] = self.block(node['body'], scope)
        if 'binding' in fields:
            fields['binding'] = self.reference(node['binding'], outer, node)
        return Node(node.kind, fields, node.span)

    def block(self, statements, outer):
        scope = set(outer)
        result = []
        for node in statements:
            fields = dict(node.fields)
            current = frozenset(scope)
            if node.kind in {'let', 'var'}:
                fields['type'] = self.annotation(node['type'], current)
                fields['value'] = self.expression(node['value'], current)
                scope.add(node['name'])
            elif node.kind == 'assign':
                fields['name'] = self.reference(node['name'], current, node)
                fields['value'] = self.expression(node['value'], current)
            elif node.kind == 'if':
                fields['condition'] = self.expression(node['condition'], current)
                fields['then'] = self.block(node['then'], current)
                fields['otherwise'] = self.block(node['otherwise'], current)
            elif node.kind in {'for', 'parallel', 'scan'}:
                fields['iterable'] = self.expression(node['iterable'], current)
                fields['body'] = self.block(node['body'], current | {node['name']})
                if node.kind in {'parallel', 'scan'}:
                    scope.add(node['collect'])
            elif node.kind == 'while':
                fields['condition'] = self.expression(node['condition'], current)
                fields['limit'] = self.expression(node['limit'], current)
                fields['body'] = self.block(node['body'], current)
            elif 'value' in fields:
                fields['value'] = self.expression(node['value'], current)
            result.append(Node(node.kind, fields, node.span))
        return tuple(result)

    def declaration(self, node):
        fields = dict(node.fields)
        fields['name'] = self.renames[node['name']]
        if node.kind in {'function', 'foreign'}:
            result = self.function(node)
            return Node(result.kind, {**result.fields, 'name': fields['name']}, result.span)
        if node.kind in {'input', 'type_alias'}:
            generic_names = frozenset(p['name'] for p in node.get('generics', ()))
            fields['type'] = self.annotation(node['type'], generic_names)
            if 'generics' in fields:
                fields['generics'] = tuple(self.parameter(p, generic_names) for p in node['generics'])
        elif node.kind in {'record', 'enum'}:
            generic_names = frozenset(p['name'] for p in node['generics'])
            fields['generics'] = tuple(self.parameter(p, generic_names) for p in node['generics'])
            if node.kind == 'record':
                fields['members'] = tuple(self.parameter(p, generic_names) for p in node['members'])
            else:
                fields['cases'] = tuple(Node('case', {**case.fields,
                    'types': tuple(self.annotation(t, generic_names) for t in case['types'])}, case.span) for case in node['cases'])
        elif node.kind == 'let':
            fields['type'] = self.annotation(node['type'])
            fields['value'] = self.expression(node['value'])
        elif node.kind == 'scientific':
            source_members = node['members']
            if node['category'] == 'component':
                local = frozenset(p['name'] for p in node['parameters'])
                fields['parameters'] = tuple(self.parameter(p, frozenset()) for p in node['parameters'])
                fields['result'] = self.annotation(node['result'])
                aliases = {prefix[0] for prefix in self.namespaces}
                if local & aliases:
                    _error('COMPONENT_PORT', 'a port cannot shadow an import namespace', node,
                           source_sha256=self.module.source_sha256)
            elif node['category'] in {'question', 'investigation'}:
                if node['category'] == 'question':
                    from .question_authoring import expand_members
                    source_members = expand_members(node)
                local = frozenset(m['binding']['name'] for m in source_members)
                aliases = {prefix[0] for prefix in self.namespaces}
                for m in source_members:
                    if m['binding']['name'] in aliases:
                        _error('QUESTION_NAME', 'member shadows an import namespace', m['binding'])
            else:
                local = frozenset(m['name'] for m in node['members'] if m.kind == 'model_variable')
            members = []
            for member in source_members:
                data = dict(member.fields)
                if 'type' in data:
                    data['type'] = self.annotation(data['type'])
                if member.kind == 'investigation_member':
                    # The outer operation names a scientific form. Its arguments
                    # still use lexical lookup, even for law(value=law.flux(...)).
                    call = data['value']
                    arguments = tuple(self.expression(arg, local) for arg in call['arguments'])
                    callee = call['callee']
                    if callee.kind == 'field':
                        callee = self.expression(callee, local)
                    data['value'] = Node('call', {**call.fields, 'callee': callee, 'arguments': arguments}, call.span)
                elif node['category'] == 'component' and member['name'] == 'operation' and data['value'].kind == 'call':
                    call = data['value']
                    args = tuple(self.expression(arg, local) for arg in call['arguments'])
                    data['value'] = Node('call', {**call.fields, 'arguments': args}, call.span)
                else:
                    for key in ('value', 'left', 'right'):
                        if isinstance(data.get(key), Node):
                            data[key] = self.expression(data[key], local)
                members.append(Node(member.kind, data, member.span))
            fields['members'] = tuple(members)
        return Node(node.kind, fields, node.span)


def _selective_closure(root, ordered, modules, namespaces, exports, selections):
    """Link selected declarations through the same lexical references as full imports."""
    full = {root}
    for key in reversed(ordered):
        if key in full:
            full.update(target for prefix, target in namespaces[key].items()
                        if target in modules and prefix not in selections.get(key, {}))

    definitions = {exports[key][node['name']]: (key, node)
                   for key in ordered for node in modules[key].declarations if node.kind != 'import'}
    pending = [(exports[namespaces[key][prefix]][name], key, node)
               for key in ordered if key in full
               for prefix, node in selections.get(key, {}).items()
               for name in node['only']]
    references = set()
    linkers = {key: _Linker(modules[key], exports[key], namespaces[key], exports,
                            inaccessible=exports[root], selections=selections.get(key),
                            references=references)
               for key in ordered if key != root}
    retained = {}
    while pending:
        name, requester, reference = pending.pop()
        if name in retained:
            continue
        if len(retained) >= MAX_LINKED_DECLARATIONS:
            _error('MODULE_RESOURCE_LIMIT', 'linked declaration limit exceeded')
        if name not in definitions:
            _error('MODULE_SELECTIVE_NON_SOURCE', 'selective imports require source-backed declarations',
                   reference, source_sha256=modules[requester].source_sha256)
        key, node = definitions[name]
        pure_function = node.kind == 'function' and node['effects'] == ('pure',)
        if (not pure_function and node.kind not in {'type_alias', 'record', 'enum', 'let'}
                and node.get('category') != 'component'):
            _error('MODULE_SELECTIVE_NOT_PURE',
                   f'selective imports cannot reach {node.kind} {node["name"]} in {modules[key].name}',
                   node, source_sha256=modules[key].source_sha256)
        references.clear()
        retained[name] = linkers[key].declaration(node)
        pending.extend((child, key, node) for child in sorted(references, reverse=True)
                       if child not in retained)
    return full, retained


def resolve(source: bytes, dependencies: Iterable[bytes] = ()) -> Resolution:
    """Resolve only exact supplied modules and bind a deterministic linked tree."""
    if type(source) is not bytes or isinstance(dependencies, (bytes, str)):
        raise TypeError('root and dependency sources must be bytes; dependencies must be an iterable of bytes')
    raws, total = [source], len(source)
    for raw in dependencies:
        if type(raw) is not bytes:
            raise TypeError('dependency sources must be bytes')
        if len(raws) >= MAX_MODULES:
            _error('MODULE_RESOURCE_LIMIT', f'at most {MAX_MODULES} modules are permitted')
        total += len(raw)
        if total > MAX_TOTAL_BYTES:
            _error('MODULE_RESOURCE_LIMIT', 'total supplied source bytes exceed the module limit')
        raws.append(raw)
    parsed = [_parse_module_source(raw) for raw in raws]
    root = parsed[0]
    # Validate supplied package identities without reading installation files.
    # A standalone draft may still be inspected as a root before renaming it.
    from .library_sources import check_standard_imports, is_packaged, recognized
    for item in parsed:
        check_standard_imports(item)
        if item is not root and is_packaged(item.name) and not recognized(item.name, item.version, item.source):
            _error("STUDY_LIBRARY", "Cannot shadow an installed study module")
    modules = {}
    for module in parsed:
        if module.language != '1.0':
            _error('UNSUPPORTED_LANGUAGE_VERSION', f'module {module.name} requires language {module.language}')
        key = _key(module)
        if module.name.startswith(_PACKAGE_PREFIX):
            _error('MODULE_PACKAGE_NAMESPACE', 'installed scientific package names are reserved')
        if key in modules:
            code = 'DUPLICATE_MODULE' if modules[key].source == module.source else 'MODULE_IDENTITY_CONFLICT'
            _error(code, f'multiple sources supplied for {module.name}@{module.version}')
        modules[key] = module
    exports, namespaces, edges, package_edges, selections = {}, {}, {}, {}, {}
    occupied = set().union(*(_all_names(m.declarations) for m in parsed))
    for key, module in modules.items():
        names, imported = {}, {}
        owner_digest = module.source_sha256
        for node in module.declarations:
            if node.kind == 'import':
                prefix = tuple((node['alias'] or node['name']).split('.'))
                if any(prefix[:len(other)] == other or other[:len(prefix)] == prefix for other in imported):
                    _error('AMBIGUOUS_IMPORT', 'duplicate or overlapping import namespace', node,
                           source_sha256=owner_digest)
                target = node['name'], node['version']
                if target[0].startswith(_PACKAGE_PREFIX):
                    if 'only' in node.fields:
                        _error('MODULE_SELECTIVE_NON_SOURCE', 'selective imports require source-backed declarations',
                               node, source_sha256=owner_digest)
                    from scicert.packages import CATALOG
                    package_name = target[0][len(_PACKAGE_PREFIX):]
                    package = CATALOG.package(package_name)
                    if not package:
                        _error('MODULE_UNKNOWN_PACKAGE', f'unknown installed scientific package {package_name}', node,
                               source_sha256=owner_digest)
                    if target[1] != package["version"]:
                        _error('MODULE_VERSION_MISMATCH', f'{package_name} is installed at {package["version"]}', node,
                               source_sha256=owner_digest)
                    exports[target] = {op["name"]:package_name + "." + op["name"] for op in package["operators"]}
                    package_edges[target] = package["interface_sha256"]
                elif target not in modules:
                    if any(name == target[0] for name, _ in modules):
                        _error('MODULE_VERSION_MISMATCH', f'no supplied {target[0]}@{target[1]}', node,
                               source_sha256=owner_digest)
                    _error('MISSING_MODULE', f'no supplied {target[0]}@{target[1]}', node,
                           source_sha256=owner_digest)
                imported[prefix] = target
                if 'only' in node.fields:
                    selections.setdefault(key, {})[prefix] = node
            else:
                name = node['name']
                if name in RESERVED_NAMES:
                    _error('DUPLICATE_DECLARATION', f'{name} is reserved by the admitted language profile', node)
                if name in names:
                    _error('DUPLICATE_NAME', f'duplicate declaration {name}', node)
                if key == _key(root):
                    internal = name
                else:
                    internal = '__scl_import_' + owner_digest.split(':', 1)[1] + '_' + name
                    while internal in occupied:
                        internal += '_'
                    occupied.add(internal)
                names[name] = internal
        for prefix in imported:
            if prefix[0] in names:
                _error('AMBIGUOUS_IMPORT', f'import namespace {prefix[0]} conflicts with a declaration')
        exports[key], namespaces[key], edges[key] = names, imported, tuple(t for t in imported.values() if t in modules)
    for key, selected_imports in selections.items():
        for prefix, node in selected_imports.items():
            target = namespaces[key][prefix]
            for name in node['only']:
                if name not in exports[target]:
                    _error('MODULE_UNKNOWN_EXPORT', f'{".".join(prefix)} has no export {name}', node,
                           source_sha256=modules[key].source_sha256)
    ordered, active, visited = [], set(), set()
    def visit(key):
        if key in active:
            _error('IMPORT_CYCLE', f'cyclic imports at {key[0]}@{key[1]}')
        if key in visited:
            return
        active.add(key)
        for child in edges[key]:
            if child in active:
                edge = next(n for n in modules[key].declarations if n.kind == 'import'
                            and (n['name'], n['version']) == child)
                error = LanguageError('IMPORT_CYCLE', f'cyclic imports at {child[0]}@{child[1]}', edge.span)
                error.source_sha256 = modules[key].source_sha256
                related = next(n for n in modules[child].declarations if n.kind == 'import'
                               and (n['name'], n['version']) in active)
                error.related = [{'source_sha256': modules[child].source_sha256, 'span': export(related.span)}]
                raise error
            visit(child)
        active.remove(key)
        visited.add(key)
        ordered.append(key)
    visit(_key(root))
    if set(modules) != visited:
        _error('UNUSED_DEPENDENCY', 'supplied dependency is outside the root import graph')
    full, retained = (_selective_closure(_key(root), ordered, modules, namespaces, exports, selections)
                      if selections else (visited, {}))
    declarations, symbols = [], []
    for key in ordered:
        module = modules[key]
        # The flattened AST includes root globals too. A free name in a library
        # must never acquire an inward reference to the root by spelling alone.
        inaccessible = exports[_key(root)] if key != _key(root) else ()
        linker = _Linker(module, exports[key], namespaces[key], exports, inaccessible=inaccessible,
                         selections=selections.get(key))
        for node in module.declarations:
            if node.kind == 'import':
                continue
            linked_name = exports[key][node['name']]
            if linked_name in retained:
                transformed = retained[linked_name]
            elif key in full:
                transformed = linker.declaration(node)
            else:
                continue
            declarations.append(transformed)
            if len(declarations) > MAX_LINKED_DECLARATIONS:
                _error('MODULE_RESOURCE_LIMIT', 'linked declaration limit exceeded')
            symbols.append({'module': module.name, 'version': module.version,
                            'source_sha256': module.source_sha256,
                            'original_name': node['name'], 'linked_name': transformed['name'],
                            'kind': node.kind, 'span': export(node.span)})
    linked = Module(root.source, root.name, root.version, tuple(declarations), root.language)
    lock = {
        'format': LOCK_FORMAT,
        'root': {'name': root.name, 'version': root.version, 'source_sha256': root.source_sha256},
        'modules': [{'name': modules[key].name, 'version': modules[key].version,
                     'source_sha256': modules[key].source_sha256,
                     'source_bytes': len(modules[key].source),
                     'imports': [{'namespace': '.'.join(prefix), 'name': target[0], 'version': target[1],
                                  **({'only': list(selections[key][prefix]['only'])}
                                     if prefix in selections.get(key, {}) else {}),
                                  **({'package_interface_sha256': package_edges[target]} if target in package_edges
                                     else {'source_sha256': modules[target].source_sha256})}
                                 for prefix, target in namespaces[key].items()]}
                    for key in ordered],
        'symbols': symbols,
        'linked_ast_sha256': digest(export(linked)),
        'semantic_preservation_proved': False,
        'scientific_qualification_established': False,
    }
    identities = tuple(ModuleIdentity(modules[key].name, modules[key].version,
                                      modules[key].source_sha256, modules[key].language)
                       for key in ordered)
    return Resolution(root, linked, json.dumps(lock, sort_keys=True, separators=(',', ':'), ensure_ascii=False),
                      identities, tuple(raws[1:]))


def _imports(module):
    sites = {}
    owner_digest = module.source_sha256
    for node in module.declarations:
        if node.kind == 'import':
            sites.setdefault((node['name'], node['version']), (owner_digest, node))
    return sites


class ModuleLoader:
    """Load exact source files from explicit roots, with no ambient discovery.

    For ``a.b`` at version ``1``, each root is probed only at ``a/b/1.sci`` and
    ``a/b.sci``. The first is the multi-version layout; the second is a compact
    single-version layout. No directory enumeration, import-path environment
    variable, current-working-directory fallback, or first-root-wins override is
    used. Equal mirror copies are deduplicated; conflicting candidates reject.
    """

    def __init__(self, search_roots):
        if isinstance(search_roots, (str, os.PathLike)):
            search_roots = (search_roots,)
        elif isinstance(search_roots, bytes):
            raise TypeError('search roots must be filesystem paths, not source bytes')
        try:
            supplied = tuple(search_roots)
        except TypeError:
            raise TypeError('search roots must be a path or iterable of paths') from None
        if not supplied:
            _error('MODULE_SEARCH_ROOT_REQUIRED', 'at least one explicit module search root is required')
        roots = []
        for value in supplied:
            if not isinstance(value, (str, os.PathLike)) or isinstance(value, bytes):
                raise TypeError('search roots must be filesystem paths')
            try:
                root = Path(value).resolve(strict=True)
            except (OSError, RuntimeError) as error:
                raise LanguageError('MODULE_SEARCH_ROOT_INVALID', 'module search root is unavailable') from error
            if not root.is_dir():
                _error('MODULE_SEARCH_ROOT_INVALID', 'module search root must be a directory')
            if root not in roots:
                roots.append(root)
        self.search_roots = tuple(roots)

    @staticmethod
    def _read(candidate, root):
        try:
            resolved = candidate.resolve(strict=True)
        except FileNotFoundError:
            return None
        except (OSError, RuntimeError) as error:
            raise LanguageError('MODULE_IO_ERROR', 'module source candidate cannot be resolved') from error
        if not resolved.is_relative_to(root):
            _error('MODULE_PATH_TRAVERSAL', 'module source resolves outside its authorized search root')
        try:
            with resolved.open('rb') as stream:
                if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
                    _error('MODULE_SOURCE_NOT_FILE', 'module source must be a regular file')
                raw = stream.read(MAX_SOURCE_BYTES + 1)
        except LanguageError:
            raise
        except OSError as error:
            raise LanguageError('MODULE_IO_ERROR', 'module source cannot be read') from error
        if len(raw) > MAX_SOURCE_BYTES:
            _error('MODULE_RESOURCE_LIMIT', 'module source exceeds the per-file byte limit')
        return raw

    def _find(self, name, version):
        parts = _name_parts(name)
        if type(version) is not str or _FILE_VERSION.fullmatch(version) is None:
            _error('MODULE_VERSION_PATH', 'filesystem module version must be a safe bounded path component')
        relative = Path(*parts)
        candidates = ((relative / (version + '.sci'), True),
                      (relative.with_suffix('.sci'), False))
        match, wrong_versions = None, []
        for root in self.search_roots:
            for suffix, versioned in candidates:
                raw = self._read(root / suffix, root)
                if raw is None:
                    continue
                parsed = _parse_module_source(raw)
                if parsed.name != name:
                    _error('MODULE_NAME_MISMATCH',
                           f'source at {suffix.as_posix()} declares {parsed.name}, not {name}')
                if parsed.version != version:
                    if versioned:
                        _error('MODULE_VERSION_MISMATCH',
                               f'versioned source declares {parsed.version}, not {version}')
                    wrong_versions.append(parsed.version)
                    continue
                if parsed.language != '1.0':
                    _error('UNSUPPORTED_LANGUAGE_VERSION',
                           f'module {parsed.name} requires language {parsed.language}')
                if match is not None and match[0] != raw:
                    _error('MODULE_IDENTITY_CONFLICT',
                           f'conflicting sources found for {name}@{version}')
                if match is None:
                    match = raw, parsed
        if match is not None:
            return match
        if wrong_versions:
            _error('MODULE_VERSION_MISMATCH',
                   f'no supplied {name}@{version}; found version(s) {sorted(set(wrong_versions))}')
        _error('MISSING_MODULE', f'no rooted source for {name}@{version}')

    def _graph(self, root):
        if root.language != '1.0':
            _error('UNSUPPORTED_LANGUAGE_VERSION', f'module {root.name} requires language {root.language}')
        root_key = _key(root)
        sources = {root_key: root.source}
        pending, total = _imports(root), len(root.source)
        while pending:
            key = min(pending)
            owner_digest, node = pending.pop(key)
            if key in sources or key[0].startswith(_PACKAGE_PREFIX):
                continue
            try:
                raw, module = self._find(*key)
            except LanguageError as error:
                # A parse failure already identifies the candidate and its own span.
                if hasattr(error, 'source_sha256'):
                    raise
                _error(error.code, error.message, node, source_sha256=owner_digest)
            if len(sources) >= MAX_MODULES:
                _error('MODULE_RESOURCE_LIMIT', f'at most {MAX_MODULES} modules are permitted')
            total += len(raw)
            if total > MAX_TOTAL_BYTES:
                _error('MODULE_RESOURCE_LIMIT', 'total rooted source bytes exceed the module limit')
            sources[key] = raw
            for import_key, site in _imports(module).items():
                pending.setdefault(import_key, site)
        dependencies = [sources[key] for key in sorted(sources) if key != root_key]
        return resolve(root.source, dependencies)

    def _finish(self, root, artifact):
        resolution = self._graph(root)
        if artifact is not None:
            _validate_rebuilt(resolution, artifact)
        return resolution

    def resolve(self, source, *, artifact=None):
        """Resolve an explicit root byte string and recursively rooted imports."""
        if type(source) is not bytes:
            raise TypeError('root module source must be bytes')
        return self._finish(_parse_module_source(source), artifact)

    def resolve_path(self, relative_path, *, artifact=None):
        """Resolve a root file named relative to the authorized search roots."""
        if not isinstance(relative_path, (str, os.PathLike)) or isinstance(relative_path, bytes):
            raise TypeError('root module path must be a relative filesystem path')
        relative = Path(relative_path)
        if relative.is_absolute() or '..' in relative.parts:
            _error('MODULE_PATH_TRAVERSAL', 'root module path must remain relative to a search root')
        matches = []
        for root in self.search_roots:
            raw = self._read(root / relative, root)
            if raw is not None:
                parsed = _parse_module_source(raw)
                if matches and matches[0][0] != raw:
                    _error('MODULE_IDENTITY_CONFLICT', 'conflicting root sources found across search roots')
                matches.append((raw, parsed))
        if not matches:
            _error('MISSING_MODULE', f'no rooted root source at {relative.as_posix()}')
        return self._finish(matches[0][1], artifact)

    def load_module(self, name, version, *, artifact=None):
        """Resolve a named root and its complete import closure."""
        _, root = self._find(name, version)
        return self._finish(root, artifact)


def load(source, *, search_roots, artifact=None):
    """Opt-in rooted counterpart of byte-only ``resolve``."""
    return ModuleLoader(search_roots).resolve(source, artifact=artifact)


def load_module(name, version, *, search_roots, artifact=None):
    """Load a named/versioned root without consulting ambient import paths."""
    return ModuleLoader(search_roots).load_module(name, version, artifact=artifact)


__all__ = [
    'LOCK_FORMAT', 'MAX_LINKED_DECLARATIONS', 'MAX_MODULES', 'MAX_SOURCE_BYTES',
    'MAX_TOTAL_BYTES', 'MODULE_IDENTITY_FORMAT', 'ModuleIdentity', 'ModuleLoader',
    'RESERVED_NAMES', 'Resolution', 'digest', 'load', 'load_module', 'resolve',
    'source_digest', 'validate_lock', 'validate_resolution',
]
