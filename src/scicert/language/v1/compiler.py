"""Source-bound typed elaboration and replay for the experimental 1.0 profile.

The compiled representation is typed, immutable-source-bound AST IR, interpreted
by the reference runtime. Rebuilding and comparing it is a host correspondence
check. It is not a proof of semantic preservation or an optimized native backend.
"""
from __future__ import annotations

from dataclasses import asdict, replace
from fractions import Fraction
from itertools import tee
import hashlib
import json
import re
from collections.abc import Mapping
from copy import deepcopy

from .ast import LanguageError, Module, Node, Span, export
from .affine import AffinePoint
from .complex import ComplexValue
from .exact_wire import parse_rational
from . import quantity_kinds, execution_refusal
from .checker import Checker, check
from .modules import resolve, validate_resolution
from .runtime import Limits, Quantity, RecordValue, EnumValue, encode_value, execute, _execute_checked
from .types import array_type, unit_info, Type, complex_type, matches_value, nominal_arguments, substitute_type
from . import _frontend_identity, _INITIAL_FRONTEND_IDENTITY

PROGRAM_FORMAT = "scicert-typed-source/1"
PLAN_FORMAT = "scicert-reference-execution-plan/1"
RECEIPT_FORMAT = "scicert-source-execution/1"
MAX_WIRE_BYTES = 16_000_000
MAX_ARTIFACT_DEPTH = 128
# Linked studies carry both typed IR and exported bindings. The coupled sediment
# network needs 1,067,841 JSON nodes within the wire-byte and depth ceilings.
MAX_ARTIFACT_NODES = 1_250_000
CEILINGS = dict(max_steps=1_000_000, max_depth=128, max_elements=65_536,
                max_bits=16_384, max_calls=100_000, max_trace_events=100_000)


def _check_json(value, *, policy=None):
    """Bound untrusted JSON before encoder recursion or large serialization."""
    ceiling = execution_refusal.budget()
    if policy is not None:
        ceiling = {key: min(maximum, policy[key]) for key, maximum in ceiling.items()}
    pending = [(value, 0)]
    visited = 0
    approximate_bytes = 0
    while pending:
        item, depth = pending.pop()
        visited += 1
        if visited > ceiling["nodes"] or depth > ceiling["depth"]:
            raise LanguageError("ARTIFACT_RESOURCE_LIMIT", "artifact exceeds its JSON node or depth budget")
        if item is None:
            approximate_bytes += 4
        elif type(item) is bool:
            approximate_bytes += 4 if item else 5
        elif type(item) is int:
            if not -(2**63) <= item < 2**63:
                raise LanguageError("INVALID_ARTIFACT", "artifact integers must fit the signed 64-bit wire range")
            approximate_bytes += len(str(item))
        elif type(item) is str:
            try:
                approximate_bytes += len(item.encode("utf-8")) + 2
            except UnicodeError as error:
                raise LanguageError("INVALID_ARTIFACT", "artifact text must contain Unicode scalars") from error
        elif type(item) is list:
            approximate_bytes += 2
            pending.extend((child, depth + 1) for child in item)
        elif type(item) is dict:
            if any(type(key) is not str for key in item):
                raise LanguageError("INVALID_ARTIFACT", "artifact object keys must be strings")
            approximate_bytes += 2
            pending.extend((key, depth + 1) for key in item)
            pending.extend((child, depth + 1) for child in item.values())
        else:
            raise LanguageError("INVALID_ARTIFACT", "artifact must contain exact JSON data only")
        if approximate_bytes > ceiling["bytes"]:
            raise LanguageError("ARTIFACT_RESOURCE_LIMIT", "artifact exceeds its JSON byte budget")
    return value


def canonical(value, *, _policy=None):
    """Return deterministic UTF-8 JSON for bounded exact artifact data."""
    _check_json(value, policy=_policy)
    try:
        raw = json.dumps(value, sort_keys=True, separators=(",", ":"),
                         ensure_ascii=False, allow_nan=False).encode("utf-8")
    except (TypeError, ValueError, RecursionError, UnicodeError) as error:
        raise LanguageError("INVALID_ARTIFACT", "artifact is not bounded canonical JSON data") from error
    if len(raw) > MAX_WIRE_BYTES or (_policy is not None and len(raw) > _policy["bytes"]):
        raise LanguageError("ARTIFACT_RESOURCE_LIMIT", "artifact exceeds its JSON byte budget")
    return raw


def digest(value, *, _policy=None):
    return "sha256:" + hashlib.sha256(canonical(value, _policy=_policy)).hexdigest()


def decode_json(raw):
    """Decode bounded JSON without duplicate keys, floats or host coercion."""
    if type(raw) is not bytes:
        raise LanguageError("INVALID_ARTIFACT", "encoded artifacts must be UTF-8 JSON bytes")
    if len(raw) > MAX_WIRE_BYTES:
        raise LanguageError("ARTIFACT_RESOURCE_LIMIT", "encoded artifact exceeds its byte budget")
    try:
        text = raw.decode("utf-8")
    except UnicodeError as error:
        raise LanguageError("INVALID_ARTIFACT", "artifact is not valid UTF-8") from error
    depth = 0
    quoted = escaped = False
    for character in text:
        if quoted:
            if escaped:
                escaped = False
            elif character == "\\":
                escaped = True
            elif character == '"':
                quoted = False
        elif character == '"':
            quoted = True
        elif character in "[{":
            depth += 1
            if depth > MAX_ARTIFACT_DEPTH:
                raise LanguageError("ARTIFACT_RESOURCE_LIMIT", "encoded artifact is too deeply nested")
        elif character in "]}":
            depth -= 1

    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise LanguageError("INVALID_ARTIFACT", "duplicate JSON object key")
            result[key] = value
        return result

    def integer(token):
        if token == "-0" or len(token) > 20:
            raise LanguageError("INVALID_ARTIFACT", "noncanonical or oversized JSON integer")
        return int(token)

    def no_float(_):
        raise LanguageError("INVALID_ARTIFACT", "floating-point JSON is not exact artifact data")

    try:
        value = json.loads(text, object_pairs_hook=pairs, parse_int=integer,
                           parse_float=no_float, parse_constant=no_float)
    except LanguageError:
        raise
    except (ValueError, RecursionError) as error:
        raise LanguageError("INVALID_ARTIFACT", "artifact is not valid JSON") from error
    return _check_json(value)


def decode_compilation(raw):
    value = decode_json(raw)
    if type(value) is not dict or value.get("format") != PROGRAM_FORMAT:
        raise LanguageError("COMPILATION_FORMAT", "Expected scicert-typed-source/1. Restore the original compiler or compile a new artifact from the original sources.")
    return value


def decode_receipt(raw):
    value = decode_json(raw)
    if type(value) is dict and value.get("format") == execution_refusal.FORMAT:
        return execution_refusal.validate(value)
    if type(value) is not dict or value.get("format") != RECEIPT_FORMAT:
        raise LanguageError("RECEIPT_FORMAT", "Expected an execution or refusal receipt at version 1. Preserve the original, then use the corresponding replay reader.")
    return value


def implementation_identity():
    return _frontend_identity()


_LOADED_IDENTITY = _INITIAL_FRONTEND_IDENTITY


def _unchanged_implementation():
    try:
        current = implementation_identity()
    except OSError as error:
        raise LanguageError("CHECKER_SOURCE_CHANGED", "implementation files are unavailable; restart with a complete package") from error
    if current != _LOADED_IDENTITY:
        raise LanguageError("CHECKER_SOURCE_CHANGED", "implementation files changed; restart the interpreter before producing evidence")
    return current


class _IndexedTypes:
    """Represent repeated exact types by index in a deterministic typed-IR table."""

    def __init__(self):
        self.entries = []
        self._references = {}
        self._by_object = {}

    def _argument(self, value):
        if isinstance(value, Type):
            return self.reference(value)
        if isinstance(value, tuple):
            return [self._argument(item) for item in value]
        return value

    def reference(self, typ):
        key = id(typ)
        if key not in self._by_object:
            row = {"name": typ.name, "arguments": self._argument(typ.args)}
            descriptor = canonical(row)
            index = self._references.get(descriptor)
            if index is None:
                index = len(self.entries)
                self.entries.append(row)
                self._references[descriptor] = index
            self._by_object[key] = index
        return {"type_ref": self._by_object[key]}


def _typed_tree(value, types, export_type=Type.export):
    if isinstance(value, Node):
        result = {"kind": value.kind, "fields": _typed_tree(value.fields, types, export_type), "span": export(value.span)}
        if id(value) in types:
            result["type"] = export_type(types[id(value)])
        return result
    if isinstance(value, Mapping):
        return {k: _typed_tree(v, types, export_type) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [_typed_tree(v, types, export_type) for v in value]
    return value


def _input_module_key(row):
    return row['name'], row['version'], row['source_sha256']


def _input_addresses(lock, names):
    """Suggest one shortest import path per declared input without enumerating DAG paths."""
    modules = {_input_module_key(row): row for row in lock['modules']}
    own = {}
    for symbol in lock['symbols']:
        if symbol['kind'] == 'input':
            owner = symbol['module'], symbol['version'], symbol['source_sha256']
            own.setdefault(owner, []).append(symbol)
    pending = [(_input_module_key(lock['root']), '')]
    seen, result = set(), {}
    for owner, prefix in pending:
        if owner in seen:
            continue
        seen.add(owner)
        for symbol in own.get(owner, ()):
            if symbol['linked_name'] in names:
                result[symbol['linked_name']] = prefix + symbol['original_name']
        for edge in modules[owner]['imports']:
            if 'source_sha256' in edge and 'only' not in edge:
                pending.append((_input_module_key(edge), prefix + edge['namespace'] + '.'))
    return {name: result.get(name, name) for name in names}


def _resolve_input_names(compiled, values):
    """Resolve source/import addresses to the exact adopted input symbols.

    Each lookup follows at most one disjoint import namespace per file. Shared
    and versioned imports retain one input identity and never expand DAG paths.
    Unknown names retain the existing runtime INPUT_BINDING diagnostic.
    """
    lock, expected = compiled['lock'], compiled['inputs']
    modules = {_input_module_key(row): row for row in lock['modules']}
    own = {(s['module'], s['version'], s['source_sha256'], s['original_name']): s['linked_name']
           for s in lock['symbols'] if s['kind'] == 'input'}
    result = {}
    for name, value in values.items():
        target = name
        if name not in expected:
            owner, remaining = _input_module_key(lock['root']), name
            for _ in range(len(modules) + 1):
                candidate = own.get((*owner, remaining))
                if candidate in expected:
                    target = candidate
                    break
                edge = next((e for e in modules[owner]['imports']
                             if 'source_sha256' in e and 'only' not in e
                             and remaining.startswith(e['namespace'] + '.')), None)
                if edge is None:
                    break
                remaining = remaining[len(edge['namespace']) + 1:]
                owner = _input_module_key(edge)
        if target in result:
            raise LanguageError('INPUT_BINDING', f'multiple supplied addresses name the same declared input: {name}')
        result[target] = value
    return result


def _public_nominal_aliases(lock):
    """Separate global aliases from tags that require a nominal enclosing value."""
    names = {}
    for symbol in lock["symbols"]:
        if symbol["kind"] in {"enum", "record"}:
            names.setdefault(symbol["original_name"], []).append(symbol["linked_name"])
    unique, nested = {}, {}
    for name, linked in names.items():
        if len(linked) == 1 and linked[0] != name:
            unique[name] = linked[0]
        elif len(linked) > 1:
            nested.update((item, name) for item in linked if item != name)
    return unique, nested


def _link_nested_nominals(value, expected, checked, names, output_names, *, nested=False):
    """Resolve a short tag using the declared field or case of an identified nominal."""
    if expected is None:
        return value
    kind = value["kind"]
    if kind == "array" and expected.name == "Array":
        element, shape = expected.args
        item_type = array_type(element, shape[1:]) if shape and len(shape) > 1 else element
        return {**value, "items": [
            _link_nested_nominals(item, item_type, checked, names, output_names, nested=nested)
            for item in value["items"]
        ]}
    if kind not in {"enum", "record"}:
        return value
    supplied = value.get("type")
    if supplied is None or (supplied != expected.name and (not nested or supplied != names.get(expected.name))):
        return value
    if kind == "record" and expected.name in checked.records:
        fields = dict(checked.record_fields(expected))
        if fields.keys() != value["fields"].keys():
            return value
        linked = {"fields": {
            name: _link_nested_nominals(item, fields[name], checked, names, output_names, nested=True)
            for name, item in value["fields"].items()
        }}
    elif kind == "enum" and expected.name in checked.enums:
        payload = checked.enums[expected.name].get(value["case"])
        if payload is None or len(payload) != len(value["values"]):
            return value
        parameters = checked.structure_parameters[expected.name]
        payload = substitute_type(payload, dict(zip(parameters, nominal_arguments(expected))))
        linked = {"values": [
            _link_nested_nominals(item, typ, checked, names, output_names, nested=True)
            for item, typ in zip(value["values"], payload)
        ]}
    else:
        return value
    if supplied != expected.name:
        output_names[expected.name] = supplied
    return {**value, **linked, "type": expected.name}


def _prepare(source, dependencies=(), *, bindings=None, expected_lock=None):
    before = _unchanged_implementation()
    if isinstance(dependencies, (bytes, str)):
        raise TypeError("dependencies must be an iterable of source bytes")
    # Resolve first so the resolver bounds how much of a one-shot iterable is
    # retained for a scientific adapter that independently checks original bytes.
    for_linker, for_admission = tee(dependencies)
    linked = resolve(source, for_linker)
    if expected_lock is not None:
        validate_resolution(linked, expected_lock)
    root_scientific = tuple(declaration for declaration in linked.root.declarations
                            if declaration.kind == "scientific")
    linked_scientific = tuple(declaration for declaration in linked.module.declarations
                              if declaration.kind == "scientific")
    if linked_scientific and not root_scientific:
        raise LanguageError("SCIENTIFIC_DEPENDENCY_UNSUPPORTED",
                            "use a scientific root to select these scientific declarations",
                            linked_scientific[0].span)

    scientific_evidence = None
    pure = tuple(declaration for declaration in linked.module.declarations
                 if declaration.kind != "scientific")
    default_claim_binding = None
    flood_study = None
    from .questions import lower_questions, question_blocks
    from . import scientific_study_graph as study_graph

    study = study_graph.selected_study(linked.root)
    questions = question_blocks(linked, scientific_study=study is not None)
    if study is not None:
        if len(questions) != 1:
            raise LanguageError("SCI_RSI_REFERENCE", "a scientific study needs one root question", study.span)
    elif not questions and len(root_scientific) == 2 and all(node["category"] == "claim" for node in root_scientific):
        from .certificates import compile_claims
        scientific_evidence = compile_claims(source, dependencies=tuple(for_admission))
        # Expose the value used as the statistical center even if the author
        # supplied an expression rather than a named computation.
        center = _runtime_tree(scientific_evidence["observed_center_expression"])
        if center.kind == "name" and any(decl.kind == "let" and decl["name"] == center["name"] for decl in pure):
            default_claim_binding = center["name"]
        else:
            names = {decl["name"] for decl in linked.module.declarations}
            default_claim_binding = "_scicert_observed_center"
            while default_claim_binding in names:
                default_claim_binding += "_"
            pure += (Node("let", {"name": default_claim_binding, "type": None, "value": center}, center.span),)
    elif root_scientific and not questions and any(n["category"] != "component" for n in root_scientific):
        from . import flood_study as flood_profile
        flood_study = flood_profile.lower_study(linked, bindings=bindings)
        if flood_study is not None:
            pure, scientific_evidence = flood_study
        else:
            # Other adapters independently admit the scientific declarations
            # before a pure-prefix artifact can be produced.
            from .scientific import bind_source, compilation_evidence
            admitted = bind_source(source, dependencies=tuple(for_admission), bindings=bindings)
            scientific_evidence = compilation_evidence(admitted)
    if scientific_evidence is not None:
        scientific_evidence["source_blocks"] = [export(declaration) for declaration in root_scientific]

    executable = replace(linked.module, declarations=pure)
    checker = Checker(executable, bindings=bindings)
    checked = checker.run()
    plan_fields = {}
    if flood_study is not None:
        plan_fields = {"semantics": flood_profile.EXECUTION,
                       "study_binding": scientific_evidence["execution"]["study_binding"]}
    question_records = None
    investigation = None
    if questions:
        question_records = lower_questions(questions, checker, linked)
        plan_fields = {"semantics": "checked-linked-pure-prefix-ast/1",
                       "questions_sha256": digest(question_records)}
        if any(n["category"] == "investigation" for n in root_scientific):
            investigation = checker.investigation(linked, question_records)
            plan_fields["investigation_identity"] = investigation["identity"]
            if selections := investigation.get("method_selections"):
                plan_fields["method_selection_identities"] = [s["identity"] for s in selections]
            if budgets := investigation.get("error_budgets"):
                plan_fields["error_budget_identities"] = [b["identity"] for b in budgets]
    if any(n["category"] == "component" for n in linked_scientific):
        components = checker.components(linked)
        plan_fields.setdefault("semantics", "checked-linked-pure-prefix-ast/1")
        plan_fields["scientific_components"] = [item.report for item in components.values()]
    if study is not None:
        scientific_evidence = study_graph.lower(linked, study, checker, question_records)
        plan_fields.update(semantics="classified-scientific-study-graph/1")
    artifact = _emit_compilation(linked, checked, before, scientific_evidence=scientific_evidence,
                                 question_records=question_records, investigation=investigation,
                                 claim_center_binding=default_claim_binding, plan_fields=plan_fields)
    return linked, checked, artifact, executable


def _emit_compilation(linked, checked, before, *, scientific_evidence=None,
                      claim_center_binding=None, plan_fields=None, question_records=None, investigation=None):
    """Publish a checked linked module using the common typed-source artifact."""
    _unchanged_implementation()
    from .flood_study import PROVIDER as FLOOD_PROVIDER
    fields = dict(scientific_evidence=scientific_evidence, claim_center_binding=claim_center_binding,
                  plan_fields=plan_fields, question_records=question_records, investigation=investigation)
    if not any((row["name"], row["version"]) == FLOOD_PROVIDER for row in linked.lock["modules"]):
        # Preserve ordinary artifacts and native lowering whenever they fit.
        # Long studies can repeat the same nested records at thousands of
        # expression sites. Retry only compiler-owned output and leave the
        # exception scope before allocating the second tree.
        try:
            return _emit_representation(linked, checked, before, None, **fields)
        except LanguageError as exc:
            if exc.code != "ARTIFACT_RESOURCE_LIMIT":
                raise
    return _emit_representation(linked, checked, before, _IndexedTypes(), **fields)


def _emit_representation(linked, checked, before, indexed_types, *, scientific_evidence,
                         claim_center_binding, plan_fields, question_records, investigation):
    """Both representations have the same wire limits and correspondence checks."""
    lock = linked.lock
    export_type = Type.export if indexed_types is None else indexed_types.reference
    typed_ir = _typed_tree(checked.module.declarations, checked.expression_types, export_type)
    binding_types = {name: t.export() for name, t in checked.binding_types.items()}
    foreign_evidence = {
        name: {"identity": item.identity, "signature": item.signature.export()}
        for name, item in sorted(checked.foreign_bindings.items())
    }
    # The plan identifies the interpreter input rebuilt from the original bytes.
    plan = {
        "format": PLAN_FORMAT,
        "backend": "host-reference-interpreter/1",
        "semantics": ("checked-linked-pure-prefix-ast/1" if scientific_evidence is not None
                      else "checked-linked-source-ast/1"),
        "source_sha256": linked.root.source_sha256,
        "module_lock_sha256": digest(lock),
        "typed_ir_sha256": digest(typed_ir),
        "entry_points": sorted(binding_types),
        "source_map": "utf8-byte-spans/1",
        "trace_source_map": "original-source-sha256-and-utf8-byte-spans/1",
        "native_execution_established": False,
        **(plan_fields or {}),
    }
    if scientific_evidence is not None:
        plan["scientific_evidence_sha256"] = digest(scientific_evidence)
    if claim_center_binding is not None:
        plan["claim_center_binding"] = claim_center_binding
    if foreign_evidence:
        plan["foreign_bindings_sha256"] = digest(foreign_evidence)
    if indexed_types is not None:
        plan["typed_ir_type_table_sha256"] = digest(indexed_types.entries)
    artifact = {
        "format": PROGRAM_FORMAT,
        "profile": "exact-computation/1",
        "source_sha256": linked.root.source_sha256,
        "module": linked.root.name,
        "version": linked.root.version,
        "lock": lock,
        "typed_ir": typed_ir,
        "bindings": binding_types,
        "inputs": {name: t.export() for name, t in checked.input_types.items()},
        "execution_plan": plan,
        "implementation": before,
        "authority": {"static_checking": True, "verified_compilation": False,
                      "general_semantic_preservation": False, "scientific_qualification": False},
    }
    if artifact["inputs"]:
        artifact["input_addresses"] = _input_addresses(lock, artifact["inputs"])
    if indexed_types is not None:
        artifact["typed_ir_types"] = indexed_types.entries
    if scientific_evidence is not None:
        artifact["scientific"] = scientific_evidence
    if foreign_evidence:
        artifact["foreign_bindings"] = foreign_evidence
    if question_records is not None:
        artifact["questions"] = question_records
    if investigation is not None:
        artifact["investigation"] = investigation
    artifact["identity"] = digest(artifact)
    # The identity and its key count against the same wire and node limits.
    # An oversized final object must reach the indexed retry before publication.
    canonical(artifact)
    return artifact


def compile_source(source, dependencies=(), *, bindings=None, expected_lock=None):
    """Elaborate source to IR after checking any independently selected module lock."""
    return _prepare(source, dependencies, bindings=bindings, expected_lock=expected_lock)[2]


def validate_compilation(source, artifact, dependencies=(), *, bindings=None):
    # Snapshot caller-owned containers. Execute exactly the bytes that passed
    # correspondence checking, even if the caller later mutates its dictionary.
    supplied = decode_compilation(artifact if type(artifact) is bytes else canonical(artifact))
    expected = compile_source(source, dependencies, bindings=bindings)
    if canonical(supplied) != canonical(expected):
        raise LanguageError("COMPILED_SOURCE_MISMATCH",
                            "Compilation differs from the original closure. Compare exact source, imports, evidence, bindings and frontend identities before rebuilding separately.")
    return supplied


def _runtime_tree(value):
    """Decode a validated typed-IR tree into the reference machine's instructions."""
    if isinstance(value, list):
        return tuple(_runtime_tree(item) for item in value)
    if isinstance(value, dict):
        fields = {name: _runtime_tree(item) for name, item in value["fields"].items()}
        return Node(value["kind"], fields, Span(**value["span"]))
    return value


def _validated_program(source, artifact, dependencies, bindings):
    registry = dict(bindings) if isinstance(bindings, Mapping) else bindings
    compiled = validate_compilation(source, artifact, dependencies, bindings=registry)
    _require_executable_study(compiled)
    raw = source.encode("utf-8") if type(source) is str else source
    executable = Module(raw, compiled["module"], compiled["version"], _runtime_tree(compiled["typed_ir"]))
    return executable, compiled, registry


def run_compiled(source, artifact, *, dependencies=(), inputs=None, binding="result", limits=None, bindings=None, _meter=None):
    """Execute instructions from the validated, serialized compilation artifact."""
    executable, compiled, registry = _validated_program(source, artifact, dependencies, bindings)
    return _execution_receipt(executable, compiled, inputs, binding, limits, registry, meter=_meter)


def invoke_compiled(source, artifact, *, binding, arguments, dependencies=(), limits=None, bindings=None):
    """Invoke a named function from the validated typed IR using exact host arguments."""
    executable, compiled, registry = _validated_program(source, artifact, dependencies, bindings)
    checked = check(executable, bindings=registry)
    return _execute_checked(checked, {}, binding, _limits(limits), arguments,
                            origins=_execution_origins(executable, compiled))


def _block_runner(source, artifact, limits, dependencies, bindings=None):
    """Bounded fresh interpreter for each invocation of one validated block."""
    executable, compiled, registry = _validated_program(source, artifact, dependencies, bindings)
    checked = check(executable, bindings=registry)
    limits = _limits(limits)

    def run(inputs, binding, *, guard=None):
        _unchanged_implementation()
        return _execution_receipt(executable, compiled, inputs, binding, limits, registry,
                                  checked=checked, guard=guard)
    return run


def run_compiled_many(source, artifact, input_rows, *, dependencies=(), binding="result", limits=None, bindings=None):
    """Validate original code once and stream independent receipts in input order.

    Each row uses a fresh interpreter and the same limits as an individual call.
    Callers control the input stream and may stop consuming it at any point.
    """
    run = _block_runner(source, artifact, limits, dependencies, bindings)
    return (run(inputs, binding) for inputs in input_rows)


def _limits(value):
    if value is None:
        value = Limits()
    if isinstance(value, dict):
        if set(value) != set(CEILINGS):
            raise LanguageError("INVALID_LIMITS", "all and only the defined execution budgets are required")
        try:
            value = Limits(**value)
        except (TypeError, ValueError) as error:
            raise LanguageError("INVALID_LIMITS", str(error)) from None
    if not isinstance(value, Limits):
        raise LanguageError("INVALID_LIMITS", "expected execution limits")
    for name, ceiling in CEILINGS.items():
        if getattr(value, name) > ceiling:
            raise LanguageError("RESOURCE_LIMIT", f"host ceiling for {name} is {ceiling}")
    return value


def decode_type_arguments(value):
    """Decode nominal type tags as data; only the source checker gives meaning."""
    budget = [65536]
    def component(item, depth=0):
        budget[0] -= 1
        if depth > 128 or budget[0] < 0:
            raise LanguageError("INPUT_RESOURCE_LIMIT", "nominal type tags exceed their node or depth bound")
        if type(item) is dict:
            if (set(item) != {"name", "arguments"} or type(item["name"]) is not str
                    or not 0 < len(item["name"]) <= 1024 or type(item["arguments"]) is not list):
                raise LanguageError("INPUT_VALUE", "invalid nominal type descriptor")
            return Type(item["name"], component(item["arguments"], depth + 1))
        if type(item) is list:
            if len(item) > 65536:
                raise LanguageError("INPUT_RESOURCE_LIMIT", "too many nominal type components")
            return tuple(component(v, depth + 1) for v in item)
        if item is None or type(item) is str and len(item) <= 4096 or type(item) is int and item.bit_length() <= 64:
            return item
        raise LanguageError("INPUT_VALUE", "invalid nominal type component")
    if type(value) is not list:
        raise LanguageError("INPUT_VALUE", "nominal type arguments must be a list")
    result = component(value)
    if any(not (isinstance(typ, Type) or type(typ) is int and 0<=typ<=65536) for typ in result):
        raise LanguageError("INPUT_VALUE", "nominal arguments require type descriptors or bounded size indices")
    return result


def decode_value(value, depth=0):
    """Decode explicit exact input values; JSON floats are never approximated."""
    if depth > 64:
        raise LanguageError("INPUT_RESOURCE_LIMIT", "input nesting exceeds64")
    if type(value) in (bool, str):
        if isinstance(value, str) and len(value.encode("utf-8")) > 1_000_000:
            raise LanguageError("INPUT_RESOURCE_LIMIT", "string input is too large")
        return value
    if type(value) is int:
        if value.bit_length() > 16384:
            raise LanguageError("INPUT_RESOURCE_LIMIT", "input integer is too large")
        return Fraction(value)
    if isinstance(value, list):
        if len(value) > 65536:
            raise LanguageError("INPUT_RESOURCE_LIMIT", "input collection is too large")
        return tuple(decode_value(v, depth + 1) for v in value)
    if not isinstance(value, dict):
        raise LanguageError("INPUT_VALUE", "inputs use exact integers, tagged rationals, booleans, strings or arrays")
    kind = value.get("kind")
    if type(kind) is not str:
        raise LanguageError("INPUT_VALUE", "tagged input kind must be a string")
    if kind == 'complex' and set(value) == {'kind','component_type','real','imag'}:
        components = decode_type_arguments([value['component_type']])
        if len(components) != 1 or type(components[0]) is not Type or components[0].name == '$TypeVariable':
            raise LanguageError('INPUT_VALUE','complex component type must be concrete')
        try: typ = complex_type(components[0])
        except LanguageError as error:
            raise LanguageError('INPUT_VALUE',error.message) from None
        result = ComplexValue(components[0],decode_value(value['real'],depth+1),decode_value(value['imag'],depth+1))
        if not matches_value(typ,result):
            raise LanguageError('INPUT_VALUE','complex payload differs from its declared component type')
        return result
    if kind in {"number", "quantity", "affine_point"}:
        number = parse_rational(value.get("value"))
        if kind == "number" and set(value) == {"kind", "value"}:
            return number
        if kind == "affine_point" and set(value) == {"kind", "value", "unit", "origin"}:
            return AffinePoint.from_coordinate(number, value["unit"], value["origin"])
        if kind == "affine_point" and set(value) == {"kind", "value", "dimension", "origin"} and type(value["dimension"]) is list:
            return AffinePoint(number, tuple(value["dimension"]), value["origin"])
        fields = set(value) - {"kinds"}
        if kind == "quantity" and fields == {"kind", "value", "unit"}:
            if type(value["unit"]) is not str:
                raise LanguageError("INPUT_VALUE", "unit must be a string")
            dimension, scale = unit_info(value["unit"])
            if "kinds" in value:
                return quantity_kinds.KindedQuantity(number * scale,dimension,quantity_kinds.from_wire(value["kinds"]))
            return Quantity(number * scale, dimension)
        if kind == "quantity" and fields == {"kind", "value", "dimension"}:
            try:
                if "kinds" in value:
                    return quantity_kinds.KindedQuantity(number,tuple(value["dimension"]),quantity_kinds.from_wire(value["kinds"]))
                return Quantity(number, tuple(value["dimension"]))
            except (TypeError, ValueError):
                raise LanguageError("INPUT_VALUE", "quantity dimension is invalid") from None
    if kind in {"bool", "string"} and set(value) == {"kind", "value"}:
        if type(value["value"]) is (bool if kind == "bool" else str):
            return decode_value(value["value"], depth + 1)
    if kind == "array" and set(value) == {"kind", "items"} and isinstance(value["items"], list):
        return decode_value(value["items"], depth + 1)
    if kind in {"record", "enum"}:
        # The exact encoder determines the public names; no dynamic imports.
        arguments = decode_type_arguments(value["type_arguments"]) if "type_arguments" in value else ()
        if kind == "record" and set(value) in ({"kind", "fields"}, {"kind", "type", "fields"}, {"kind", "type", "fields", "type_arguments"}) and isinstance(value["fields"], dict):
            if "type" in value and type(value["type"]) is not str:
                raise LanguageError("INPUT_VALUE", "record type name must be a string")
            fields = {k: decode_value(v, depth + 1) for k, v in value["fields"].items()}
            return RecordValue(value["type"], fields, arguments) if value.get("type") is not None else fields
        if kind == "enum" and set(value) in ({"kind", "type", "case", "values"}, {"kind", "type", "case", "values", "type_arguments"}) and isinstance(value["values"], list):
            if type(value["type"]) is not str or type(value["case"]) is not str or len(value["values"]) > 65536:
                raise LanguageError("INPUT_VALUE", "enum type, case or payload is malformed")
            return EnumValue(value["type"], value["case"], tuple(decode_value(v, depth + 1) for v in value["values"]), arguments)
    raise LanguageError("INPUT_VALUE", "unknown or malformed input value")


def run_source(source, *, dependencies=(), inputs=None, binding="result", limits=None, bindings=None, _meter=None):
    _, _, compiled, executable = _prepare(source, dependencies, bindings=bindings)
    _require_executable_study(compiled)
    return _execution_receipt(executable, compiled, inputs, binding, limits, bindings, meter=_meter)


def _require_executable_study(compiled):
    if "investigation" in compiled:
        raise LanguageError("INVESTIGATION_EFFECT", "a dependency plan cannot execute as a pure program",
                            Span(**compiled["investigation"]["span"]))
    if compiled["execution_plan"]["semantics"] == "classified-scientific-study-graph/1":
        graph = compiled["scientific"]
        study = next(node for node in graph["nodes"] if node["identity"] == graph["study"])
        raise LanguageError("SCI_RSI_UNSUPPORTED", "the scientific graph requires a qualified execution method",
                            Span(**study["origin"]["span"]))


def _execution_origins(executable, compiled):
    """Bind each actual runtime node to its validated original module bytes."""
    symbols = {row['linked_name']: row['source_sha256'] for row in compiled['lock']['symbols']}
    origins = {None: compiled['source_sha256']}
    def visit(value, owner):
        if isinstance(value, Node):
            origins[id(value)] = owner
            for child in value.fields.values(): visit(child, owner)
        elif isinstance(value, Mapping):
            for child in value.values(): visit(child, owner)
        elif isinstance(value, (tuple, list)):
            for child in value: visit(child, owner)
    for declaration in executable.declarations:
        visit(declaration, symbols.get(declaration.get('name'), compiled['source_sha256']))
    return origins


def _guard_receipt(source, artifact, inputs, binding, limits, dependencies, guard):
    """Keep guard diagnostics out of the public compiled artifact and receipt."""
    executable, compiled, registry = _validated_program(source, artifact, dependencies, None)
    return _execution_receipt(executable, compiled, inputs, binding, limits, registry, guard=guard)


def _execution_receipt(executable, compiled, inputs, binding, limits, bindings, *, checked=None, guard=None,
                       meter=None, expected_refusal=None, archive=None):
    if type(binding) is not str or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]{0,511}", binding):
        raise LanguageError("BINDING_NAME", "binding must be a bounded source identifier")
    limits = _limits(limits)
    if inputs is None:
        inputs = {}
    if not isinstance(inputs, Mapping):
        raise LanguageError("INPUT_FIELDS", "inputs must map declared names to exact values")
    encoded_inputs = {name: encode_value(value) for name, value in inputs.items()}
    if any(type(name) is not str for name in encoded_inputs):
        raise LanguageError("INPUT_FIELDS", "inputs must map declared names to exact values")
    encoded_inputs = _resolve_input_names(compiled, encoded_inputs)
    policy = execution_refusal.budget()
    if expected_refusal is not None:
        execution_refusal.match_originals(expected_refusal, compiled, encoded_inputs)
        policy = expected_refusal["record_budget"]
    meter = {} if meter is None else meter
    if type(meter) is not dict:
        raise TypeError("Execution meter must be a dictionary")
    meter.clear()
    if archive is not None:
        if expected_refusal is not None or compiled.get("foreign_bindings") or bindings or guard:
            raise LanguageError("TRACE_EFFECTS", "Segmented replay requires a pure scientific calculation")
        archive.start(compiled, encoded_inputs, binding, asdict(limits))
    # Keep the original public wire in the receipt and only link the runtime copy.
    from .flood_study import link_input_nominals

    execution_inputs, output_aliases, nested_names = encoded_inputs, {}, {}
    if "study_binding" in compiled["execution_plan"]:
        names = compiled["scientific"]["execution"]["input_nominal_names"]
        execution_inputs = {name: link_input_nominals(value, names) for name, value in encoded_inputs.items()}
    elif encoded_inputs:
        names, nested_names = _public_nominal_aliases(compiled["lock"])
        if names:
            execution_inputs = {name: link_input_nominals(value, names) for name, value in encoded_inputs.items()}
            if execution_inputs != encoded_inputs:
                # Return imported output tags in the selected public input dialect.
                output_aliases = {linked: original for original, linked in names.items()}
    if nested_names:
        checked = check(executable, bindings=bindings) if checked is None else checked
        execution_inputs = {
            name: _link_nested_nominals(value, checked.input_types.get(name), checked, nested_names, output_aliases)
            for name, value in execution_inputs.items()
        }
    inputs = {name: decode_value(value) for name, value in execution_inputs.items()}
    outcome, error = "SUCCESS", None
    try:
        active_checked = check(executable, bindings=bindings) if checked is None else checked
        result = _execute_checked(active_checked, inputs, binding, limits,
                                  origins=_execution_origins(executable, compiled), guard=guard, meter=meter, archive=archive)
        trace, steps = result.trace, result.steps
        try:
            value = encode_value(result.value)
            if output_aliases:
                value = link_input_nominals(value, output_aliases)
        except LanguageError as failure:
            # Encoding is part of the evidence-producing path. If it rejects a
            # result, retain the already completed execution attempt faithfully.
            failure.execution_trace = trace
            failure.execution_steps = steps
            raise
    except LanguageError as failure:
        outcome = "RESOURCE_LIMIT" if "RESOURCE_LIMIT" in failure.code else "FAILED"
        value = None
        trace = getattr(failure, "execution_trace", ())
        steps = getattr(failure, "execution_steps", 0)
        error = {"code": failure.code, "message": failure.message, "span": export(failure.span)}
        if getattr(failure, 'source_sha256', None) is not None:
            error['source_sha256'] = failure.source_sha256
    _unchanged_implementation()
    if archive is not None:
        # The archive has sole custody of the events. Never pass off an
        # empty in-memory prefix as a complete execution/1 receipt.
        return archive.finish(outcome, value, error, meter)
    receipt = {
        "format": RECEIPT_FORMAT, "source_sha256": compiled["source_sha256"],
        "compiled_identity": compiled["identity"], "lock": deepcopy(compiled["lock"]),
        "binding": binding, "inputs": encoded_inputs, "limits": asdict(limits),
        "outcome": outcome, "value": value, "diagnostic": error,
        "trace": _typed_tree(trace, {}), "steps": steps,
        "authority": {"execution_completed": outcome == "SUCCESS", "verified_compilation": False,
                      "scientific_qualification": False, "rsi_eligibility": False},
    }
    # Keep v1 bytes and the original identity definition. A body can
    # fit exactly while the additional identity field crosses the cap.
    stage = "receipt_body"
    try:
        receipt["identity"] = digest(receipt, _policy=policy)
        stage = "receipt_identity"
        canonical(receipt, _policy=policy)
    except LanguageError as failure:
        if failure.code != "ARTIFACT_RESOURCE_LIMIT":
            raise
        return execution_refusal.terminal(receipt, meter, stage, policy=policy)
    return receipt


def replay_source(source, receipt, *, dependencies=(), inputs=None, bindings=None, _meter=None):
    if type(receipt) is bytes:
        receipt = decode_receipt(receipt)
    if type(receipt) is dict and receipt.get("format") == execution_refusal.FORMAT:
        snapshot = decode_receipt(canonical(receipt))
        return execution_refusal.replay(source, snapshot, dependencies, inputs, bindings,
                                        {} if _meter is None else _meter)
    if not isinstance(receipt, dict) or receipt.get("format") != RECEIPT_FORMAT:
        raise LanguageError("RECEIPT_FORMAT", "Expected an execution or refusal receipt at version 1. Preserve the original, then use the corresponding replay reader.")
    required = {"format", "source_sha256", "compiled_identity", "lock", "binding", "inputs", "limits",
                "outcome", "value", "diagnostic", "trace", "steps", "authority", "identity"}
    if (set(receipt) != required or not isinstance(receipt["inputs"], dict)
            or type(receipt["binding"]) is not str
            or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]{0,511}", receipt["binding"])):
        raise LanguageError("RECEIPT_FIELDS", "execution receipt fields are incomplete or unknown")
    body = {k: v for k, v in receipt.items() if k != "identity"}
    if digest(body) != receipt["identity"]:
        raise LanguageError("RECEIPT_IDENTITY", "receipt content identity does not match")
    limits = _limits(receipt["limits"])
    decoded = {k: decode_value(v) for k, v in receipt["inputs"].items()} if inputs is None else inputs
    rebuilt = run_source(source, dependencies=dependencies, inputs=decoded, binding=receipt["binding"],
                         limits=limits, bindings=bindings, _meter=_meter)
    if canonical(receipt) != canonical(rebuilt):
        raise LanguageError("REPLAY_MISMATCH",
                            "source, imports, scientific evidence, bindings, inputs, budget, trace, result or implementation changed")
    return rebuilt


def capabilities(*, parser=None):
    """Preserve prior report keys as projections of the installed registry."""
    from .registry import PROOF_COMMANDS, STUDY_COMMANDS, WORKFLOW_COMMANDS, registry

    view = registry(parser=parser)
    by_family = lambda family: [name for name, row in view["profiles"].items() if row["family"] == family]
    return {
        "registry": view,
        "language": "1.0", "specification": "SCL-1.0-DRAFT-6", "profile": "exact-computation/1",
        "implemented": ["complete_draft_syntax_recognition", "exact_rational_arithmetic",
            "dimensional_quantities", "exact_complex_values", "rectangular_arrays", "records_and_enums", "functions_and_closures",
            "bounded_control_flow", "pattern_matching", "pinned_local_modules", "typed_source_ir",
            "validated_ir_execution", "source_bound_execution_replay", "generic_type_aliases", "generic_functions",
            "generic_records_and_enums", "integer_size_generics", "recursive_nominal_types",
            "scalar_linear_bounded_mean_certificate_adapter"],
        "execution_scope": "Exact finite values. Unshaped Array<T> is admitted at rank1; explicit shapes admit higher rank. Parallel collections use a serial reference scheduler.",
        "study_methods": {
            "commands": list(STUDY_COMMANDS),
            "solver_coverage": view["source"]["solver_coverage"],
            "one_program": {
                "command": "study SOURCE [--output PATH] [--receipt PATH] [--json]",
                "profiles": by_family("study"),
                "inverse": "At most 256 joint hypotheses, calibrated scalar instruments, "
                           "nested additive error limits, optional minimization over feasible inputs.",
                "geometry": "One convex solid per supported OBJ, ASCII STL, STEP or IGES file.",
                "enclosed": "Continuous parameter bounds, nonlinear rational rates, moving faces, "
                            "inventory checks, fit and confirmation, bounded minimization.",
            },
            "source_profile": "affine-balance/v1",
            "scope": "1 to 12 same-dimension states with constant forcings and a linear invariant. "
                     "Euler or midpoint with continuous error bounds. Scheduled measurements or observed first passage.",
            "registered_interfaces": sorted(view["source"]["registered_interfaces"]),
            "kernel_proof_established": False, "empirical_qualification_established": False,
        },
        "scientific_workflow": {
            "commands": list(WORKFLOW_COMMANDS),
            "evidence_constructors": sorted(view["source"]["constructors"]),
            "physical_equations": ["algebraic", "first_order_ode", "initial_conditions",
                "cartesian_polynomial_pde", "dirichlet_and_derivative_face_conditions"],
            "physical_candidate_scopes": ["specified_sample_times", "polynomial_identity_on_closed_time_interval",
                "polynomial_identity_on_cartesian_space_time_box"],
        },
        "compiler_proof": {
            "commands": list(PROOF_COMMANDS),
            "profile": "canonical-closed-pure-expression/1",
            "profiles": by_family("compiler-proof"),
            "direct_function_values": ["Integer", "Rational", "Bool", "difference_quantity", "affine_point"],
            "checks": ["original_source_bytes", "typed_ir_lowering", "source_and_ir_evaluation", "execution_trace"],
            "requires_host_selected_lean": True,
        },
        "not_established": ["full_language_conformance", "verified_compilation", "native_execution_backend",
            "native_recursive_nominal_proofs", "scientific_method_library", "physical_interaction",
            "stochastic_execution", "full_empirical_pipeline", "all_pilot_profiles", "rsi_qualification"],
        "capability_dimensions": {
            "representation": {
                "status": "IMPLEMENTED_LOCAL",
                "exact_scopes": ["complete_draft_syntax_recognition", "typed_source_ir", "source_bound_module_identities"],
                "scope_note": "Syntax and typed-source representation do not establish execution, proof, or scientific validity.",
            },
            "execution": {
                "status": "IMPLEMENTED_LOCAL",
                "exact_scopes": ["validated_ir_execution", "source_bound_execution_replay"],
                "scope_note": "Exact finite values; parallel collections use the serial reference scheduler.",
                "native_execution_established": False,
            },
            "formal_support": {
                "status": "PARTIAL",
                "exact_scopes": ["scalar_linear_bounded_mean_certificate_adapter",
                    "canonical-closed-pure-expression/1", "canonical-closed-immutable-bindings/1",
                    "canonical-closed-typed-immutable-bindings/1", "canonical-locked-pure-module-bindings/1",
                    "canonical-pure-direct-function-call/1"],
                "scope_note": "Formal evidence is limited to the named claim or compiler fragment and its explicit premises.",
                "verified_compilation_established": False,
                "empirical_validity_established_by_proof": False,
            },
            "empirical_support": {
                "status": "PARTIAL",
                "exact_scopes": ["constructor_specific_supplied_evidence"],
                "scope_note": "Evidence constructors retain their declared method, data, regime, and independence limits; inventory is not validation.",
                "physical_qualification_established": False,
            },
            "qualification": {
                "status": "NOT_ESTABLISHED",
                "exact_scopes": [],
                "scientific_qualification_established": False,
                "external_institutional_approval_established": False,
                "rsi_eligibility_established": False,
            },
        },
        "capability_inventory_is_all_science_capability": False,
        "scientific_qualification_established": False,
    }
