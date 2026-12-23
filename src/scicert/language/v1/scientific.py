"""Bounded scientific-declaration bindings for the experimental 1.0 frontend.

This is a HOST_PYTHON_BRIDGE, not a verified compiler.  Source constructors are
an explicit closed registry; they never dispatch to a caller-selected Python
function.  Mathematical declarations are built by ``encode_declaration`` and
resolved by ``resolve_context``.  Evidence packets are checked only by the
existing statistical, UQ, observation and validation verifiers.

``bind_source`` performs admission.  ``verify_binding``/``verify_module`` are
separate operations.  A resolved denotation, a BOUND_VERIFIED UQ result or a
local validation decision does not establish native proof, empirical adequacy,
physical qualification, independent review or general multiphysics coverage.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import asdict, dataclass, replace
from fractions import Fraction
import re
from typing import Any, Mapping

from scicert.packages import CATALOG
from scicert import _INITIAL_SCIENTIFIC_BUILD
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError
from scicert.core.identity import build_identity
from scicert.core.scientific_types import (
    Declaration,
    Denotation,
    ResolvedContext,
    decode_declaration,
    encode_declaration,
    resolve_context,
    root_frame,
)
from scicert.core.types import unit_type
from scicert.evidence.observations import verify_real_observation
from scicert.evidence.quantitative_validation import (
    evaluate_interval_validation,
    evaluate_pirt_coverage,
    evaluate_real_validation,
)
from scicert.evidence.statistical_procedures import verify_procedure
from scicert.evidence.uq_certificates import CHANNEL_NAMES, STRICT_MODES, verify_uq, verify_uq_source
from scicert.numerics.rational import rational

from .ast import LanguageError, Module, Node
from . import application_checkers as applications
from .exact_wire import format_rational
from .runtime import Quantity, RecordValue


FORMAT = "scicert-language-scientific-binding/1"
VERIFICATION_FORMAT = "scicert-language-scientific-verification/1"
MAX_ATTACHMENTS = 4096
MAX_ATTACHMENT_BYTES = 16_000_000
MAX_TOTAL_ATTACHMENT_BYTES = 64_000_000
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")

# Constructor names map to existing owned declaration kinds.  ``world`` is
# deliberately absent: source syntax cannot independently admit a nonempty
# physical world.  Arbitrary inline equations are absent as well; the process
# constructor denotes only the existing checked steady-conservation relation.
DECLARATION_CONSTRUCTORS = {
    "dimension": ("dimension", ("exponents",)),
    "affine_unit": ("affine-unit", ("dimension", "scale", "offset")),
    "frame": ("frame", ("dimension", "parent", "transform")),
    "vector": ("vector", ("length", "unit", "frame", "domain")),
    "tensor": ("tensor", ("rows", "columns", "unit", "row_frame", "column_frame", "row_domain", "column_domain")),
    "domain": ("domain", ("frame", "extent", "time")),
    "chart": ("chart", ("domain", "meters_per_coordinate")),
    "physical_chart": ("physical-chart", (
        "domain", "physical_frame", "measure_source", "gradient_source", "operator_source",
        "source_volume", "map", "source_gradient", "source_diffusion",
    )),
    "boundary": ("boundary", ("domain", "regions", "conditions")),
    "space": ("space", ("dimension", "unit", "frame", "domain", "boundary", "extent")),
    "function_space": ("function-space", ("domain", "value_type", "regularity")),
    "norm": ("norm", ("space", "kind", "weight")),
    "random_variable": ("random-variable", ("space", "law", "output_unit")),
    "law": ("law", ("family", "parameter_space", "sample_space")),
    "constitutive": ("constitutive", ("process", "state", "driving", "material", "flux")),
    "process": ("process", ("process", "state_space", "flux_space", "constitutive", "source", "residual")),
    "physical_model": ("model", ("space", "law", "boundary", "processes", "context")),
    "target": ("target", ("model", "output_unit", "mode", "witness")),
    "qoi": ("qoi", ("model", "target", "functional")),
    "transport": ("transport", ("source", "destination", "witness")),
}

OBSERVATION_FIELDS = (
    "id", "study", "source_digest", "source_row", "operator_digest", "calibration_digest",
    "unit", "covariance", "bias_groups", "measurement_uncertainty", "structural_discrepancy", "tolerance",
)
EVIDENCE_CONSTRUCTORS = {
    **CATALOG.constructors,
    "statistical_procedure": ("law", "procedure", "premises", "execution", "risk", "report"),
    "adaptive_graph_review": ("request_digest", "events_digest"),
    "historical_inference": ("source_digest", "target_id", "horizon_id", "horizon_start",
                             "horizon_end", "maximum_useful_width"),
    "uq_certificate": ("mode", "law", "channels", "confidence", "profile"),
    "affine_measure_transport": (
        "model", "law", "support", "target", "slope", "intercept", "slope_unit",
        "computed_enclosure", "channels", "confidence",
    ),
    "public_observation": OBSERVATION_FIELDS,
    "public_interval_observation": OBSERVATION_FIELDS,
    "grouped_bounded_mean": ("protocol_digest", "measurements_digest"),
    "real_validation": ("protocol", "pirt", "pirt_coverage", "observations", "world_analysis", "discrepancy", "scope", "review"),
    "interval_validation": ("protocol", "pirt", "pirt_coverage", "observations", "world_analysis", "discrepancy", "scope", "review"),
}
CONSTRUCTORS = frozenset({"root_frame", "unresolved", *DECLARATION_CONSTRUCTORS, *EVIDENCE_CONSTRUCTORS})

# The runtime represents every numeric literal as Fraction.  Only these wire
# fields are integers; all other exact numbers become canonical rational text.
# Array items inherit their field name (unit, exponents and data partitions).
INTEGER_FIELDS = frozenset({
    "dimension", "extent", "length", "rows", "columns", "unit", "value_unit",
    "output_unit", "slope_unit", "exponents", "calibration_partition", "test_partition",
})

AUTHORITY = {
    "source_translation": "HOST_PYTHON_BRIDGE",
    "admission_is_verification": False,
    "verified_compilation_established": False,
    "native_proof_established": False,
    "empirical_qualification_established": False,
    "physical_qualification_established": False,
    "independent_users_or_review_established": False,
    "full_multiphysics_coverage_established": False,
}


def _require(condition: bool, code: str, message: str, node: Node | None = None) -> None:
    if not condition:
        raise LanguageError(code, message, node.span) if node else LanguageError(code, message)


def _properties(node: Node, *, single: bool) -> dict[str, Node]:
    result = {}
    for member in node["members"]:
        _require(member.kind == "property", "SCIENTIFIC_UNSUPPORTED_MEMBER",
                 "Inline model variables, equations and constraints have no admitted lowering", member)
        _require(member["name"] not in result, "SCIENTIFIC_DUPLICATE_FIELD",
                 f"Duplicate scientific field {member['name']}", member)
        result[member["name"]] = member["value"]
    if single:
        _require(set(result) == {"definition"}, "SCIENTIFIC_FIELDS",
                 f"{node['category']} requires exactly one definition property", node)
    _require(bool(result), "SCIENTIFIC_FIELDS", "A scientific block cannot be empty", node)
    return result


def _callee_name(node: Node):
    if node.kind != "call":
        return None
    callee = node["callee"]
    if callee.kind == "name":
        return callee["name"]
    if callee.kind == "field" and callee["value"].kind == "name":
        return callee["value"]["name"] + "." + callee["name"]
    return None


def _constructor(node: Node) -> tuple[str, tuple[Node, ...]]:
    name = _callee_name(node)
    _require(name is not None, "SCIENTIFIC_CONSTRUCTOR", "Expected a scientific constructor", node)
    _require(name in CONSTRUCTORS or applications.profile(name) is not None, "SCIENTIFIC_UNSUPPORTED_CONSTRUCTOR",
             f"Unsupported scientific constructor {name}", node)
    return name, node["arguments"]


class _Lowerer:
    def __init__(self, module: Module, pure: tuple[Node, ...], *, bindings=None, literal_audit=False):
        from dataclasses import replace
        self.prefix = replace(module, declarations=pure)
        self.bindings = bindings
        # Check the complete pure prefix even when a scientific payload does not
        # reference every declaration. Foreign calls use only explicitly admitted
        # ForeignBinding contracts; scientific syntax never supplies a handler.
        from .checker import check
        check(self.prefix, bindings=bindings)
        self.pure_names = {declaration.get("name") for declaration in pure}
        if literal_audit:
            # The archive audit reads its literals without initializing typed computation.
            self.prefix = replace(module, declarations=())
        self.evaluated: dict[int, Any] = {}

    def evaluate(self, expression: Node) -> Any:
        from .runtime import execute
        key = id(expression)
        if key not in self.evaluated:
            name = "_scientific_expression"
            while name in self.pure_names:
                name += "_"
            binding = Node("let", {"name": name, "type": None, "value": expression}, expression.span)
            run = execute(self.prefix.__class__(
                self.prefix.source, self.prefix.name, self.prefix.version,
                self.prefix.declarations + (binding,), self.prefix.language,
            ), binding=name, bindings=self.bindings)
            self.evaluated[key] = run.value
        return self.evaluated[key]

    def arguments(self, node: Node, names: tuple[str, ...], *, optional: tuple[str, ...] = ()) -> dict[str, Any]:
        arguments = node["arguments"]
        fields = (*names, *optional)
        _require(len(names) <= len(arguments) <= len(fields), "SCIENTIFIC_CONSTRUCTOR_ARITY",
                 f"Constructor requires {len(names)} to {len(fields)} arguments", node)
        named = [argument["name"] is not None for argument in arguments]
        _require(all(named) or not any(named), "SCIENTIFIC_ARGUMENT_ORDER",
                 "Use all positional or all named constructor arguments", node)
        operator = CATALOG.operators.get(_callee_name(node))
        result = {}
        for index, argument in enumerate(arguments):
            name = argument["name"] if argument["name"] is not None else fields[index]
            _require(name in fields and name not in result, "SCIENTIFIC_CONSTRUCTOR_ARGUMENT",
                     f"Unknown or duplicate constructor argument {name}", argument)
            # The package owns numeric decoding inside these arguments. A scientist's
            # record keys can therefore coincide with legacy integer field names.
            integer_fields = frozenset() if operator and name in operator.rational_arguments else INTEGER_FIELDS
            result[name] = self.value(argument["value"], field=name, integer_fields=integer_fields)
        _require(set(names) <= set(result), "SCIENTIFIC_CONSTRUCTOR_ARITY",
                 "Missing constructor arguments", node)
        return result

    def value(self, node: Node, *, field: str | None = None, integer_fields=INTEGER_FIELDS) -> Any:
        name = _callee_name(node)
        if name is not None:
            if "." in name and name in CATALOG.operators:
                namespace = name.partition(".")[0]
                _require(namespace not in self.pure_names, "SCIENTIFIC_PACKAGE_SHADOWED",
                         f"Local declaration shadows scientific package {namespace}", node)
            if name == "unresolved":
                _require(not node["arguments"], "SCIENTIFIC_CONSTRUCTOR_ARITY",
                         "unresolved requires no arguments", node)
                return None
            if name == "root_frame":
                values = self.arguments(node, ("id", "dimension"))
                return root_frame(values["id"], values["dimension"])
            if name in DECLARATION_CONSTRUCTORS:
                kind, fields = DECLARATION_CONSTRUCTORS[name]
                values = self.arguments(node, ("id", *fields))
                identifier = values.pop("id")
                raw = encode_declaration(identifier, kind, values)
                return decode_declaration(raw, expected_source_digest=raw_digest(raw))
            extension = applications.profile(name)
            if extension is not None:
                return {"format": extension.format, **self.arguments(node, extension.fields)}
            if name in EVIDENCE_CONSTRUCTORS:
                values = self.arguments(
                    node, EVIDENCE_CONSTRUCTORS[name],
                    optional=("execution",) if name == "parallel_computation" else (),
                )
                if name in CATALOG.constructors:
                    operator = CATALOG.operators[name]
                    return {"format": "scicert-language-" + operator.name.replace("_", "-") + "/1", **values}
                formats = {
                    "statistical_procedure": "scicert-statistical-procedure/0.1",
                    "adaptive_graph_review": "scicert-language-adaptive-graph-review/1",
                    "historical_inference": "scicert-language-historical-inference/1",
                    "uq_certificate": "scicert-uq-certificate/0.1",
                    "affine_measure_transport": "scicert-language-affine-measure-transport/1",
                    "public_observation": "scicert-public-observation/0.1",
                    "public_interval_observation": "scicert-public-observation/0.2",
                    "grouped_bounded_mean": "scicert-language-grouped-bounded-mean/1",
                    "real_validation": "scicert-real-quantitative-validation/0.1",
                    "interval_validation": "scicert-interval-quantitative-validation/0.1",
                }
                return {"format": formats[name], **values}
        if node.kind == "array":
            return [self.value(item, field=field, integer_fields=integer_fields) for item in node["items"]]
        if node.kind == "record_value":
            result = {}
            for member in node["members"]:
                _require(member["name"] not in result, "SCIENTIFIC_DUPLICATE_FIELD",
                         f"Duplicate record field {member['name']}", member)
                result[member["name"]] = self.value(member["value"], field=member["name"], integer_fields=integer_fields)
            return result
        return self.host_value(self.evaluate(node), field=field, node=node, integer_fields=integer_fields)

    def host_value(self, value: Any, *, field: str | None, node: Node, integer_fields=INTEGER_FIELDS) -> Any:
        if type(value) is Fraction:
            if field in integer_fields:
                _require(value.denominator == 1, "SCIENTIFIC_INTEGER_REQUIRED",
                         f"{field} requires an integer", node)
                return value.numerator
            return format_rational(value)
        if type(value) in (bool, str) or value is None:
            return value
        if type(value) is int and type(value) is not bool:
            _require(field in integer_fields, "SCIENTIFIC_VALUE", "Unexpected host integer", node)
            return value
        if type(value) in (tuple, list):
            return [self.host_value(item, field=field, node=node, integer_fields=integer_fields) for item in value]
        if isinstance(value, RecordValue):
            value = value.fields
        if isinstance(value, Mapping):
            _require(all(type(key) is str for key in value), "SCIENTIFIC_VALUE",
                     "Scientific record keys must be strings", node)
            return {key: self.host_value(item, field=key, node=node, integer_fields=integer_fields) for key, item in value.items()}
        # In particular, do not erase a Quantity's dimension or accept a source
        # closure/Declaration as a wire value or evidence witness.
        raise LanguageError("SCIENTIFIC_VALUE",
                            f"Unsupported scientific value of type {type(value).__name__}", node.span)


def _check_uq_admission(value: dict[str, Any], node: Node) -> None:
    _require(value["mode"] in STRICT_MODES, "SCIENTIFIC_UNSUPPORTED_UQ_MODE",
             "Only strict /v2 UQ modes are admitted; legacy modes remain outside this adapter", node)
    channels = value["channels"]
    _require(type(channels) is dict and set(channels) == CHANNEL_NAMES,
             "SCIENTIFIC_UQ_CHANNELS", "All and only the six UQ channels are required", node)
    for name, channel in channels.items():
        _require(type(channel) is dict and set(channel) == {"bound", "basis"},
                 "SCIENTIFIC_UQ_CHANNELS", f"Invalid {name} channel", node)
        _require(type(channel["basis"]) is str and bool(channel["basis"]),
                 "SCIENTIFIC_UQ_CHANNEL_BASIS", f"Missing {name} channel basis", node)
        if channel["bound"] is not None:
            _require(type(channel["bound"]) is str, "SCIENTIFIC_UQ_CHANNEL_BOUND",
                     f"{name} bound must be exact rational text or unresolved()", node)
            _require(rational(channel["bound"]) >= 0, "SCIENTIFIC_UQ_CHANNEL_BOUND",
                     f"{name} bound cannot be negative", node)


def _check_observation_admission(value: dict[str, Any], node: Node) -> None:
    for key in ("id", "study", "source_digest", "operator_digest", "calibration_digest"):
        _require(type(value[key]) is str and bool(value[key]), "SCIENTIFIC_OBSERVATION_IDENTITY",
                 f"Invalid observation {key}", node)
    for key in ("source_digest", "operator_digest", "calibration_digest"):
        _require(_DIGEST.fullmatch(value[key]) is not None, "SCIENTIFIC_SOURCE_DIGEST",
                 f"Invalid observation {key}", node)
    try:
        unit_type(value["unit"])
    except VerificationError as error:
        raise LanguageError(error.code, "Invalid observation measurement unit", node.span) from error
    row = value["source_row"]
    _require(type(row) is dict and "row_key" in row and "row_key_column" in row,
             "SCIENTIFIC_OBSERVATION_MAPPING", "Observation source row mapping is required", node)


def _observation_references(value: Any, node: Node) -> list[str]:
    _require(type(value) is list and bool(value), "SCIENTIFIC_OBSERVATION_REFERENCE",
             "Validation requires observation block names", node)
    _require(all(type(item) is str and bool(item) for item in value) and len(set(value)) == len(value),
             "SCIENTIFIC_OBSERVATION_REFERENCE", "Observation references must be unique nonempty names", node)
    return value


@dataclass(frozen=True)
class ScientificBinding:
    """One admitted source block; private values are exposed as defensive copies."""

    name: str
    category: str
    profile: str
    language_source_sha256: str
    _value: Any
    _physical_model: Any = None
    module_lock_sha256: str | None = None
    application_version: str | None = None

    @property
    def value(self) -> Any:
        return deepcopy(self._value)

    def verify(self, *, attachments: Mapping[str, bytes] | None = None,
               request: bytes | None = None, proof_backend=None) -> dict[str, Any]:
        return verify_binding(self, attachments=attachments, request=request,
                              proof_backend=proof_backend)


@dataclass(frozen=True)
class BoundScientificModule:
    """A complete admitted module and its source-indexed mathematical context."""

    source_sha256: str
    module: str
    version: str
    bindings: tuple[ScientificBinding, ...]
    _declarations: dict[str, Declaration]
    _anchors: dict[str, Denotation]
    _context: ResolvedContext
    module_lock_sha256: str | None = None

    @property
    def declarations(self) -> dict[str, Declaration]:
        return deepcopy(self._declarations)

    @property
    def context(self) -> ResolvedContext:
        return deepcopy(self._context)

    @property
    def obligations(self) -> tuple[dict[str, Any], ...]:
        return deepcopy(self._context.obligations)

    @property
    def authority(self) -> dict[str, Any]:
        return deepcopy(AUTHORITY)

    def binding(self, name: str) -> ScientificBinding:
        for binding in self.bindings:
            if binding.name == name:
                return binding
        raise LanguageError("SCIENTIFIC_BINDING_NAME", f"Unknown scientific binding {name}")

    def verify(self, *, attachments: Mapping[str, bytes] | None = None,
               requests: Mapping[str, bytes] | None = None,
               proof_backend=None) -> dict[str, Any]:
        return verify_module(self, attachments=attachments, requests=requests,
                             proof_backend=proof_backend)


def _resolve_scientific_module(raw, dependencies):
    from .modules import digest, resolve
    from .parser import parse

    root = parse(raw)
    if type(dependencies) in (tuple, list) and not dependencies and all(
            node.kind != "import" for node in root.declarations):
        return root, None
    linked = resolve(raw, dependencies)
    lock = linked.lock
    for node, symbol in zip(linked.module.declarations, lock["symbols"], strict=True):
        if symbol["source_sha256"] == root.source_sha256:
            continue
        origin = f"{symbol['module']}@{symbol['version']}::{symbol['original_name']}"
        _require(node.kind != "scientific", "SCIENTIFIC_DEPENDENCY_UNSUPPORTED",
                 f"Scientific declaration {origin} requires admission in its own module", node)
        _require(node.kind in {"let", "function", "record", "enum", "type_alias"}
                 and (node.kind != "function" or node["effects"] == ("pure",)),
                 "SCIENTIFIC_DEPENDENCY_EFFECT", f"Scientific modules require pure imports: {origin}", node)
    # Imports disappear from the linked AST. Check root ordering before that transformation.
    seen_science = False
    for node in root.declarations:
        if node.kind == "scientific":
            seen_science = True
        elif node.kind == "import":
            _require(not seen_science, "SCIENTIFIC_DECLARATION_ORDER",
                     "Imports must precede scientific blocks", node)
    return linked.module, digest(lock) if len(lock["modules"]) > 1 else None


def _has_literal_reference_audit(module: Module) -> bool:
    blocks = [node for node in module.declarations if node.kind == "scientific"]
    if len(blocks) != 1 or blocks[0]["category"] != "validation":
        return False
    members = blocks[0]["members"]
    if len(members) != 1 or members[0].kind != "property" or members[0]["name"] != "definition":
        return False
    definition = members[0]["value"]
    extension = applications.profile(_callee_name(definition))
    return (extension is not None and extension.literal_only
            and all(argument["value"].kind == "string" for argument in definition["arguments"]))


def bind_source(source: bytes | str, *, dependencies=(), bindings=None) -> BoundScientificModule:
    """Admit original source through fixed constructors only.

    Pure declarations and explicit pinned imports must precede scientific blocks.
    Imported scientific blocks require a separate admission rule. An installed
    literal audit may accompany typed computation when its declaration
    uses only original string literals. Root foreign declarations are checked only
    against the explicit ``ForeignBinding`` registry. Validation blocks refer to
    observation blocks by name, retaining their exact admitted observation
    mappings instead of accepting a second caller-written copy.
    """
    raw = source.encode("utf-8") if type(source) is str else source
    _require(type(raw) is bytes, "SCIENTIFIC_SOURCE_TYPE", "Source must be original UTF-8 bytes or text")
    try:
        module, module_lock_sha256 = _resolve_scientific_module(raw, dependencies)
        literal_audit = (any(node.kind == "input" for node in module.declarations)
                         and _has_literal_reference_audit(module))
        pure = []
        scientific = []
        seen_science = False
        for declaration in module.declarations:
            if declaration.kind == "scientific":
                _require(declaration["category"] != "question", "SCIENTIFIC_QUESTION_UNSUPPORTED",
                         "Use the typed question compiler for symbolic investigations", declaration)
                seen_science = True
                scientific.append(declaration)
                continue
            _require(not seen_science, "SCIENTIFIC_DECLARATION_ORDER",
                     "Pure declarations must precede scientific blocks", declaration)
            _require(declaration.kind != "input" or literal_audit, "SCIENTIFIC_EXTERNAL_INPUT",
                     "Scientific admission requires closed values for source inputs", declaration)
            _require(declaration.get("name") not in CONSTRUCTORS
                     and applications.profile(declaration.get("name")) is None, "SCIENTIFIC_CONSTRUCTOR_SHADOW",
                     "A source declaration cannot replace a host constructor", declaration)
            pure.append(declaration)
        _require(bool(scientific), "SCIENTIFIC_REQUIRED", "No scientific declarations were supplied")
        lower = _Lowerer(module, tuple(pure), bindings=bindings, literal_audit=literal_audit)
        declarations: dict[str, Declaration] = {}
        anchors: dict[str, Denotation] = {}
        admitted: list[ScientificBinding] = []
        binding_names: set[str] = set()
        validations: list[tuple[Node, dict[str, Any]]] = []

        for declaration in scientific:
            category, name = declaration["category"], declaration["name"]
            _require(name not in lower.pure_names and name not in binding_names,
                     "SCIENTIFIC_DUPLICATE_NAME", f"Duplicate scientific binding {name}", declaration)
            binding_names.add(name)
            if category == "model" and any(member.kind != "property" for member in declaration["members"]):
                from .physical_source import PROFILE, lower_model
                from .physical_models import _model_wire
                model = lower_model(raw, declaration)
                binding = ScientificBinding(name, category, PROFILE, module.source_sha256, _model_wire(model), model)
            elif category in {"model", "distribution"}:
                properties = _properties(declaration, single=False)
                identifiers = []
                for expression in properties.values():
                    constructor, _ = _constructor(expression)
                    _require(constructor == "root_frame" or constructor in DECLARATION_CONSTRUCTORS,
                             "SCIENTIFIC_DECLARATION_CONSTRUCTOR",
                             "Model/distribution properties must be mathematical declarations", expression)
                    value = lower.value(expression)
                    identifier = value.value["id"] if isinstance(value, Denotation) else value.identifier
                    _require(identifier not in declarations and identifier not in anchors,
                             "SCIENTIFIC_DUPLICATE_IDENTIFIER", f"Duplicate mathematical identifier {identifier}", expression)
                    if isinstance(value, Denotation):
                        _require(value.kind == "frame", "SCIENTIFIC_ANCHOR_KIND",
                                 "Only root_frame is an admitted external anchor", expression)
                        anchors[identifier] = value
                    else:
                        _require(isinstance(value, Declaration), "SCIENTIFIC_DECLARATION_CONSTRUCTOR",
                                 "Expected an owned declaration", expression)
                        declarations[identifier] = value
                    identifiers.append(identifier)
                profile = "owned-scientific-denotations/v1"
                binding = ScientificBinding(name, category, profile, module.source_sha256, tuple(identifiers))
            elif category == "assurance":
                from .assurance import PROFILE, validate_plan

                properties = _properties(declaration, single=False)
                value = {key: lower.value(expression, field=key) for key, expression in properties.items()}
                validate_plan(value)
                binding = ScientificBinding(name, category, PROFILE, module.source_sha256, value)
            else:
                _require(category in {"inference", "observation", "validation"},
                         "SCIENTIFIC_UNSUPPORTED_DECLARATION",
                         f"Unsupported scientific declaration category {category}", declaration)
                properties = _properties(declaration, single=True)
                expression = properties["definition"]
                constructor, _ = _constructor(expression)
                extension = applications.profile(constructor)
                if category == "inference":
                    _require(constructor in CATALOG.inference or constructor in {
                        "statistical_procedure", "uq_certificate", "affine_measure_transport",
                        "historical_inference", "grouped_bounded_mean", "adaptive_graph_review"}
                        or extension is not None and extension.category == category,
                             "SCIENTIFIC_INFERENCE_CONSTRUCTOR",
                             "Expected a statistical procedure, UQ certificate, or historical inference", expression)
                elif category == "observation":
                    _require(constructor in {"public_observation", "public_interval_observation"},
                             "SCIENTIFIC_OBSERVATION_CONSTRUCTOR",
                             "Only source-bound public observation constructors are admitted", expression)
                else:
                    _require(constructor in CATALOG.validation
                             or constructor in {"real_validation", "interval_validation"}
                             or extension is not None and extension.category == category,
                             "SCIENTIFIC_VALIDATION_CONSTRUCTOR",
                             "Validation requires an admitted observation composition or selected verifier", expression)
                value = lower.value(expression)
                if constructor in CATALOG.constructors:
                    try:
                        CATALOG.check_arguments(constructor, value)
                    except VerificationError as error:
                        raise LanguageError(error.code, error.message, expression.span) from error
                if extension is not None:
                    extension.admit(constructor, value, expression)
                if constructor in {"grouped_bounded_mean", "adaptive_graph_review"}:
                    for key, item in value.items():
                        if key.endswith("_digest"):
                            _require(type(item) is str and _DIGEST.fullmatch(item),
                                     "SCIENTIFIC_SOURCE_DIGEST", f"{key} requires a SHA-256 identity", expression)
                if constructor == "historical_inference":
                    _require(type(value["source_digest"]) is str and _DIGEST.fullmatch(value["source_digest"]),
                             "SCIENTIFIC_SOURCE_DIGEST", "Expected the original historical packet digest", expression)
                    _require(all(type(value[key]) is str and value[key].strip()
                                 for key in ("target_id", "horizon_id"))
                             and rational(value["horizon_start"]) < rational(value["horizon_end"])
                             and rational(value["maximum_useful_width"]) >= 0,
                             "HISTORICAL_INFERENCE_TARGET", "Name a target and an ordered horizon with a nonnegative width", expression)
                if constructor == "uq_certificate":
                    _check_uq_admission(value, expression)
                if constructor == "affine_measure_transport":
                    from .measure_transport import lower as lower_transport
                    value = lower_transport(value, declarations)
                if constructor in {"public_observation", "public_interval_observation"}:
                    _check_observation_admission(value, expression)
                binding = ScientificBinding(name, category, constructor, module.source_sha256, value,
                                            application_version=extension.version if extension else None)
                if category == "validation" and constructor in {"real_validation", "interval_validation"}:
                    validations.append((declaration, value))
            admitted.append(replace(binding, module_lock_sha256=module_lock_sha256))

        by_name = {binding.name: binding for binding in admitted}
        if any(item._physical_model is not None and item._physical_model.couplings for item in admitted):
            from .physical_source import validate_coupled_interfaces

            validate_coupled_interfaces({item.name: item._physical_model for item in admitted if item._physical_model is not None})
        for declaration, packet in validations:
            references = _observation_references(packet["observations"], declaration)
            observations = []
            for reference in references:
                observation = by_name.get(reference)
                _require(observation is not None and observation.category == "observation",
                         "SCIENTIFIC_OBSERVATION_REFERENCE",
                         f"Validation reference {reference} is not an observation block", declaration)
                observations.append(observation.value)
            packet["observations"] = observations
            expected = ("scicert-interval-quantitative-validation/0.1"
                        if packet["format"] == "scicert-interval-quantitative-validation/0.1"
                        else "scicert-real-quantitative-validation/0.1")
            interval = expected.startswith("scicert-interval")
            for observation in observations:
                is_interval = observation["format"] == "scicert-public-observation/0.2"
                _require(is_interval == interval, "SCIENTIFIC_VALIDATION_OBSERVATION_PROFILE",
                         "Validation and observation interval profiles must agree", declaration)
            # Replace the private packet in the already-created immutable wrapper.
            binding = by_name[declaration["name"]]
            object.__setattr__(binding, "_value", packet)

        context = resolve_context(list(declarations.values()), anchors=anchors)
        return BoundScientificModule(
            module.source_sha256, module.name, module.version, tuple(admitted),
            declarations, anchors, context, module_lock_sha256,
        )
    except VerificationError as error:
        raise LanguageError(error.code, str(error)) from error


# A discoverable synonym for callers that use module terminology.
bind_module = bind_source


COMPILATION_FORMAT = "scicert-language-scientific-compilation/1"


def _wire(value):
    """Export owned dataclasses and tuples as deterministic exact JSON data."""
    if isinstance(value, (Declaration, Denotation)):
        value = asdict(value)
    if isinstance(value, Mapping):
        return {key: _wire(child) for key, child in value.items()}
    if isinstance(value, (tuple, list)):
        return [_wire(child) for child in value]
    return value


def compilation_evidence(binding: BoundScientificModule) -> dict[str, Any]:
    """Retain all admitted denotations and obligations for compiler replay.

    This is an export of a freshly admitted module, not a decoder for arbitrary
    caller-supplied evidence. Compilation and verification remain separate.
    """
    _require(type(binding) is BoundScientificModule, "SCIENTIFIC_BINDING_TYPE",
             "Expected an admitted scientific module")
    context = binding.context
    return _wire({
        "format": COMPILATION_FORMAT,
        "source_sha256": binding.source_sha256,
        **({"module_lock_sha256": binding.module_lock_sha256} if binding.module_lock_sha256 else {}),
        "module": binding.module,
        "version": binding.version,
        "bindings": [{
            "name": item.name,
            "category": item.category,
            "profile": item.profile,
            **({"science_package": CATALOG.operators[item.profile].identity()} if "." in item.profile and item.profile in CATALOG.operators else {}),
            **({"application_version": item.application_version} if item.application_version else {}),
            "language_source_sha256": item.language_source_sha256,
            "value": item.value,
        } for item in binding.bindings],
        "declarations": {key: binding.declarations[key] for key in sorted(binding.declarations)},
        "anchors": {key: asdict(binding._anchors[key]) for key in sorted(binding._anchors)},
        "denotations": {key: context.denotations[key] for key in sorted(context.denotations)},
        "obligations": list(context.obligations),
        "context_identity": context.identity,
        "authority": binding.authority,
    })


def _attachments(attachments: Mapping[str, bytes] | None) -> Mapping[str, bytes] | None:
    if attachments is None:
        return None
    _require(isinstance(attachments, Mapping), "SCIENTIFIC_ATTACHMENTS", "Attachments must be a digest mapping")
    _require(len(attachments) <= MAX_ATTACHMENTS, "SCIENTIFIC_ATTACHMENT_LIMIT", "Too many attachments")
    checked = {}
    total = 0
    for key, raw in attachments.items():
        _require(type(key) is str and _DIGEST.fullmatch(key) is not None and type(raw) is bytes,
                 "SCIENTIFIC_ATTACHMENTS", "Attachment keys and values must be digest/bytes pairs")
        _require(len(raw) <= MAX_ATTACHMENT_BYTES, "SCIENTIFIC_ATTACHMENT_LIMIT", "Attachment is too large")
        total += len(raw)
        _require(total <= MAX_TOTAL_ATTACHMENT_BYTES, "SCIENTIFIC_ATTACHMENT_LIMIT", "Attachments are too large")
        _require(raw_digest(raw) == key, "SCIENTIFIC_ATTACHMENT_IDENTITY",
                 "Attachment bytes do not match their digest key")
        checked[key] = raw
    return checked


def _unchanged_checker_build() -> str:
    try:
        current = build_identity()
    except OSError as error:
        raise LanguageError("CHECKER_BUILD_CHANGED", "Scientific checker files are unavailable") from error
    _require(current == _INITIAL_SCIENTIFIC_BUILD, "CHECKER_BUILD_CHANGED",
             "Scientific checker files changed during this process. Restart with a stable installation.")
    return current


def _verify_binding(binding, attachments, request, checker_build, proof_backend=None,
                    mixed_transport=False, mixed_validation=False):
    _require(type(binding) is ScientificBinding, "SCIENTIFIC_BINDING_TYPE", "Expected an admitted binding")
    ordinary_declaration = (binding.category in {"model", "distribution"} and
                            binding._physical_model is None)
    adopted_validation = ((binding.profile in {"real_validation", "interval_validation"}
                           or applications.native(binding.profile)) and type(request) is bytes)
    physical = binding._physical_model
    physical_upwind = physical is not None and physical.upwind_mesh_sha256 is not None
    physical_clockless = physical is not None and physical.time_variable is None and not physical.domains
    _require(proof_backend is None or binding.profile == "affine_measure_transport" or adopted_validation or
             physical_upwind or physical_clockless or
             ordinary_declaration and mixed_transport or
             binding.category in {"observation", "assurance"} and mixed_validation,
             "SCIENTIFIC_NATIVE_PROFILE", "Owned native replay requires an admitted transport or adopted validation")
    try:
        value = binding.value
        if binding._physical_model is not None:
            from .physical_source import verify_source_points
            result = verify_source_points(binding._physical_model, attachments, request)
            if physical_upwind and proof_backend is not None:
                from .physical_finite_volume_native import certify_upwind_review

                result["native_upwind"] = certify_upwind_review(
                    binding._physical_model, request, attachments, result, installation=proof_backend,
                )
                result["finite_volume"]["native_proof_established"] = True
            if physical_clockless and proof_backend is not None:
                from .physical_affine_native import certify_static_rows

                result["native_affine_static"] = certify_static_rows(
                    result.get("physical_affine_static"), installation=proof_backend,
                )
                result["physical_affine_static"]["native_proof_established"] = True
        elif binding.category in {"model", "distribution"}:
            _require(request is None, "SCIENTIFIC_VERIFICATION_REQUEST", "Declarations do not take evidence requests")
            result = {
                "status": "OPEN", "resolution": "DENOTATION_ADMITTED_OBLIGATIONS_RETAINED",
                "declaration_ids": value, "kernel_checked": False,
                "qualification_status": "NOT_QUALIFIED",
            }
        elif binding.category == "assurance":
            from .assurance import review_plan

            result = review_plan(value, source_sha256=binding.language_source_sha256, binding=binding.name,
                                 request=request, attachments=attachments)
        elif binding.profile in CATALOG.constructors:
            result = CATALOG.verify(binding.profile, value, attachments or {}, request)
        elif binding.profile == "statistical_procedure":
            _require(request is None, "SCIENTIFIC_VERIFICATION_REQUEST", "Statistical requests are not admitted")
            result = verify_procedure(value)
        elif binding.profile == "adaptive_graph_review":
            from scicert.evidence.adaptive_graph import review_adaptive_graph

            _require(type(request) is bytes, "SCIENTIFIC_VERIFICATION_REQUEST",
                     "Adaptive graph review requires a separate original request")
            request_digest, events_digest = value["request_digest"], value["events_digest"]
            _require(type(request_digest) is str and type(events_digest) is str,
                     "ADAPTIVE_GRAPH_SOURCE_IDENTITY", "Select exact request and event identities")
            events = (attachments or {}).get(events_digest)
            _require(type(events) is bytes, "ADAPTIVE_GRAPH_EVENTS_ATTACHMENT",
                     "Supply the exact adaptive event history named in the source")
            checked = review_adaptive_graph(request, events, adopted_request_sha256=request_digest)
            result = {"status": "OPEN", "adaptive_graph_review": checked}
        elif binding.profile == "grouped_bounded_mean":
            from scicert.evidence.grouped_measurements import evaluate
            result = evaluate(value, attachments or {}, request)
        elif binding.profile == "historical_inference":
            from scicert.evidence.scientific_chain_semantic import evaluate_scientific_chain_source
            _require(type(request) is bytes, "SCIENTIFIC_VERIFICATION_REQUEST",
                     "Historical inference requires an independent claim request")
            packet = (attachments or {}).get(value["source_digest"])
            _require(type(packet) is bytes, "HISTORICAL_INFERENCE_ATTACHMENT",
                     "Supply the original composed scientific investigation named by the source")
            checked = evaluate_scientific_chain_source(packet, request, attachments=attachments)
            outcome = checked["outcome"]
            if outcome is None:
                diagnostic = checked["diagnostic"] or {}
                raise LanguageError(diagnostic.get("code", "HISTORICAL_INFERENCE_FAILED"),
                                    diagnostic.get("message", "The composed evaluator could not verify this history"))
            # The evaluator binds the independent request to the exact packet and
            # recomputes this target, time support and width from the linked stages.
            _require(outcome["target"] == {
                "target_id": value["target_id"], "horizon_id": value["horizon_id"],
                "start": value["horizon_start"], "end": value["horizon_end"],
            } and outcome["maximum_useful_width"] == value["maximum_useful_width"],
                     "HISTORICAL_INFERENCE_TARGET",
                     "The checked target, horizon and useful width must match the source declaration")
            result = {"status": "OPEN", "historical_inference": checked}
        elif binding.profile == "uq_certificate":
            if request is None:
                result = verify_uq(value)
            else:
                _require(type(request) is bytes, "SCIENTIFIC_VERIFICATION_REQUEST",
                         "Independent UQ request must be original bytes")
                result = verify_uq_source(canonical(value), requested_claim=request, attachments=attachments)
        elif binding.profile == "affine_measure_transport":
            from .measure_transport import evaluate
            result = evaluate(value, request=request,
                              language_source=binding.language_source_sha256,
                              proof_backend=proof_backend)
        elif binding.category == "observation":
            _require(request is None, "SCIENTIFIC_VERIFICATION_REQUEST", "Observation requests are not admitted")
            result = verify_real_observation(value, attachments=attachments)
        elif binding.application_version is not None:
            result = applications.evaluate(binding, attachments, request, proof_backend)
        elif binding.profile in {"real_validation", "interval_validation"}:
            coverage = evaluate_pirt_coverage(value["pirt_coverage"])
            _require(coverage["intended_use"] == value["protocol"]["intended_use"] and
                     coverage["pirt_phenomena"] == value["pirt"]["hierarchy"],
                     "PIRT_PROTOCOL_BINDING",
                     "PIRT coverage must name the validation protocol and exact phenomenon hierarchy")
            _require([coverage["regime"]] == value["scope"]["regimes"],
                     "PIRT_REGIME_BINDING",
                     "This bounded source profile requires one exactly covered intended regime")
            packet = {key: item for key, item in value.items() if key != "pirt_coverage"}
            if request is not None:
                from scicert.evidence.validation_allowances import verify_adopted_validation
                result = verify_adopted_validation(
                    packet, request=request, attachments=attachments, proof_backend=proof_backend,
                )
            elif binding.profile == "interval_validation":
                result = evaluate_interval_validation(packet, attachments=attachments)
            else:
                result = evaluate_real_validation(packet, attachments=attachments)
            if result["status"] == "LOCAL_DECISION_VERIFIED" and coverage["status"] == "OPEN":
                result["status"] = "OPEN"
            result.update(
                pirt_coverage=coverage,
                code_verification="NOT_ESTABLISHED",
                solution_verification="NOT_ESTABLISHED",
                physical_validation="NOT_ESTABLISHED",
                intended_use_qualification="NOT_ESTABLISHED",
                empirical_universality_established=False,
            )
        else:  # pragma: no cover - constructors close this registry.
            raise LanguageError("SCIENTIFIC_UNSUPPORTED_CONSTRUCTOR", "Unknown admitted profile")
    except VerificationError as error:
        raise LanguageError(error.code, str(error)) from error
    return {
        **result,
        "checker_build": checker_build,
        "language_binding": {
            "format": FORMAT, "name": binding.name, "category": binding.category,
            "profile": binding.profile, "source_sha256": binding.language_source_sha256,
            **({"application_version": binding.application_version} if binding.application_version else {}),
            **({"science_package": CATALOG.operators[binding.profile].identity()} if "." in binding.profile and binding.profile in CATALOG.operators else {}),
            **({"module_lock_sha256": binding.module_lock_sha256} if binding.module_lock_sha256 else {}),
            "verification_separate_from_admission": True,
        },
        "native_proof_established": (
            binding.application_version is None and (
                result.get("native_upwind", {}).get("kernel_checked") is True
                or result.get("native_affine_static", {}).get("kernel_checked") is True)
        ),
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }


def verify_binding(binding: ScientificBinding, *, attachments: Mapping[str, bytes] | None = None,
                   request: bytes | None = None, proof_backend=None) -> dict[str, Any]:
    """Run the admitted scientific checker on the supplied byte attachments and request."""
    _require(type(binding) is ScientificBinding, "SCIENTIFIC_BINDING_TYPE", "Expected an admitted binding")
    checker_build = _unchanged_checker_build()
    originals = applications.originals((binding,), attachments, proof_backend, {binding.name: request})
    result = _verify_binding(binding, originals, request, checker_build,
                             proof_backend=proof_backend)
    _unchanged_checker_build()
    return result


def verify_module(binding: BoundScientificModule, *, attachments: Mapping[str, bytes] | None = None,
                  requests: Mapping[str, bytes] | None = None,
                  proof_backend=None) -> dict[str, Any]:
    """Verify every admitted block and retain the module's source identity."""
    _require(type(binding) is BoundScientificModule, "SCIENTIFIC_BINDING_TYPE", "Expected an admitted module")
    checker_build = _unchanged_checker_build()
    requests = {} if requests is None else requests
    _require(isinstance(requests, Mapping) and all(type(key) is str for key in requests),
             "SCIENTIFIC_VERIFICATION_REQUEST", "Requests must map binding names to original bytes")
    known = {item.name for item in binding.bindings}
    _require(set(requests) <= known, "SCIENTIFIC_VERIFICATION_REQUEST", "Request names must identify admitted blocks")
    attachments = applications.originals(binding.bindings, attachments, proof_backend, requests)
    _require(all(type(raw) is bytes for raw in requests.values()),
             "SCIENTIFIC_VERIFICATION_REQUEST", "Supply exact original bytes by binding name")
    mixed_transport = any(item.profile == "affine_measure_transport" for item in binding.bindings)
    mixed_validation = any(item.profile in {"real_validation", "interval_validation"} and item.name in requests
                           for item in binding.bindings)
    results = {
        item.name: _verify_binding(item, attachments, requests.get(item.name), checker_build,
                                   proof_backend=proof_backend, mixed_transport=mixed_transport,
                                   mixed_validation=mixed_validation)
        for item in binding.bindings
    }
    for item in binding.bindings:
        if item._physical_model is None:
            continue
        for port in item._physical_model.couplings:
            if port.source_model != item.name:
                continue
            outgoing = results[item.name]["supplied_couplings"][port.name]
            incoming = results[port.target_model]["supplied_couplings"][port.name]
            _require(outgoing == incoming, "PHYSICAL_SOURCE_COUPLING_ORIGINALS",
                     f"Both supplied candidates must retain the same directed values for {port.name}")
    _unchanged_checker_build()
    return {
        "format": VERIFICATION_FORMAT,
        "checker_build": checker_build,
        "source_sha256": binding.source_sha256,
        **({"module_lock_sha256": binding.module_lock_sha256} if binding.module_lock_sha256 else {}),
        "module": binding.module,
        "version": binding.version,
        "results": results,
        "context_identity": binding._context.identity,
        "obligations": deepcopy(list(binding._context.obligations)),
        "authority": deepcopy(AUTHORITY),
    }
