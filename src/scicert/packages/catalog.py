"""The host's immutable catalog of scientific operator interfaces."""
from dataclasses import dataclass
import re
from types import MappingProxyType

from scicert.core.codec import canonical, decode, raw_digest
from .answer_outputs import AttainableBounds, Category, Enclosure, IntervalSet
from .outer_interval_answers import ExactIntervalUnion, OuterIntervalUnion


_IDENTIFIER = re.compile(r"[a-z][a-z0-9_]*\Z", re.ASCII)
_ANSWER_OUTPUT_TYPES = (Category, Enclosure, IntervalSet, AttainableBounds, ExactIntervalUnion, OuterIntervalUnion)


@dataclass(frozen=True)
class Operator:
    package: str
    version: str
    interface_digest: str
    name: str
    fields: tuple[str, ...]
    category: str
    provider: object
    rational_arguments: frozenset[str] = frozenset()

    @property
    def qualified(self):
        return self.package + "." + self.name

    def identity(self):
        return {"name": self.package, "version": self.version, "interface_sha256": self.interface_digest,
                "operator": self.qualified}


class PackageCatalog:
    """Only providers supplied by the host can bind names or execute verification code."""

    def __init__(self, providers, *, aliases=()):
        operators, packages, answer_outputs = {}, {}, {}
        for provider in providers:
            name, version = provider.NAME, provider.VERSION
            if (not _IDENTIFIER.fullmatch(name) or name in packages or
                    not isinstance(version, str) or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)*", version)):
                raise ValueError("invalid or duplicate scientific package identity")
            exports = provider.CONSTRUCTORS
            rational = getattr(provider, "RATIONAL_ARGUMENTS", {})
            if not isinstance(rational, dict) or not rational.keys() <= exports.keys():
                raise ValueError("invalid scientific rational argument declaration")
            for op, outputs in getattr(provider, "ANSWER_OUTPUTS", {}).items():
                if op not in exports or not outputs or any(
                    not _IDENTIFIER.fullmatch(label) or type(projection) not in _ANSWER_OUTPUT_TYPES
                    for label, projection in outputs.items()
                ):
                    raise ValueError("invalid scientific answer output")
                answer_outputs[name + "." + op] = MappingProxyType(dict(outputs))
            inferred, validated = set(provider.INFERENCE), set(provider.VALIDATION)
            if not exports or exports.keys() != inferred | validated or inferred & validated:
                raise ValueError("each exported operator requires one scientific category")
            if not callable(provider.check_arguments) or not callable(provider.verify):
                raise ValueError("scientific package requires argument checking and verification")
            declarations = []
            for op, fields in sorted(exports.items()):
                if (not _IDENTIFIER.fullmatch(op) or type(fields) is not tuple
                        or not all(type(f) is str and _IDENTIFIER.fullmatch(f) for f in fields)
                        or len(fields) != len(set(fields))):
                    raise ValueError("invalid scientific operator signature")
                spec = {"name":op, "category":"inference" if op in inferred else "validation", "fields":list(fields)}
                if op in rational:
                    args = rational[op]
                    if (type(args) is not tuple or not args or not all(type(key) is str and key in fields for key in args)
                            or len(args) != len(set(args))):
                        raise ValueError("invalid scientific rational argument declaration")
                    spec["rational_arguments"] = sorted(args)
                declarations.append(spec)
            descriptor = {"format":"scicert-science-package/1", "name":name, "version":version, "operators":declarations}
            interface = raw_digest(canonical(descriptor))
            packages[name] = canonical({**descriptor, "interface_sha256":interface})
            for spec in declarations:
                op = Operator(name, version, interface, spec["name"], tuple(spec["fields"]), spec["category"], provider,
                              frozenset(spec.get("rational_arguments", ())))
                operators[op.qualified] = op
        for qualified in aliases:
            op = operators[qualified]
            if op.name in operators:
                raise ValueError("ambiguous compatibility name " + op.name)
            operators[op.name] = op
        self.operators = MappingProxyType(operators)
        self.answer_outputs = MappingProxyType(answer_outputs)
        self._packages = MappingProxyType(packages)
        self.constructors = MappingProxyType({name:op.fields for name,op in operators.items()})
        self.inference = frozenset(name for name,op in operators.items() if op.category == "inference")
        self.validation = frozenset(name for name,op in operators.items() if op.category == "validation")

    def package(self, name):
        descriptor = self._packages.get(name)
        return decode(descriptor) if descriptor is not None else None

    def describe(self):
        return {"format":"scicert-science-package-catalog/1",
                "packages":[decode(self._packages[key]) for key in sorted(self._packages)],
                "answer_outputs": {op: {label: output.kind for label, output in outputs.items()}
                                   for op, outputs in self.answer_outputs.items()}}

    def check_arguments(self, profile, value):
        op = self.operators[profile]
        op.provider.check_arguments(op.name, value)

    def verify(self, profile, value, store, request):
        op = self.operators[profile]
        return op.provider.verify(op.name, value, store, request)
