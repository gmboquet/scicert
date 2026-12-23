"""Owned scientific declarations with exact source and model-target identities.

This module checks the experimental 0.1 constructor contract. It does not treat
an identifier, a numerical candidate, or a producer approval as mathematical or
physical evidence. Kernel qualification and profile admission are separate.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import asdict, dataclass, field
from fractions import Fraction
from functools import lru_cache
import json
from importlib.resources import files
import re
from typing import Any

from . import measures
from .budget import Limits
from .codec import canonical, digest, ingress, raw_digest
from .errors import require
from .types import unit_type
from ..numerics.rational import format_q, rational


_IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_.:/-]{0,127}")
_FORBIDDEN_TARGET_FIELDS = {
    "candidate",
    "mesh_approximation",
    "reported_output",
    "tolerance",
    "solver_witness",
}
_REFERENCE_PATHS = {
    "dimension": (),
    "affine-unit": (),
    "frame": (("parent",),),
    "vector": (("frame",), ("domain",)),
    "tensor": (("row_frame",), ("column_frame",), ("row_domain",), ("column_domain",)),
    "domain": (("frame",),),
    "chart": (("domain",),),
    "physical-chart": (
        ("domain",), ("physical_frame",), ("measure_source",),
        ("gradient_source",), ("operator_source",),
    ),
    "boundary": (("domain",),),
    "space": (("frame",), ("domain",), ("boundary",)),
    "function-space": (("domain",), ("value_type",)),
    "norm": (("space",),),
    "random-variable": (("space",), ("law",)),
    "law": (("parameter_space",), ("sample_space",)),
    "constitutive": (("state",), ("driving",), ("material",), ("flux",)),
    "process": (("state_space",), ("flux_space",), ("constitutive",), ("source",), ("residual",)),
    "model": (("space",), ("law",), ("boundary",)),
    "target": (("model",),),
    "qoi": (("model",), ("target",)),
    "transport": (("source",), ("destination",)),
    "world": (("nonempty_witness",),),
}


@lru_cache(maxsize=1)
def contract() -> dict[str, Any]:
    resource = files("scicert.spec").joinpath("scientific-types.json")
    return json.loads(resource.read_text())


def _fields(value: Any, expected: set[str]) -> dict[str, Any]:
    require(type(value) is dict and set(value) == expected, "SCIENTIFIC_FIELDS")
    return value


def _identifier(value: Any, code: str = "SCIENTIFIC_IDENTIFIER") -> str:
    require(type(value) is str and _IDENTIFIER.fullmatch(value) is not None, code)
    return value


def _source(value: Any) -> dict[str, str]:
    source = _fields(value, {"digest", "bytes"})
    require(type(source["bytes"]) is int and source["bytes"] >= 0, "SOURCE_SIZE")
    require(
        type(source["digest"]) is str
        and re.fullmatch(r"sha256:[0-9a-f]{64}", source["digest"]) is not None,
        "SOURCE_DIGEST",
    )
    return source


def _dimension(value: Any) -> tuple[int, ...]:
    return unit_type(value)


def _dimension_declaration(payload: Any) -> tuple[int, ...]:
    return _dimension(_fields(payload, {"exponents"})["exponents"])


def _affine_unit(payload: Any) -> None:
    value = _fields(payload, {"dimension", "scale", "offset"})
    _dimension(value["dimension"])
    require(rational(value["scale"]) != 0, "AFFINE_SCALE")
    rational(value["offset"])


def _matrix(value: Any, size: int) -> list[list[Any]]:
    require(type(value) is list and len(value) == size, "FRAME_TRANSFORM")
    result = []
    for row in value:
        require(type(row) is list and len(row) == size, "FRAME_TRANSFORM")
        result.append([rational(entry) for entry in row])
    return result


def _determinant(matrix: list[list[Any]]) -> Any:
    if len(matrix) == 1:
        return matrix[0][0]
    if len(matrix) == 2:
        return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    return (matrix[0][0] * (matrix[1][1] * matrix[2][2] - matrix[1][2] * matrix[2][1])
            - matrix[0][1] * (matrix[1][0] * matrix[2][2] - matrix[1][2] * matrix[2][0])
            + matrix[0][2] * (matrix[1][0] * matrix[2][1] - matrix[1][1] * matrix[2][0]))


def _frame(payload: Any) -> None:
    value = _fields(payload, {"dimension", "parent", "transform"})
    require(type(value["dimension"]) is int and 1 <= value["dimension"] <= 3, "FRAME_DIMENSION")
    if value["parent"] is not None:
        _identifier(value["parent"])
    transform = _fields(value["transform"], {"matrix", "translation"})
    size = value["dimension"]
    matrix = _matrix(transform["matrix"], size)
    require(type(transform["translation"]) is list and len(transform["translation"]) == size, "FRAME_TRANSFORM")
    require(_determinant(matrix) != 0, "FRAME_TRANSFORM_SINGULAR")
    translation = [rational(entry) for entry in transform["translation"]]
    if value["parent"] is None:
        require(matrix == [[int(row == column) for column in range(size)] for row in range(size)]
                and translation == [0] * size, "ROOT_FRAME_TRANSFORM")


def _vector(payload: Any) -> None:
    value = _fields(payload, {"length", "unit", "frame", "domain"})
    require(type(value["length"]) is int and 0 < value["length"] <= 4096, "VECTOR_EXTENT")
    _dimension(value["unit"])
    _identifier(value["frame"])
    _identifier(value["domain"])


def _tensor(payload: Any) -> None:
    value = _fields(payload, {"rows", "columns", "unit", "row_frame", "column_frame", "row_domain", "column_domain"})
    require(all(type(value[key]) is int and 0 < value[key] <= 4096 for key in ("rows", "columns")),
            "TENSOR_EXTENT")
    _dimension(value["unit"])
    for key in ("row_frame", "column_frame", "row_domain", "column_domain"):
        _identifier(value[key])


def _interval(value: Any, code: str) -> None:
    value = _fields(value, {"lower", "upper"})
    require(rational(value["lower"]) <= rational(value["upper"]), code)


def _domain(payload: Any) -> None:
    value = _fields(payload, {"frame", "extent", "time"})
    _identifier(value["frame"])
    require(type(value["extent"]) is dict and bool(value["extent"]), "DOMAIN_EXTENT")
    require(set(value["extent"]) <= {"x", "y", "z"}, "DOMAIN_AXIS")
    for bounds in value["extent"].values():
        _interval(bounds, "DOMAIN_EXTENT")
    require(value["time"] is False or type(value["time"]) is dict, "DOMAIN_TIME")
    if value["time"] is not False:
        _interval(value["time"], "DOMAIN_TIME")


def _chart(payload: Any) -> None:
    value = _fields(payload, {"domain", "meters_per_coordinate"})
    _identifier(value["domain"], "CHART_DOMAIN")
    require(rational(value["meters_per_coordinate"]) > 0, "CHART_SCALE")


def _physical_chart(payload: Any) -> None:
    """Check a bounded 2D/3D affine chart and its source-indexed data."""
    value = _fields(payload, {
        "domain", "physical_frame", "measure_source", "gradient_source", "operator_source",
        "source_volume", "map", "source_gradient", "source_diffusion",
    })
    for key in ("domain", "physical_frame", "measure_source", "gradient_source", "operator_source"):
        _identifier(value[key], "CHART_SOURCE_INDEX")
    require(rational(value["source_volume"]) >= 0, "CHART_SOURCE_VOLUME")
    transform = _fields(value["map"], {"matrix", "translation"})
    raw_matrix = transform["matrix"]
    require(type(raw_matrix) is list and len(raw_matrix) in (2, 3), "FRAME_TRANSFORM")
    size = len(raw_matrix)
    matrix = _matrix(raw_matrix, size)
    require(_determinant(matrix) != 0, "CHART_JACOBIAN")
    translation = transform["translation"]
    require(type(translation) is list and len(translation) == size, "CHART_TRANSLATION")
    for entry in translation:
        rational(entry)
    gradient = value["source_gradient"]
    require(type(gradient) is list and len(gradient) == size, "CHART_GRADIENT")
    for entry in gradient:
        rational(entry)
    diffusion = _matrix(value["source_diffusion"], size)
    require(all(diffusion[row][column] == diffusion[column][row]
                for row in range(size) for column in range(size)), "CHART_DIFFUSION_SYMMETRY")


def _boundary(payload: Any) -> None:
    value = _fields(payload, {"domain", "regions", "conditions"})
    _identifier(value["domain"])
    require(type(value["regions"]) is list and value["regions"], "BOUNDARY_REGIONS")
    require(type(value["conditions"]) is list and len(value["conditions"]) == len(value["regions"]), "BOUNDARY_CONDITIONS")
    for region in value["regions"]:
        _identifier(region, "BOUNDARY_REGION")
    require(len(set(value["regions"])) == len(value["regions"]), "DUPLICATE_BOUNDARY_REGION")
    for condition in value["conditions"]:
        condition = _fields(condition, {"kind", "value_unit"})
        require(condition["kind"] in contract()["boundary_condition_kinds"], "BOUNDARY_CONDITION")
        _dimension(condition["value_unit"])


def _space(payload: Any) -> None:
    value = _fields(payload, {"dimension", "unit", "frame", "domain", "boundary", "extent"})
    _dimension(value["unit"])
    _identifier(value["frame"])
    _identifier(value["domain"])
    _identifier(value["boundary"])
    require(type(value["dimension"]) is int and 1 <= value["dimension"] <= 3, "SPACE_DIMENSION")
    require(type(value["extent"]) is int and value["extent"] > 0, "SPACE_EXTENT")


def _function_space(payload: Any) -> None:
    value = _fields(payload, {"domain", "value_type", "regularity"})
    _identifier(value["domain"])
    _identifier(value["value_type"])
    require(value["regularity"] in contract()["regularity_kinds"], "UNSUPPORTED_REGULARITY")


def _norm(payload: Any) -> None:
    value = _fields(payload, {"space", "kind", "weight"})
    _identifier(value["space"])
    require(value["kind"] in contract()["norm_kinds"], "UNSUPPORTED_NORM")
    if value["kind"] == "euclidean/v1":
        require(value["weight"] is None, "NORM_WEIGHT")
    else:
        require(value["weight"] is not None and rational(value["weight"]) > 0, "NORM_WEIGHT")


def _random_variable(payload: Any) -> None:
    value = _fields(payload, {"space", "law", "output_unit"})
    _identifier(value["space"])
    _identifier(value["law"])
    _dimension(value["output_unit"])


def _law(payload: Any) -> None:
    value = _fields(payload, {"family", "parameter_space", "sample_space"})
    _identifier(value["family"], "LAW_FAMILY")
    _identifier(value["parameter_space"])
    _identifier(value["sample_space"])


def _constitutive(payload: Any) -> None:
    value = _fields(payload, {"process", "state", "driving", "material", "flux"})
    require(value["process"] in contract()["constitutive_processes"], "CONSTITUTIVE_PROCESS")
    for key in ("state", "driving", "material", "flux"):
        _identifier(value[key], "CONSTITUTIVE_REFERENCE")


def _process(payload: Any) -> None:
    value = _fields(payload, {"process", "state_space", "flux_space", "constitutive", "source", "residual"})
    require(value["process"] in contract()["process_kinds"], "PROCESS_KIND")
    for key in ("state_space", "flux_space", "constitutive", "source", "residual"):
        _identifier(value[key], "PROCESS_REFERENCE")


def _model(payload: Any) -> None:
    value = _fields(payload, {"space", "law", "boundary", "processes", "context"})
    _identifier(value["space"])
    _identifier(value["law"])
    _identifier(value["boundary"])
    require(type(value["processes"]) is list, "MODEL_PROCESSES")
    for process in value["processes"]:
        _identifier(process, "MODEL_PROCESS")
    require(len(set(value["processes"])) == len(value["processes"]), "DUPLICATE_MODEL_PROCESS")
    require(type(value["context"]) is dict, "MODEL_CONTEXT")
    for key, entry in value["context"].items():
        _identifier(key, "MODEL_CONTEXT_KEY")
        _identifier(entry, "MODEL_CONTEXT_REFERENCE")


def _target(payload: Any) -> None:
    value = _fields(payload, {"model", "output_unit", "mode", "witness"})
    _identifier(value["model"])
    _dimension(value["output_unit"])
    require(value["mode"] in contract()["target_modes"], "TARGET_MODE")
    witness = _fields(value["witness"], {"existence", "uniqueness"})
    _identifier(witness["existence"], "EXISTENCE_WITNESS")
    if value["mode"] == "unique":
        _identifier(witness["uniqueness"], "UNIQUENESS_WITNESS")
    else:
        require(witness["uniqueness"] is None, "SET_TARGET_UNIQUENESS")


def _qoi(payload: Any) -> None:
    value = _fields(payload, {"model", "target", "functional"})
    _identifier(value["model"])
    _identifier(value["target"])
    _identifier(value["functional"], "QOI_FUNCTIONAL")
    require(value["functional"] in contract()["qoi_functionals"], "QOI_FUNCTIONAL")


def _transport(payload: Any) -> None:
    value = _fields(payload, {"source", "destination", "witness"})
    _identifier(value["source"])
    _identifier(value["destination"])
    require(value["source"] != value["destination"] or value["witness"], "TRANSPORT_WITNESS")
    witness = value["witness"]
    require(type(witness) is dict and witness, "TRANSPORT_WITNESS")
    require(set(witness) <= set(contract()["transport_witnesses"]), "TRANSPORT_WITNESS")
    for name, evidence in witness.items():
        if name == "dimension":
            require(evidence == "equal", "DIMENSION_TRANSPORT")
        else:
            _identifier(evidence, f"{name.upper()}_TRANSPORT")


def _world(payload: Any) -> None:
    value = _fields(payload, {"assumptions", "nonempty_witness", "authority"})
    require(type(value["assumptions"]) is list and value["assumptions"], "WORLD_ASSUMPTIONS")
    for assumption in value["assumptions"]:
        _identifier(assumption, "WORLD_ASSUMPTION")
    require(len(set(value["assumptions"])) == len(value["assumptions"]), "DUPLICATE_WORLD_ASSUMPTION")
    _identifier(value["nonempty_witness"], "NONEMPTY_WORLD_WITNESS")
    require(value["authority"] in contract()["authority_levels"], "WORLD_AUTHORITY")


_CHECKERS = {
    "dimension": _dimension_declaration,
    "affine-unit": _affine_unit,
    "frame": _frame,
    "vector": _vector,
    "tensor": _tensor,
    "domain": _domain,
    "chart": _chart,
    "physical-chart": _physical_chart,
    "boundary": _boundary,
    "space": _space,
    "function-space": _function_space,
    "norm": _norm,
    "random-variable": _random_variable,
    "law": _law,
    "constitutive": _constitutive,
    "process": _process,
    "model": _model,
    "target": _target,
    "qoi": _qoi,
    "transport": _transport,
    "world": _world,
}


@dataclass(frozen=True)
class Declaration:
    """A checked declaration whose denotation is indexed by original bytes."""

    identifier: str
    kind: str
    payload: dict[str, Any]
    source: dict[str, str]
    source_digest: str
    denotation_digest: str


def decode_declaration(
    raw: bytes,
    *,
    source: dict[str, Any] | None = None,
    expected_source_digest: str | None = None,
    limits: Limits | None = None,
) -> Declaration:
    """Decode exact bytes and optionally check a detached source descriptor.

    Source identity is deliberately detached: embedding a cryptographic digest
    of a byte string inside that same byte string would not be a well-defined
    identity contract.
    """
    require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
    value = ingress(raw, limits)
    value = _fields(value, {"format", "id", "kind", "payload"})
    require(value["format"] == contract()["format"], "SCIENTIFIC_FORMAT")
    identifier = _identifier(value["id"])
    kind = _identifier(value["kind"], "SCIENTIFIC_KIND")
    require(kind in _CHECKERS, "UNSUPPORTED_SCIENTIFIC_CONSTRUCTOR", kind)
    actual = {"digest": raw_digest(raw), "bytes": len(raw)}
    if source is not None:
        require(_source(source) == actual, "SOURCE_IDENTITY")
    if expected_source_digest is not None:
        require(actual["digest"] == expected_source_digest, "FOREIGN_SOURCE")
    payload = value["payload"]
    _CHECKERS[kind](payload)
    denotation = {
        "format": "scicert-scientific-denotation/0.1",
        "id": identifier,
        "kind": kind,
        "payload": payload,
        "source": actual["digest"],
    }
    declaration = Declaration(identifier, kind, payload, actual, actual["digest"], digest(denotation))
    object.__setattr__(declaration, "_source_bytes", raw)
    return declaration


def revalidate_declaration(declaration: Declaration, *, limits: Limits | None = None) -> Declaration:
    """Return a fresh interpretation of a declaration's retained original bytes."""
    require(type(declaration) is Declaration, "CONTEXT_DECLARATION")
    raw = getattr(declaration, "_source_bytes", None)
    require(type(raw) is bytes, "SCIENTIFIC_DECLARATION_SOURCE")
    original = decode_declaration(raw, limits=limits)
    require(original == declaration, "SCIENTIFIC_DECLARATION_SOURCE")
    return original


def encode_declaration(identifier: str, kind: str, payload: dict[str, Any]) -> bytes:
    """Build canonical declaration bytes for an owned constructor."""
    return canonical({
        "format": contract()["format"],
        "id": identifier,
        "kind": kind,
        "payload": payload,
    })


def _reference_paths(declaration: Declaration):
    for path in _REFERENCE_PATHS[declaration.kind]:
        yield path
    payload = declaration.payload
    if declaration.kind == "model":
        for index in range(len(payload["processes"])):
            yield ("processes", index)
        for key in payload["context"]:
            yield ("context", key)
    if declaration.kind == "target":
        yield ("witness", "existence")
        if payload["witness"]["uniqueness"] is not None:
            yield ("witness", "uniqueness")
    if declaration.kind == "transport":
        for key in payload["witness"]:
            if key != "dimension":
                yield ("witness", key)
    if declaration.kind == "world":
        for index in range(len(payload["assumptions"])):
            yield ("assumptions", index)


def _reference(payload: dict[str, Any], path: tuple[Any, ...]) -> Any:
    value = payload
    for part in path:
        value = value[part]
    return value


def _assign_reference(payload: dict[str, Any], path: tuple[Any, ...], value: str) -> None:
    parent = payload
    for part in path[:-1]:
        parent = parent[part]
    parent[path[-1]] = value


def substitute(declaration: Declaration, references: dict[str, str], *, identifier: str | None = None) -> Declaration:
    """Totally substitute declaration references while preserving all other data."""
    require(type(references) is dict, "SUBSTITUTION_MAP")
    for old, new in references.items():
        _identifier(old, "SUBSTITUTION_SOURCE")
        _identifier(new, "SUBSTITUTION_DESTINATION")
    paths = list(_reference_paths(declaration))
    known = {_reference(declaration.payload, path) for path in paths}
    require(set(references) <= known, "SUBSTITUTION_UNKNOWN_REFERENCE")
    payload = deepcopy(declaration.payload)
    for path in paths:
        old = _reference(payload, path)
        if old in references:
            _assign_reference(payload, path, references[old])
    result_identifier = declaration.identifier if identifier is None else _identifier(identifier)
    return decode_declaration(encode_declaration(result_identifier, declaration.kind, payload))


def domain_type(domain: Declaration, frame: Declaration) -> dict[str, Any]:
    """Attach exact spatial axes and an optional time interval to one frame."""
    from .types import type_key

    require(domain.kind == "domain", "DOMAIN_REQUIRED")
    require(frame.kind == "frame", "FRAME_REQUIRED")
    require(domain.payload["frame"] == frame.identifier, "DOMAIN_FRAME")
    size = frame.payload["dimension"]
    expected = set(("x", "y", "z")[:size])
    require(set(domain.payload["extent"]) == expected, "DOMAIN_AXES")
    result = {"tag": "domain", "identifier": domain.identifier, "frame": frame.identifier,
              "spatial_dimension": size, "timed": domain.payload["time"] is not False}
    type_key(result)
    return result


def domain_chart_type(
    declaration: Declaration,
    domain: Declaration,
    frame: Declaration,
) -> dict[str, Any]:
    """Map the original rectangular chart into explicitly declared meter geometry."""
    return _domain_chart_type(
        revalidate_declaration(declaration),
        revalidate_declaration(domain),
        revalidate_declaration(frame),
    )


def _domain_chart_type(
    declaration: Declaration,
    domain: Declaration,
    frame: Declaration,
) -> dict[str, Any]:
    from .types import type_key

    require(declaration.kind == "chart", "CHART_REQUIRED")
    require(declaration.payload["domain"] == domain.identifier, "CHART_DOMAIN")
    typed_domain = domain_type(domain, frame)
    scale = rational(declaration.payload["meters_per_coordinate"])
    physical_extent = {
        axis: {
            "lower": format_q(scale * rational(bounds["lower"])),
            "upper": format_q(scale * rational(bounds["upper"])),
        }
        for axis, bounds in domain.payload["extent"].items()
    }
    result = {
        "tag": "physical-chart",
        "identifier": declaration.identifier,
        "domain": typed_domain,
        "meters_per_coordinate": declaration.payload["meters_per_coordinate"],
        "physical_extent": physical_extent,
    }
    type_key(result)
    return result


def chart_measure(
    declaration: Declaration,
    domain: Declaration,
    frame: Declaration,
) -> dict[str, Any]:
    """Compute exact Lebesgue measure for a uniformly scaled rectangular chart."""
    from .types import type_key

    declaration, domain, frame = (
        revalidate_declaration(item) for item in (declaration, domain, frame)
    )
    chart = _domain_chart_type(declaration, domain, frame)
    scale = rational(declaration.payload["meters_per_coordinate"])
    spatial_dimension = chart["domain"]["spatial_dimension"]
    chart_volume = Fraction(1)
    for bounds in domain.payload["extent"].values():
        chart_volume *= rational(bounds["upper"]) - rational(bounds["lower"])
    jacobian = scale ** spatial_dimension
    unit = [0] * 7
    unit[0] = spatial_dimension
    quantity = {"tag": "quantity", "unit": unit}
    type_key(quantity)
    return {
        "chart": declaration.denotation_digest,
        "type": quantity,
        "chart_volume": format_q(chart_volume),
        "jacobian": format_q(jacobian),
        "physical_volume": format_q(jacobian * chart_volume),
    }


def _apply(matrix: list[list[Fraction]], vector: list[Fraction]) -> list[Fraction]:
    return [
        sum((entry * value for entry, value in zip(row, vector, strict=True)), start=Fraction(0))
        for row in matrix
    ]


def _mul(left: list[list[Fraction]], right: list[list[Fraction]]) -> list[list[Fraction]]:
    size = len(left)
    return [[sum((left[row][k] * right[k][column] for k in range(size)), start=Fraction(0))
             for column in range(size)] for row in range(size)]


def _transpose(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(column) for column in zip(*matrix, strict=True)]


def _format_matrix(matrix: list[list[Fraction]]) -> list[list[str]]:
    return [[format_q(entry) for entry in row] for row in matrix]


def _physical_chart_numerics(payload: dict[str, Any], size: int) -> dict[str, Any]:
    """Compute verifier-selected exact results for one checked 2D/3D payload."""
    require(size in (2, 3), "CHART_DIMENSION")
    matrix = _matrix(payload["map"]["matrix"], size)
    determinant = _determinant(matrix)
    require(determinant != 0, "CHART_JACOBIAN")
    absolute_jacobian = abs(determinant)
    source_volume = rational(payload["source_volume"])
    inverse = _inverse_matrix(matrix)
    inverse_transpose = _transpose(inverse)
    gradient = [rational(entry) for entry in payload["source_gradient"]]
    physical_gradient = _apply(inverse_transpose, gradient)
    transpose = _transpose(matrix)
    require(_apply(transpose, physical_gradient) == gradient, "CHART_GRADIENT_IDENTITY")

    diffusion = _matrix(payload["source_diffusion"], size)
    physical_diffusion = _mul(_mul(matrix, diffusion), transpose)
    physical_diffusion = [[entry / absolute_jacobian for entry in row] for row in physical_diffusion]
    source_density = sum((left * right for left, right in
                          zip(gradient, _apply(diffusion, gradient), strict=True)), start=Fraction(0))
    physical_density = absolute_jacobian * sum((left * right for left, right in
        zip(physical_gradient, _apply(physical_diffusion, physical_gradient), strict=True)), start=Fraction(0))
    require(physical_density == source_density, "CHART_DIFFUSION_IDENTITY")
    return {
        "matrix": matrix,
        "inverse": inverse,
        "determinant": determinant,
        "absolute_jacobian": absolute_jacobian,
        "source_volume": source_volume,
        "physical_volume": absolute_jacobian * source_volume,
        "signed_physical_volume": determinant * source_volume,
        "source_gradient": gradient,
        "physical_gradient": physical_gradient,
        "source_diffusion": diffusion,
        "physical_diffusion": physical_diffusion,
        "source_weak_density": source_density,
        "jacobian_times_physical_weak_density": physical_density,
    }


def physical_chart_transport(
    declaration: Declaration,
    domain: Declaration,
    source_frame: Declaration,
    physical_frame: Declaration,
) -> dict[str, Any]:
    """Replay bounded 2D/3D affine measure, covector and diffusion transport.

    The declared source volume is the total Lebesgue volume of the rectangular
    source domain.  The diffusion identity is the exact algebraic weak-form
    density identity; neither a nonlinear chart nor empirical calibration is
    inferred from it.
    """
    from .types import type_key

    declaration = revalidate_declaration(declaration)
    domain = revalidate_declaration(domain)
    source_frame = revalidate_declaration(source_frame)
    physical_frame = revalidate_declaration(physical_frame)
    require(declaration.kind == "physical-chart", "PHYSICAL_CHART_REQUIRED")
    require(physical_frame.kind == "frame", "FRAME_REQUIRED")
    typed_domain = domain_type(domain, source_frame)
    size = typed_domain["spatial_dimension"]
    require(size in (2, 3), "CHART_DIMENSION")
    require(physical_frame.payload["dimension"] == size, "CHART_PHYSICAL_FRAME")
    payload = declaration.payload
    require(payload["domain"] == domain.identifier, "CHART_DOMAIN")
    require(payload["physical_frame"] == physical_frame.identifier, "CHART_PHYSICAL_FRAME")

    values = _physical_chart_numerics(payload, size)
    source_volume = values["source_volume"]
    domain_volume = Fraction(1)
    for axis in ("x", "y", "z")[:size]:
        bounds = domain.payload["extent"][axis]
        domain_volume *= rational(bounds["upper"]) - rational(bounds["lower"])
    require(source_volume == domain_volume, "CHART_SOURCE_VOLUME")

    quantity = {"tag": "quantity", "unit": [size, 0, 0, 0, 0, 0, 0]}
    type_key(quantity)
    determinant = values["determinant"]
    return {
        "tag": f"bounded-affine-physical-chart-{size}d",
        "chart": declaration.denotation_digest,
        "domain": typed_domain,
        "physical_frame": physical_frame.identifier,
        "measure_source": payload["measure_source"],
        "gradient_source": payload["gradient_source"],
        "operator_source": payload["operator_source"],
        "type": quantity,
        "map": {
            "matrix": _format_matrix(values["matrix"]),
            "inverse": _format_matrix(values["inverse"]),
            "translation": [format_q(rational(entry)) for entry in payload["map"]["translation"]],
        },
        "determinant": format_q(determinant),
        "absolute_jacobian": format_q(values["absolute_jacobian"]),
        "orientation": "positive" if determinant > 0 else "negative",
        "source_volume": format_q(source_volume),
        "physical_volume": format_q(values["physical_volume"]),
        "signed_physical_volume": format_q(values["signed_physical_volume"]),
        "source_gradient": [format_q(entry) for entry in values["source_gradient"]],
        "physical_gradient": [format_q(entry) for entry in values["physical_gradient"]],
        "source_diffusion": _format_matrix(values["source_diffusion"]),
        "physical_diffusion": _format_matrix(values["physical_diffusion"]),
        "source_weak_density": format_q(values["source_weak_density"]),
        "jacobian_times_physical_weak_density": format_q(values["jacobian_times_physical_weak_density"]),
        "relations": {
            "volume": "physical=abs(det(A))*source",
            "signed_volume": "signed=det(A)*source",
            "gradient": "source=transpose(A)*physical",
            "diffusion": "physical=A*source*transpose(A)/abs(det(A))",
            "weak_density": "abs(det(A))*physical=source",
        },
        "translation_applied_to_covector": False,
        "unit_scale_conversion": False,
        "nonlinear_chart": False,
        "empirical_calibration_established": False,
    }


def function_space_type(declaration: Declaration, domain: Declaration, vector: Declaration) -> dict[str, Any]:
    """Lower a function-space declaration after checking all source references."""
    from .types import type_key

    require(declaration.kind == "function-space", "FUNCTION_SPACE_REQUIRED")
    require(domain.kind == "domain", "DOMAIN_REQUIRED")
    require(declaration.payload["domain"] == domain.identifier, "FUNCTION_SPACE_DOMAIN")
    codomain = vector_type(vector)
    require(declaration.payload["value_type"] == vector.identifier, "FUNCTION_SPACE_VALUE")
    require(vector.payload["domain"] == domain.identifier, "FUNCTION_SPACE_VALUE_DOMAIN")
    result = {"tag": "function", "domain": domain.identifier,
              "codomain": codomain, "regularity": declaration.payload["regularity"]}
    type_key(result)
    return result


def boundary_type(boundary: Declaration, domain: Declaration, space: Declaration,
                  vector: Declaration) -> dict[str, Any]:
    """Compose typed boundary regions with a function space and its codomain.

    Dirichlet values use the codomain unit. Neumann values retain their explicit
    flux unit; no material law or physical flux correspondence is inferred.
    """
    from .types import type_key

    require(boundary.kind == "boundary", "BOUNDARY_REQUIRED")
    typed_space = function_space_type(space, domain, vector)
    require(boundary.payload["domain"] == domain.identifier, "BOUNDARY_DOMAIN")
    conditions = []
    for region, condition in zip(boundary.payload["regions"], boundary.payload["conditions"], strict=True):
        if condition["kind"] == "dirichlet/v1":
            require(condition["value_unit"] == typed_space["codomain"]["unit"], "DIRICHLET_UNIT")
        conditions.append({"region": region, **condition})
    result = {"tag": "boundary", "identifier": boundary.identifier,
              "domain": domain.identifier, "conditions": conditions}
    type_key(result)
    return result


def norm_type(norm: Declaration, space: Declaration) -> dict[str, Any]:
    """Check a norm against its declared function space and weight discipline."""
    return _norm_type(revalidate_declaration(norm), revalidate_declaration(space))


def _norm_type(norm: Declaration, space: Declaration) -> dict[str, Any]:
    from .types import type_key

    require(norm.kind == "norm", "NORM_REQUIRED")
    require(space.kind == "function-space", "FUNCTION_SPACE_REQUIRED")
    require(norm.payload["space"] == space.identifier, "NORM_SPACE")
    _norm(norm.payload)
    require(norm.payload["kind"] != "energy/v1" or
            space.payload["regularity"] == "sobolev-h1/v1", "NORM_REGULARITY")
    result = {"tag": "norm", **norm.payload}
    type_key(result)
    return result


def l2_squared_transport(
    norm: Declaration,
    space: Declaration,
    domain: Declaration,
    vector: Declaration,
    chart: Declaration,
    frame: Declaration,
) -> dict[str, Any]:
    """Transport a scalar weighted L2-squared chart norm to physical geometry."""
    from .types import type_key

    norm, space, domain, vector = map(revalidate_declaration, (norm, space, domain, vector))
    typed_norm = _norm_type(norm, space)
    require(norm.payload["kind"] == "l2-squared/v1", "L2_NORM_KIND")
    function_space_type(space, domain, vector)
    require(vector.payload["length"] == 1, "L2_SCALAR")
    measure = chart_measure(chart, domain, frame)
    spatial_dimension = measure["type"]["unit"][0]
    chart_unit = [2 * exponent for exponent in vector.payload["unit"]]
    physical_unit = list(chart_unit)
    physical_unit[0] += spatial_dimension
    physical_weight = rational(norm.payload["weight"]) * rational(measure["jacobian"])
    result = {
        "tag": "l2-squared-transport",
        "norm": norm.denotation_digest,
        "space": space.denotation_digest,
        "chart": chart.denotation_digest,
        "chart_weight": norm.payload["weight"],
        "physical_weight": format_q(physical_weight),
        "chart_unit": chart_unit,
        "physical_unit": physical_unit,
        "jacobian": measure["jacobian"],
        "relation": "physical=chart*jacobian",
    }
    type_key(result)
    require(typed_norm["weight"] == result["chart_weight"], "L2_WEIGHT")
    return result


def energy_squared_transport(
    norm: Declaration,
    space: Declaration,
    domain: Declaration,
    law: Declaration,
    state: Declaration,
    driving: Declaration,
    material: Declaration,
    flux: Declaration,
    chart: Declaration,
    frame: Declaration,
) -> dict[str, Any]:
    """Transport squared constitutive energy without asserting material positivity."""
    from .types import type_key

    norm, space, domain, law, state, driving, material, flux = map(
        revalidate_declaration, (norm, space, domain, law, state, driving, material, flux))
    typed_norm = _norm_type(norm, space)
    require(norm.payload["kind"] == "energy/v1", "ENERGY_NORM_KIND")
    function_space_type(space, domain, state)
    require(domain.payload["frame"] == state.payload["frame"], "ENERGY_DOMAIN_FRAME")
    typed_law = constitutive_type(law, state, driving, material, flux)
    measure = chart_measure(chart, domain, frame)
    spatial_dimension = measure["type"]["unit"][0]
    chart_unit = [
        material.payload["unit"][index] + 2 * driving.payload["unit"][index]
        for index in range(7)
    ]
    physical_unit = list(chart_unit)
    physical_unit[0] += spatial_dimension
    physical_weight = rational(norm.payload["weight"]) * rational(measure["jacobian"])
    result = {
        "tag": "energy-squared-transport",
        "norm": norm.denotation_digest,
        "space": space.denotation_digest,
        "law": law.denotation_digest,
        "chart": chart.denotation_digest,
        "chart_weight": norm.payload["weight"],
        "physical_weight": format_q(physical_weight),
        "chart_unit": chart_unit,
        "physical_unit": physical_unit,
        "jacobian": measure["jacobian"],
        "relation": "physical=chart*jacobian",
        "form": "integral(material*driving^2)",
    }
    type_key(result)
    require(typed_norm["weight"] == result["chart_weight"], "ENERGY_WEIGHT")
    require(typed_law["material"] == material.identifier, "ENERGY_LAW")
    return result


def vector_type(declaration: Declaration) -> dict[str, Any]:
    """Lower a checked vector declaration into the shared structural type system."""
    require(declaration.kind == "vector", "VECTOR_REQUIRED")
    return {"tag": "vector", **declaration.payload}


def tensor_type(declaration: Declaration) -> dict[str, Any]:
    """Lower a checked tensor declaration into the shared structural type system."""
    require(declaration.kind == "tensor", "TENSOR_REQUIRED")
    return {"tag": "tensor", **declaration.payload}


def contract_tensor(tensor: Declaration, vector: Declaration) -> dict[str, Any]:
    """Type finite tensor-vector contraction without inspecting numerical values."""
    from .types import type_key

    tensor_value, vector_value = tensor_type(tensor), vector_type(vector)
    type_key(tensor_value)
    type_key(vector_value)
    require(tensor.payload["column_frame"] == vector.payload["frame"], "TENSOR_INPUT_FRAME")
    require(tensor.payload["column_domain"] == vector.payload["domain"], "TENSOR_INPUT_DOMAIN")
    require(tensor.payload["columns"] == vector.payload["length"], "TENSOR_INPUT_EXTENT")
    result = {
        "tag": "vector",
        "length": tensor.payload["rows"],
        "unit": [a + b for a, b in zip(tensor.payload["unit"], vector.payload["unit"], strict=True)],
        "frame": tensor.payload["row_frame"],
        "domain": tensor.payload["row_domain"],
    }
    type_key(result)
    return result


def constitutive_type(
    declaration: Declaration,
    state: Declaration,
    driving: Declaration,
    material: Declaration,
    flux: Declaration,
) -> dict[str, Any]:
    """Check an exact scalar Fourier/Darcy constitutive type correspondence.

    This checks the declared q = -K * grad(state) type, not numerical values,
    empirical adequacy, positivity of a numerical material field or a PDE residual.
    """
    from .types import type_key

    require(declaration.kind == "constitutive", "CONSTITUTIVE_REQUIRED")
    for value, kind, code in (
        (state, "vector", "VECTOR_REQUIRED"),
        (driving, "vector", "VECTOR_REQUIRED"),
        (material, "tensor", "TENSOR_REQUIRED"),
        (flux, "vector", "VECTOR_REQUIRED"),
    ):
        require(value.kind == kind, code)
    payload = declaration.payload
    for key, value in (("state", state), ("driving", driving), ("material", material), ("flux", flux)):
        require(payload[key] == value.identifier, "CONSTITUTIVE_REFERENCE")
    require(state.payload["length"] == driving.payload["length"] == flux.payload["length"] == 1,
            "CONSTITUTIVE_SCALAR")
    require(driving.payload["frame"] == state.payload["frame"], "CONSTITUTIVE_STATE_FRAME")
    require(driving.payload["domain"] == state.payload["domain"], "CONSTITUTIVE_STATE_DOMAIN")
    expected = {
        "fourier-conduction/v1": {
            "state": [0, 0, 0, 0, 1, 0, 0],
            "driving": [-1, 0, 0, 0, 1, 0, 0],
            "material": [1, 1, -3, 0, -1, 0, 0],
            "flux": [0, 1, -3, 0, 0, 0, 0],
        },
        "darcy-flow/v1": {
            "state": [1, 0, 0, 0, 0, 0, 0],
            "driving": [0, 0, 0, 0, 0, 0, 0],
            "material": [1, 0, -1, 0, 0, 0, 0],
            "flux": [1, 0, -1, 0, 0, 0, 0],
        },
    }[payload["process"]]
    for key, value in (("state", state), ("driving", driving), ("material", material), ("flux", flux)):
        require(value.payload["unit"] == expected[key], f"CONSTITUTIVE_{key.upper()}_UNIT")
    require(contract_tensor(material, driving) == vector_type(flux), "CONSTITUTIVE_FLUX_TYPE")
    result = {
        "tag": "constitutive",
        "identifier": declaration.identifier,
        "process": payload["process"],
        "state": state.identifier,
        "driving": driving.identifier,
        "material": material.identifier,
        "flux": vector_type(flux),
        "relation": "flux=-material*driving",
    }
    type_key(result)
    return result


def process_type(
    declaration: Declaration,
    domain: Declaration,
    state_space: Declaration,
    flux_space: Declaration,
    law: Declaration,
    state: Declaration,
    driving: Declaration,
    material: Declaration,
    flux: Declaration,
    source: Declaration,
    residual: Declaration,
) -> dict[str, Any]:
    """Compose a steady conservation equation from checked constituent types.

    The relation is residual = divergence(flux) + source. This establishes its
    function-space and unit consistency, not a zero residual or solution bound.
    """
    from .types import type_key

    require(declaration.kind == "process", "PROCESS_REQUIRED")
    payload = declaration.payload
    for key, value in (
        ("state_space", state_space),
        ("flux_space", flux_space),
        ("constitutive", law),
        ("source", source),
        ("residual", residual),
    ):
        require(payload[key] == value.identifier, "PROCESS_REFERENCE")
    require(state_space.kind == flux_space.kind == "function-space", "FUNCTION_SPACE_REQUIRED")
    require(state.kind == flux.kind == "vector", "VECTOR_REQUIRED")
    require(state_space.payload["regularity"] == "sobolev-h1/v1", "PROCESS_STATE_REGULARITY")
    require(flux_space.payload["regularity"] == "h-div/v1", "PROCESS_FLUX_REGULARITY")
    require(domain.kind == "domain", "DOMAIN_REQUIRED")
    require(domain.payload["frame"] == state.payload["frame"] == flux.payload["frame"], "PROCESS_DOMAIN_FRAME")
    function_space_type(state_space, domain, state)
    function_space_type(flux_space, domain, flux)
    constitutive_type(law, state, driving, material, flux)
    source_type, residual_type = vector_type(source), vector_type(residual)
    require(source.payload["length"] == 1, "PROCESS_SOURCE_SCALAR")
    expected_source = {
        "fourier-conduction/v1": [-1, 1, -3, 0, 0, 0, 0],
        "darcy-flow/v1": [0, 0, -1, 0, 0, 0, 0],
    }[law.payload["process"]]
    require(source.payload["unit"] == expected_source, "PROCESS_SOURCE_UNIT")
    require(source.payload["frame"] == flux.payload["frame"], "PROCESS_SOURCE_FRAME")
    require(source.payload["domain"] == flux.payload["domain"], "PROCESS_SOURCE_DOMAIN")
    require(residual_type == source_type, "PROCESS_RESIDUAL_TYPE")
    result = {
        "tag": "process",
        "identifier": declaration.identifier,
        "process": payload["process"],
        "state_space": state_space.identifier,
        "flux_space": flux_space.identifier,
        "constitutive": law.identifier,
        "source": source_type,
        "residual": residual_type,
        "relation": "residual=divergence(flux)+source",
    }
    type_key(result)
    return result


def _require_model_process_boundary(
    declaration: Declaration,
    boundary: Declaration,
    process: Declaration,
    domain: Declaration,
    state_space: Declaration,
) -> None:
    require(declaration.kind == "model", "MODEL_REQUIRED")
    require(process.identifier in declaration.payload["processes"], "MODEL_PROCESS")
    require(declaration.payload["boundary"] == boundary.identifier, "MODEL_BOUNDARY")
    require(declaration.payload["context"].get("state_space") == state_space.identifier,
            "MODEL_STATE_SPACE")
    require(boundary.kind == "boundary", "BOUNDARY_REQUIRED")
    require(boundary.payload["domain"] == domain.identifier, "MODEL_BOUNDARY_DOMAIN")


def model_process_type(
    declaration: Declaration,
    boundary: Declaration,
    process: Declaration,
    domain: Declaration,
    state_space: Declaration,
    flux_space: Declaration,
    law: Declaration,
    state: Declaration,
    driving: Declaration,
    material: Declaration,
    flux: Declaration,
    source: Declaration,
    residual: Declaration,
) -> dict[str, Any]:
    """Bind an original model to one checked process and its boundary."""
    from .types import type_key

    (
        declaration, boundary, process, domain, state_space, flux_space,
        law, state, driving, material, flux, source, residual,
    ) = map(revalidate_declaration, (
        declaration, boundary, process, domain, state_space, flux_space,
        law, state, driving, material, flux, source, residual,
    ))
    _require_model_process_boundary(declaration, boundary, process, domain, state_space)
    typed_process = process_type(
        process, domain, state_space, flux_space, law, state, driving, material, flux, source, residual,
    )
    typed_boundary = boundary_type(boundary, domain, state_space, state)
    result = {
        "tag": "physical-model",
        "identifier": declaration.identifier,
        "denotation": declaration.denotation_digest,
        "process": typed_process,
        "boundary": typed_boundary,
    }
    type_key(result)
    return result


def _qoi_output_unit(functional: str, domain: Declaration, state: Declaration) -> list[int]:
    require(domain.kind == "domain", "DOMAIN_REQUIRED")
    multiplier = 1 if functional == "state-integral/v1" else 2
    unit = [multiplier * exponent for exponent in state.payload["unit"]]
    unit[0] += len(domain.payload["extent"])
    return unit


def qoi_type(
    declaration: Declaration,
    target: Declaration,
    model: Declaration,
    boundary: Declaration,
    process: Declaration,
    domain: Declaration,
    state_space: Declaration,
    flux_space: Declaration,
    law: Declaration,
    state: Declaration,
    driving: Declaration,
    material: Declaration,
    flux: Declaration,
    source: Declaration,
    residual: Declaration,
) -> dict[str, Any]:
    """Bind a state integral or squared-L2 QoI to its exact model and target."""
    from .types import type_key

    declaration, target, domain, state = map(revalidate_declaration, (declaration, target, domain, state))
    require(declaration.kind == "qoi", "QOI_REQUIRED")
    require(target.kind == "target", "TARGET_REQUIRED")
    payload = declaration.payload
    require(payload["model"] == model.identifier, "QOI_MODEL")
    require(payload["target"] == target.identifier, "QOI_TARGET")
    require(target.payload["model"] == model.identifier, "TARGET_MODEL")
    typed_model = model_process_type(
        model, boundary, process, domain, state_space, flux_space,
        law, state, driving, material, flux, source, residual,
    )
    functional = payload["functional"]
    expected_unit = _qoi_output_unit(functional, domain, state)
    require(target.payload["output_unit"] == expected_unit, "QOI_OUTPUT_UNIT")
    result = {
        "tag": "qoi",
        "identifier": declaration.identifier,
        "model": typed_model["denotation"],
        "target": target.denotation_digest,
        "functional": functional,
        "output_unit": expected_unit,
        "relation": "integral(state)" if functional == "state-integral/v1" else "integral(state^2)",
    }
    type_key(result)
    return result


def transform_difference(frame: Declaration, vector: Declaration, values: Any) -> dict[str, Any]:
    """Apply an invertible frame map to vector differences, never affine points.

    The translation is intentionally unused: differences have no affine origin.
    Unit and domain indices are unchanged by this coordinate-only operation.
    """
    frame = revalidate_declaration(frame)
    vector = revalidate_declaration(vector)
    require(frame.kind == "frame", "FRAME_REQUIRED")
    result_type = vector_type(vector)
    require(frame.payload["parent"] == vector.payload["frame"], "FRAME_TRANSPORT_SOURCE")
    require(frame.payload["dimension"] == result_type["length"], "FRAME_TRANSPORT_EXTENT")
    size = result_type["length"]
    require(type(values) is list and len(values) == size, "FRAME_TRANSPORT_VALUES")
    matrix = _matrix(frame.payload["transform"]["matrix"], size)
    source = [rational(value) for value in values]
    transformed = [sum((entry * value for entry, value in zip(row, source, strict=True)), start=rational("0/1"))
                   for row in matrix]
    result_type["frame"] = frame.identifier
    return {"type": result_type, "values": [format_q(value) for value in transformed],
            "translation_applied": False}


def model_target_identity(declaration: Declaration, numerical: dict[str, Any] | None = None) -> str:
    """Return a target identity that cannot depend on numerical/report fields."""
    declaration = revalidate_declaration(declaration)
    require(declaration.kind == "target", "TARGET_REQUIRED")
    if numerical is not None:
        require(type(numerical) is dict, "NUMERICAL_FIELDS")
        require(set(numerical) <= _FORBIDDEN_TARGET_FIELDS, "NUMERICAL_FIELDS")
    return _model_target_identity(declaration)


def _model_target_identity(declaration: Declaration) -> str:
    identity = {
        "format": "scicert-model-target/0.1",
        "model": declaration.payload["model"],
        "output_unit": declaration.payload["output_unit"],
        "mode": declaration.payload["mode"],
        "source": declaration.source_digest,
    }
    return digest(identity)


_TIME_DIMENSION = (0, 0, 1, 0, 0, 0, 0)
_LENGTH_DIMENSION = (1, 0, 0, 0, 0, 0, 0)
_TEMPORAL_TARGET_KINDS = {
    "physical-time", "nominal-age", "depth", "instantaneous-state", "averaged-state",
}


def _temporal_fields(value: Any, expected: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == expected, code)
    return value


@dataclass(frozen=True)
class TimeAxis:
    """An explicit affine reading of the canonical CE-year time line.

    Unit magnitude uses the existing measure semantics. Direction and epoch are
    a separate chronology adapter, not an implicit change of physical meaning.
    """

    convention_id: str
    canonical_meaning: str
    unit: str
    direction: str
    epoch_offset: str
    source_digest: str


def time_axis(value: Any) -> TimeAxis:
    """Validate the chronology observer's axis without creating a second unit theory."""
    value = _temporal_fields(value, {
        "convention_id", "canonical_meaning", "unit", "direction", "epoch_offset", "source_digest",
    }, "TIME_AXIS_FIELDS")
    convention = _identifier(value["convention_id"], "TIME_AXIS_CONVENTION")
    require(value["canonical_meaning"] == "years-CE/v1", "TIME_AXIS_CANONICAL_MEANING")
    require(type(value["unit"]) is str and value["unit"] in {"year", "kiloyear"}, "TIME_AXIS_UNIT")
    require(type(value["direction"]) is str and value["direction"] in {"forward", "reverse"}, "TIME_AXIS_DIRECTION")
    offset = format_q(rational(value["epoch_offset"]))
    scale = "1000/1" if value["unit"] == "kiloyear" else "1/1"
    # This both checks the digest/origin and routes unit magnitude through Measures.
    measures.unit({
        "type": {"kind": "point", "dimension": list(_TIME_DIMENSION), "origin": value["source_digest"]},
        "scale": scale,
        "offset": "0/1",
    })
    return TimeAxis(
        convention, value["canonical_meaning"], value["unit"], value["direction"],
        offset, value["source_digest"],
    )


def _axis_scale(axis: TimeAxis) -> Fraction:
    return rational("1000/1" if axis.unit == "kiloyear" else "1/1")


def _axis_sign(axis: TimeAxis) -> Fraction:
    return rational("-1/1" if axis.direction == "reverse" else "1/1")


def _axis_to_canonical(axis: TimeAxis, value: Any) -> Fraction:
    magnitude = measures.reading({
        "unit": {
            "type": {"kind": "point", "dimension": list(_TIME_DIMENSION), "origin": axis.source_digest},
            "scale": format_q(_axis_scale(axis)),
            "offset": "0/1",
        },
        "value": format_q(value),
    })[1]
    return rational(axis.epoch_offset) + _axis_sign(axis) * magnitude


def _axis_from_canonical(axis: TimeAxis, value: Fraction) -> Fraction:
    return _axis_sign(axis) * (value - rational(axis.epoch_offset)) / _axis_scale(axis)


def _temporal_interval(value: Any, code: str = "TEMPORAL_SUPPORT") -> tuple[Fraction, Fraction]:
    value = _temporal_fields(value, {"lower", "upper"}, code)
    lower, upper = rational(value["lower"]), rational(value["upper"])
    require(lower <= upper, "TEMPORAL_SUPPORT_ORDER")
    return lower, upper


def _canonical_support(axis: TimeAxis | None, support: Any) -> dict[str, str]:
    lower, upper = _temporal_interval(support)
    if axis is None:
        converted = (lower, upper)
    else:
        endpoints = (_axis_to_canonical(axis, lower), _axis_to_canonical(axis, upper))
        converted = (min(endpoints), max(endpoints))
    return {key: format_q(value) for key, value in zip(("lower", "upper"), converted, strict=True)}


@dataclass(frozen=True)
class TemporalTarget:
    """A source-identified target with canonical support and explicit state semantics."""

    identifier: str
    kind: str
    dimension: tuple[int, ...]
    scale: str
    axis: TimeAxis | None
    support: dict[str, str]
    canonical_support: dict[str, str]
    operator: dict[str, Any] | None
    identity: str


def temporal_target(value: Any) -> TemporalTarget:
    """Resolve time/age/depth/state support without collapsing their identities.

    This is a model-conditional semantic descriptor. It neither computes a state
    nor establishes chronology, observation, averaging, or physical validity.
    """
    value = _temporal_fields(value, {
        "id", "kind", "dimension", "scale", "axis", "support", "operator",
    }, "TEMPORAL_TARGET_FIELDS")
    identifier = _identifier(value["id"], "TEMPORAL_TARGET_IDENTIFIER")
    kind = value["kind"]
    require(type(kind) is str and kind in _TEMPORAL_TARGET_KINDS, "TEMPORAL_TARGET_KIND")
    dimension = _dimension(value["dimension"])
    if kind in {"physical-time", "nominal-age"}:
        require(dimension == _TIME_DIMENSION, "TEMPORAL_TIME_DIMENSION")
    if kind == "depth":
        require(dimension == _LENGTH_DIMENSION, "TEMPORAL_DEPTH_DIMENSION")
    scale = rational(value["scale"])
    require(scale != 0, "TEMPORAL_TARGET_SCALE")
    axis = None if value["axis"] is None else time_axis(value["axis"])
    if kind == "depth":
        require(axis is None, "TEMPORAL_DEPTH_AXIS")
    else:
        require(axis is not None, "TEMPORAL_TIME_AXIS")
    support = _temporal_interval(value["support"])
    if kind == "instantaneous-state":
        require(support[0] == support[1], "TEMPORAL_INSTANT_SUPPORT")
    if kind == "averaged-state":
        require(support[0] < support[1], "TEMPORAL_AVERAGE_SUPPORT")
    operator = value["operator"]
    if kind == "averaged-state":
        operator = _temporal_fields(operator, {"id", "domain", "loss_contract"}, "TEMPORAL_AVERAGE_OPERATOR")
        _identifier(operator["id"], "TEMPORAL_AVERAGE_OPERATOR")
        require(type(operator["domain"]) is str and
                re.fullmatch(r"sha256:[0-9a-f]{64}", operator["domain"]) is not None,
                "TEMPORAL_AVERAGE_DOMAIN")
        _identifier(operator["loss_contract"], "TEMPORAL_AVERAGE_LOSS")
        operator = deepcopy(operator)
    else:
        require(operator is None, "TEMPORAL_TARGET_OPERATOR")
    normalized_support = {key: format_q(item) for key, item in zip(("lower", "upper"), support, strict=True)}
    canonical_support = _canonical_support(axis, normalized_support)
    identity = digest({
        "format": "scicert-temporal-target/0.1",
        "id": identifier,
        "kind": kind,
        "dimension": [format_q(entry) for entry in dimension],
        "scale": format_q(scale),
        "canonical_support": canonical_support,
        "operator": operator,
    })
    return TemporalTarget(
        identifier, kind, dimension, format_q(scale), axis, normalized_support,
        canonical_support, operator, identity,
    )


def _bound_temporal_target(target: TemporalTarget) -> TemporalTarget:
    """Reconstruct the identity before consuming a caller-held temporal target."""
    require(type(target) is TemporalTarget, "TEMPORAL_TARGET_REQUIRED")
    require(type(target.dimension) is tuple and (target.axis is None or type(target.axis) is TimeAxis),
            "TEMPORAL_TARGET_BINDING")
    original = temporal_target({
        "id": target.identifier,
        "kind": target.kind,
        "dimension": list(target.dimension),
        "scale": target.scale,
        "axis": None if target.axis is None else asdict(target.axis),
        "support": target.support,
        "operator": target.operator,
    })
    require(original == target, "TEMPORAL_TARGET_BINDING")
    return original


def convert_temporal_target(target: TemporalTarget, destination: TimeAxis | dict[str, Any]) -> TemporalTarget:
    """Change only time-axis representation; preserve canonical support and target identity."""
    target = _bound_temporal_target(target)
    require(target.axis is not None, "TIME_AXIS_CONVERSION_KIND")
    require(type(destination) in (dict, TimeAxis), "TIME_AXIS_REQUIRED")
    destination = time_axis(asdict(destination) if type(destination) is TimeAxis else destination)
    lower = rational(target.canonical_support["lower"])
    upper = rational(target.canonical_support["upper"])
    endpoints = (_axis_from_canonical(destination, lower), _axis_from_canonical(destination, upper))
    support = {key: format_q(item) for key, item in zip(("lower", "upper"), (min(endpoints), max(endpoints)), strict=True)}
    converted = temporal_target({
        "id": target.identifier,
        "kind": target.kind,
        "dimension": list(target.dimension),
        "scale": target.scale,
        "axis": asdict(destination),
        "support": support,
        "operator": deepcopy(target.operator),
    })
    require(converted.identity == target.identity and converted.canonical_support == target.canonical_support,
            "TEMPORAL_CONVERSION_IDENTITY")
    return converted


def replay_temporal_target_native(
        packet: Any, installation: Any, proof_source: Any = None, budget: Any = None) -> dict[str, Any]:
    """Replay the bounded original-byte conversion certificate in owned Lean."""
    from .temporal_target_kernel import replay_temporal_target
    return replay_temporal_target(packet, installation, proof_source, budget)


def substitute_temporal_target(source: TemporalTarget, destination: TemporalTarget) -> str:
    """Permit only representation-equivalent targets, never equal scalar readings alone."""
    source, destination = _bound_temporal_target(source), _bound_temporal_target(destination)
    require(source.kind == destination.kind, "TEMPORAL_TARGET_KIND_SUBSTITUTION")
    require(source.identity == destination.identity, "TEMPORAL_TARGET_SUBSTITUTION")
    return source.identity


def compose_time_average(
    target: TemporalTarget,
    *,
    window: dict[str, Any],
    map_id: str,
    loss_contract: str,
    identifier: str | None = None,
) -> TemporalTarget:
    """Construct a distinct averaged target under an explicit typed map/loss contract."""
    target = _bound_temporal_target(target)
    require(target.kind == "instantaneous-state", "TEMPORAL_AVERAGE_DOMAIN_KIND")
    require(target.axis is not None, "TEMPORAL_TIME_AXIS")
    map_id = _identifier(map_id, "TEMPORAL_AVERAGE_OPERATOR")
    loss_contract = _identifier(loss_contract, "TEMPORAL_AVERAGE_LOSS")
    lower, upper = _temporal_interval(window)
    require(lower < upper, "TEMPORAL_AVERAGE_SUPPORT")
    return temporal_target({
        "id": target.identifier if identifier is None else identifier,
        "kind": "averaged-state",
        "dimension": list(target.dimension),
        "scale": target.scale,
        "axis": asdict(target.axis),
        "support": {"lower": format_q(lower), "upper": format_q(upper)},
        "operator": {"id": map_id, "domain": target.identity, "loss_contract": loss_contract},
    })


_TRANSPORT_DIMENSION_FIELDS = {
    "dimension": "exponents",
    "affine-unit": "dimension",
    "vector": "unit",
    "tensor": "unit",
    "space": "unit",
    "random-variable": "output_unit",
    "target": "output_unit",
}


def transport(declaration: Declaration, source: Declaration, destination: Declaration) -> str:
    """Check a transport binding over the original witness and endpoints."""
    return _transport_binding(
        revalidate_declaration(declaration),
        revalidate_declaration(source),
        revalidate_declaration(destination),
    )


def _transport_binding(declaration: Declaration, source: Declaration, destination: Declaration) -> str:
    require(declaration.kind == "transport", "TRANSPORT_REQUIRED")
    require(source.kind == destination.kind, "TRANSPORT_TYPE")
    payload = declaration.payload
    require(payload["source"] == source.identifier, "TRANSPORT_SOURCE")
    require(payload["destination"] == destination.identifier, "TRANSPORT_DESTINATION")
    witness = payload["witness"]
    if source.kind in {"dimension", "affine-unit", "vector", "tensor", "function-space", "space", "constitutive", "process", "model", "target"}:
        require("dimension" in witness, "DIMENSION_TRANSPORT")
    field = _TRANSPORT_DIMENSION_FIELDS.get(source.kind)
    if field is not None:
        require(source.payload[field] == destination.payload[field], "DIMENSION_TRANSPORT")
    if source.kind in {"frame", "vector", "tensor", "function-space", "domain", "space", "constitutive", "process", "model"}:
        require("frame" in witness, "FRAME_TRANSPORT")
    if source.kind in {"vector", "tensor", "function-space", "domain", "boundary", "space", "constitutive", "process", "model"}:
        require("domain" in witness, "DOMAIN_TRANSPORT")
    if source.kind in {"law", "random-variable", "process", "model"}:
        require("law" in witness, "LAW_TRANSPORT")
    if source.kind in {"boundary", "space", "model"}:
        require("boundary" in witness, "BOUNDARY_TRANSPORT")
    return digest({
        "format": "scicert-scientific-transport/0.1",
        "source": source.denotation_digest,
        "destination": destination.denotation_digest,
        "witness": declaration.denotation_digest,
    })


def apply_transport(
    declaration: Declaration,
    source: Declaration,
    destination: Declaration,
    references: dict[str, str],
) -> str:
    """Bind a transport to the exact destination obtained by substitution."""
    declaration, source, destination = (
        revalidate_declaration(item) for item in (declaration, source, destination)
    )
    base = _transport_binding(declaration, source, destination)
    substituted = substitute(source, references, identifier=destination.identifier)
    require(
        substituted.kind == destination.kind and substituted.payload == destination.payload,
        "TRANSPORT_SUBSTITUTION",
    )
    return digest({
        "format": "scicert-scientific-transport-application/0.1",
        "transport": base,
        "substituted_source": substituted.denotation_digest,
        "destination": destination.denotation_digest,
    })


def admit_world(declaration: Declaration, *, independently_checked: bool) -> str:
    """A physical/empirical world is never admitted by a default empty witness."""
    declaration = revalidate_declaration(declaration)
    require(declaration.kind == "world", "WORLD_REQUIRED")
    require(bool(declaration.payload["assumptions"]), "EMPTY_WORLD")
    require(bool(declaration.payload["nonempty_witness"]), "EMPTY_WORLD")
    require(independently_checked is True, "UNRESOLVED_OBLIGATION", "World nonemptiness needs independent checking")
    return declaration.denotation_digest


def transform_point(frame: Declaration, values: Any) -> dict[str, Any]:
    """Apply the affine frame map to point coordinates.

    This is deliberately separate from ``transform_difference``: translation
    acts on points and must never enter a difference or an error bound.
    """
    frame = revalidate_declaration(frame)
    require(frame.kind == "frame", "FRAME_REQUIRED")
    size = frame.payload["dimension"]
    require(type(values) is list and len(values) == size, "FRAME_TRANSPORT_VALUES")
    matrix = _matrix(frame.payload["transform"]["matrix"], size)
    translation = [rational(value) for value in frame.payload["transform"]["translation"]]
    source = [rational(value) for value in values]
    transformed = [
        sum((entry * value for entry, value in zip(row, source, strict=True)), start=offset)
        for row, offset in zip(matrix, translation, strict=True)
    ]
    return {
        "type": "affine-point",
        "frame": frame.identifier,
        "coordinates": [format_q(value) for value in transformed],
        "translation_applied": True,
    }


def frame_jacobian(frame: Declaration) -> dict[str, str]:
    """Return the signed and unsigned exact measure factors for one affine frame."""
    frame = revalidate_declaration(frame)
    require(frame.kind == "frame", "FRAME_REQUIRED")
    determinant = _determinant(_matrix(frame.payload["transform"]["matrix"], frame.payload["dimension"]))
    return {"signed": format_q(determinant), "absolute": format_q(abs(determinant))}


def _inverse_matrix(matrix: list[list[Any]]) -> list[list[Any]]:
    """Exact Gauss-Jordan inverse for the already bounded 1/2/3D frame matrices."""
    size = len(matrix)
    augmented = [
        list(row) + [rational("1/1" if row_index == column_index else "0/1") for column_index in range(size)]
        for row_index, row in enumerate(matrix)
    ]
    for column in range(size):
        pivot = next((row for row in range(column, size) if augmented[row][column] != 0), None)
        require(pivot is not None, "FRAME_TRANSFORM_SINGULAR")
        augmented[column], augmented[pivot] = augmented[pivot], augmented[column]
        divisor = augmented[column][column]
        augmented[column] = [value / divisor for value in augmented[column]]
        for row in range(size):
            if row == column:
                continue
            factor = augmented[row][column]
            augmented[row] = [
                value - factor * pivot_value
                for value, pivot_value in zip(augmented[row], augmented[column], strict=True)
            ]
    return [row[size:] for row in augmented]


_STATIC_REFERENCE_KINDS = {
    "frame": (("parent", "frame"),),
    "vector": (("frame", "frame"), ("domain", "domain")),
    "tensor": (
        ("row_frame", "frame"), ("column_frame", "frame"),
        ("row_domain", "domain"), ("column_domain", "domain"),
    ),
    "domain": (("frame", "frame"),),
    "chart": (("domain", "domain"),),
    "physical-chart": (("domain", "domain"), ("physical_frame", "frame")),
    "boundary": (("domain", "domain"),),
    "space": (("frame", "frame"), ("domain", "domain"), ("boundary", "boundary")),
    "function-space": (("domain", "domain"), ("value_type", "vector")),
    "norm": (("space", None),),
    "random-variable": (("space", "space"), ("law", "law")),
    "law": (("parameter_space", "space"), ("sample_space", "space")),
    "constitutive": (
        ("state", "vector"), ("driving", "vector"),
        ("material", "tensor"), ("flux", "vector"),
    ),
    "process": (
        ("state_space", "function-space"), ("flux_space", "function-space"),
        ("constitutive", "constitutive"), ("source", "vector"), ("residual", "vector"),
    ),
    "model": (("space", "space"), ("law", "law"), ("boundary", "boundary")),
    "target": (("model", "model"),),
    "qoi": (("model", "model"), ("target", "target")),
    "transport": (("source", None), ("destination", None)),
}

_MODEL_CONTEXT_KINDS = {
    "state_space": "function-space",
    "flux_space": "function-space",
    "frame": "frame",
    "domain": "domain",
    "chart": "chart",
    "boundary": "boundary",
    "material": "tensor",
    "state": "vector",
    "driving": "vector",
    "flux": "vector",
    "source": "vector",
    "residual": "vector",
    "load": "vector",
    "law": "law",
}


def _semantic_references(declaration: Declaration):
    for name, expected in _STATIC_REFERENCE_KINDS.get(declaration.kind, ()):
        value = declaration.payload[name]
        if declaration.kind == "frame" and name == "parent" and value is None:
            continue
        yield name, value, expected
    if declaration.kind == "model":
        for process in declaration.payload["processes"]:
            yield "process", process, "process"
        for key, reference in declaration.payload["context"].items():
            yield f"context.{key}", reference, _MODEL_CONTEXT_KINDS.get(key)


@dataclass(frozen=True)
class Denotation:
    """A canonical mathematical object plus obligations not established by syntax."""

    kind: str
    value: dict[str, Any]
    obligations: tuple[dict[str, Any], ...] = ()


def _denotation_view(value: Denotation) -> dict[str, Any]:
    return {"denotation": value.value, "obligations": list(value.obligations)}


@dataclass(frozen=True)
class ModelTargetBinding:
    """A target declaration joined to the exact resolved model dependency closure."""

    identifier: str
    declaration_source: str
    model: str
    model_closure: str
    target_denotation: str
    uses_host_anchor: bool

    def receipt(self) -> dict[str, Any]:
        body = {
            "format": "scicert-resolved-model-target/0.1",
            "target": self.identifier,
            "declaration_source": self.declaration_source,
            "model": self.model,
            "model_closure": self.model_closure,
            "target_denotation": self.target_denotation,
            "uses_host_anchor": self.uses_host_anchor,
        }
        return {"identity": digest(body), **body}


@dataclass(frozen=True)
class ResolvedContext:
    """A deterministic, kind-checked and acyclic source-indexed interpretation."""

    declarations: dict[str, Declaration]
    denotations: dict[str, Denotation]
    obligations: tuple[dict[str, Any], ...]
    identity: str
    model_targets: tuple[ModelTargetBinding, ...] = ()
    _denotation_bindings: dict[str, tuple[str, str]] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        object.__setattr__(self, "_denotation_bindings", {
            identifier: (value.kind, digest(_denotation_view(value)))
            for identifier, value in self.denotations.items()
        })

    def bind_model_target(self, identifier: str, *, expected_identity: str | None = None) -> dict[str, Any]:
        _identifier(identifier, "CONTEXT_REFERENCE")
        target = next((binding for binding in self.model_targets if binding.identifier == identifier), None)
        require(target is not None, "RESOLVED_MODEL_TARGET_REQUIRED", identifier)
        self.require(identifier, "target")
        receipt = target.receipt()
        require(expected_identity is None or receipt["identity"] == expected_identity,
                "RESOLVED_MODEL_TARGET_MISMATCH", identifier)
        return receipt

    def require(self, identifier: str, kind: str | None = None) -> Denotation:
        _identifier(identifier, "CONTEXT_REFERENCE")
        require(identifier in self.denotations, "DANGLING_CONTEXT_REFERENCE", identifier)
        result = self.denotations[identifier]
        binding = self._denotation_bindings.get(identifier)
        require(binding is not None and type(result) is Denotation, "RESOLVED_DENOTATION_MISMATCH", identifier)
        original_kind, original_digest = binding
        code = "RESOLVED_MODEL_TARGET_MISMATCH" if original_kind == "target" else "RESOLVED_DENOTATION_MISMATCH"
        require(result.kind == original_kind and digest(_denotation_view(result)) == original_digest, code, identifier)
        require(kind is None or result.kind == kind, "CONTEXT_REFERENCE_KIND", identifier)
        return result

    def _checked_obligations(self) -> list[dict[str, Any]]:
        require(self.denotations.keys() == self._denotation_bindings.keys(), "RESOLVED_DENOTATION_MISMATCH")
        actual = [item for identifier in sorted(self.denotations) for item in self.require(identifier).obligations]
        require(tuple(actual) == self.obligations, "RESOLVED_CONTEXT_OBLIGATION_MISMATCH")
        return deepcopy(actual)

    def consumer_view(self, identifier: str, kind: str | None = None) -> dict[str, Any]:
        """Return an immutable-by-copy view for source adapters and method roots."""
        result = self.require(identifier, kind)
        view = deepcopy(_denotation_view(result))
        for target in self.model_targets:
            if target.identifier == identifier:
                binding = target.receipt()
                require(result.kind == "target" and binding["target_denotation"] == digest(view),
                        "RESOLVED_MODEL_TARGET_MISMATCH", identifier)
                view["model_target_binding"] = binding
                break
        return view


def root_frame(identifier: str, dimension: int) -> Denotation:
    """Construct an explicit mathematical Euclidean anchor for frame chains.

    An anchor is semantic input, not a declaration with a self-parent loop.  It
    denotes identity coordinates only; empirical frame calibration is separate.
    """
    _identifier(identifier, "FRAME_IDENTIFIER")
    require(type(dimension) is int and 1 <= dimension <= 3, "FRAME_DIMENSION")
    matrix = [
        ["1/1" if row == column else "0/1" for column in range(dimension)]
        for row in range(dimension)
    ]
    return Denotation("frame", {
        "format": "scicert-resolved-denotation/0.1",
        "id": identifier,
        "kind": "frame",
        "source": None,
        "type": "affine-frame",
        "spatial_dimension": dimension,
        "parent": None,
        "matrix": matrix,
        "inverse": matrix,
        "translation": ["0/1"] * dimension,
        "point_map": "x -> x",
        "difference_map": "v -> v",
    })


def _resolved_obligation(declaration: Declaration, name: str, **details: Any) -> dict[str, Any]:
    return {
        "kind": name,
        "declaration": declaration.identifier,
        "source": declaration.source_digest,
        **details,
    }


def _rational_interval(value: dict[str, Any]) -> dict[str, str]:
    return {key: format_q(rational(value[key])) for key in ("lower", "upper")}


def _transport_dimensions(
    source: Declaration,
    declarations: dict[str, Declaration],
    resolved: dict[str, Denotation],
) -> dict[str, list[str]]:
    payload = source.payload
    if source.kind == "function-space":
        return {"value": resolved[payload["value_type"]].value["dimension"]}
    if source.kind == "constitutive":
        return {role: resolved[payload[role]].value["dimension"]
                for role in ("state", "driving", "material", "flux")}
    if source.kind == "process":
        law = _transport_dimensions(declarations[payload["constitutive"]], declarations, resolved)
        return {**law, "source": resolved[payload["source"]].value["dimension"],
                "residual": resolved[payload["residual"]].value["dimension"]}
    if source.kind == "model":
        dimensions = {"space": resolved[payload["space"]].value["dimension"]}
        if payload["processes"]:
            carrier = declarations[payload["context"]["state_space"]]
            dimensions["state"] = resolved[carrier.payload["value_type"]].value["dimension"]
        return dimensions
    dimension = resolved[source.identifier].value.get("dimension")
    return {"quantity": dimension} if dimension is not None else {}


def _resolved_denotation(
    declaration: Declaration,
    declarations: dict[str, Declaration],
    resolved: dict[str, Denotation],
) -> Denotation:
    from .dimensions import integer_wire_exponents
    from . import measures

    payload = declaration.payload
    kind = declaration.kind
    obligations: list[dict[str, Any]] = []

    def child(reference: str) -> Denotation:
        return resolved[reference]

    def body_dimension(value: Any) -> list[str]:
        return [format_q(entry) for entry in integer_wire_exponents(value)]

    body: dict[str, Any]
    if kind == "dimension":
        body = {"type": "rational-si-dimension",
                "dimension": [format_q(entry) for entry in integer_wire_exponents(payload["exponents"])],
                "historical_adapter": "bounded-integer-wire/v1"}
    elif kind == "affine-unit":
        origin = declaration.denotation_digest
        point_type = {"kind": "point", "dimension": payload["dimension"], "origin": origin}
        difference_type = {"kind": "difference", "dimension": payload["dimension"]}
        measures.unit({"type": point_type, "scale": payload["scale"], "offset": payload["offset"]})
        measures.unit({"type": difference_type, "scale": payload["scale"], "offset": "0/1"})
        body = {
            "type": "fixed-reference-affine-readings",
            "dimension": body_dimension(payload["dimension"]),
            "point": {"type": point_type, "scale": payload["scale"], "offset": payload["offset"],
                      "reference_reading": "scale*value+offset"},
            "difference": {"type": difference_type, "scale": payload["scale"], "offset": "0/1",
                           "reference_reading": "scale*value"},
            "coordinate_transport": False,
            "empirical_calibration": False,
        }
    elif kind == "frame":
        parent = payload["parent"]
        if parent is not None:
            require(child(parent).value["spatial_dimension"] == payload["dimension"], "FRAME_PARENT_DIMENSION")
        matrix = _matrix(payload["transform"]["matrix"], payload["dimension"])
        inverse = _inverse_matrix(matrix)
        body = {
            "type": "affine-frame",
            "spatial_dimension": payload["dimension"],
            "parent": payload["parent"],
            "matrix": [[format_q(entry) for entry in row] for row in matrix],
            "inverse": [[format_q(entry) for entry in row] for row in inverse],
            "translation": [format_q(rational(entry)) for entry in payload["transform"]["translation"]],
            "point_map": "x -> x" if parent is None else "x -> A*x+t",
            "difference_map": "v -> v" if parent is None else "v -> A*v",
        }
        if parent is not None:
            obligations.append(_resolved_obligation(declaration, "frame-correspondence", parent=parent))
    elif kind == "vector":
        body = {
            "type": "finite-difference-vector",
            "carrier": f"Fin {payload['length']} -> Q",
            "dimension": body_dimension(payload["unit"]),
            "frame": payload["frame"],
            "domain": payload["domain"],
            "affine_kind": "difference",
        }
    elif kind == "tensor":
        body = {
            "type": "finite-linear-map",
            "carrier": f"(Fin {payload['columns']} -> Q) ->L[Q] (Fin {payload['rows']} -> Q)",
            "matrix_carrier": f"Fin {payload['rows']} -> Fin {payload['columns']} -> Q",
            "dimension": body_dimension(payload["unit"]),
            "row_frame": payload["row_frame"],
            "column_frame": payload["column_frame"],
            "row_domain": payload["row_domain"],
            "column_domain": payload["column_domain"],
        }
    elif kind == "domain":
        frame = child(payload["frame"])
        spatial_dimension = frame.value["spatial_dimension"]
        if payload["frame"] in declarations:
            typed = domain_type(declaration, declarations[payload["frame"]])
            require(typed["spatial_dimension"] == spatial_dimension, "DOMAIN_FRAME")
        else:
            expected = set(("x", "y", "z")[:spatial_dimension])
            require(set(payload["extent"]) == expected, "DOMAIN_AXES")
        body = {
            "type": "rectangular-domain",
            "spatial_dimension": spatial_dimension,
            "frame": payload["frame"],
            "extent": {axis: _rational_interval(bounds) for axis, bounds in payload["extent"].items()},
            "time": False if payload["time"] is False else _rational_interval(payload["time"]),
            "membership": "for all axis, lower(axis) <= x(axis) and x(axis) <= upper(axis)",
        }
    elif kind == "chart":
        require(payload["domain"] in declarations, "CHART_DOMAIN_DECLARATION")
        domain = declarations[payload["domain"]]
        require(domain.payload["frame"] in declarations, "CHART_FRAME_DECLARATION")
        measure = chart_measure(declaration, domain, declarations[domain.payload["frame"]])
        body = {
            "type": "uniform-rectangular-chart",
            "domain": payload["domain"],
            "scale": payload["meters_per_coordinate"],
            "coordinate_map": "x -> scale*x",
            "inverse_coordinate_map": "x -> x/scale",
            "measure": measure,
        }
        obligations.append(_resolved_obligation(
            declaration, "chart-change-of-variables",
            detail="Coefficient and volume identities do not prove integral or gradient transport"))
        obligations.append(_resolved_obligation(declaration, "empirical-chart-calibration"))
    elif kind == "physical-chart":
        domain = declarations[payload["domain"]]
        source_frame = declarations[domain.payload["frame"]]
        chart_transport = physical_chart_transport(
            declaration, domain, source_frame, declarations[payload["physical_frame"]])
        body = {
            "type": chart_transport["tag"],
            "domain": payload["domain"],
            "physical_frame": payload["physical_frame"],
            "transport": chart_transport,
            "algebraic_change_of_variables_established": True,
            "full_measure_integral_semantics_established": False,
            "empirical_calibration_established": False,
        }
        obligations.append(_resolved_obligation(
            declaration, "source-measure-denotation",
            detail="Exact total-volume and weak-density identities do not construct a general measure integral"))
        obligations.append(_resolved_obligation(declaration, "empirical-chart-calibration"))
    elif kind == "boundary":
        body = {
            "type": "boundary-condition-family",
            "domain": payload["domain"],
            "regions": list(payload["regions"]),
            "conditions": deepcopy(payload["conditions"]),
        }
        obligations.append(_resolved_obligation(
            declaration, "boundary-region-geometry",
            detail="Region labels do not denote their geometric subsets"))
    elif kind == "space":
        frame = child(payload["frame"])
        domain = child(payload["domain"])
        require(domain.value["frame"] == payload["frame"], "SPACE_DOMAIN_FRAME")
        require(child(payload["boundary"]).value["domain"] == payload["domain"], "SPACE_BOUNDARY_DOMAIN")
        require(payload["dimension"] == frame.value["spatial_dimension"], "SPACE_FRAME_DIMENSION")
        body = {
            "type": "finite-scientific-space",
            "carrier": f"Fin {payload['extent']} -> Q",
            "dimension": body_dimension(payload["unit"]),
            "spatial_dimension": payload["dimension"],
            "frame": payload["frame"],
            "domain": payload["domain"],
            "boundary": payload["boundary"],
        }
    elif kind == "function-space":
        domain = child(payload["domain"])
        vector = child(payload["value_type"])
        require(vector.value["domain"] == payload["domain"], "FUNCTION_SPACE_VALUE_DOMAIN")
        if declaration.identifier in declarations:
            function_space_type(declaration, declarations[payload["domain"]], declarations[payload["value_type"]])
        body = {
            "type": "function-space-candidate",
            "carrier": f"{domain.value['type']} -> {vector.value['carrier']}",
            "domain": payload["domain"],
            "value_type": payload["value_type"],
            "regularity_requirement": payload["regularity"],
            "regularity_established": False,
        }
        obligations.append(_resolved_obligation(
            declaration, "function-space-membership", requirement=payload["regularity"]))
    elif kind == "norm":
        space = child(payload["space"])
        require(space.kind in {"space", "function-space"}, "NORM_SPACE_KIND")
        if space.kind == "function-space" and payload["space"] in declarations:
            _norm_type(declaration, declarations[payload["space"]])
        formulas = {
            "euclidean/v1": "sqrt(sum(i, x(i)^2))",
            "weighted-euclidean/v1": "sqrt(weight*sum(i, x(i)^2))",
            "l2-squared/v1": "weight*integral(domain, state^2)",
            "energy/v1": "weight*integral(domain, material*driving^2)",
        }
        body = {
            "type": "norm-candidate",
            "space": payload["space"],
            "norm_kind": payload["kind"],
            "weight": payload["weight"],
            "formula": formulas[payload["kind"]],
            "well_defined": False,
        }
        obligations.append(_resolved_obligation(declaration, "norm-well-defined"))
    elif kind == "law":
        body = {
            "type": "probability-law-candidate",
            "family": payload["family"],
            "parameter_space": payload["parameter_space"],
            "sample_space": payload["sample_space"],
        }
        obligations.append(_resolved_obligation(
            declaration, "probability-law-denotation",
            detail="A family label does not supply a probability measure"))
    elif kind == "random-variable":
        body = {
            "type": "random-variable-candidate",
            "space": payload["space"],
            "law": payload["law"],
            "dimension": body_dimension(payload["output_unit"]),
        }
        obligations.append(_resolved_obligation(declaration, "random-variable-measurability"))
    elif kind == "constitutive":
        constitutive_type(
            declaration, declarations[payload["state"]], declarations[payload["driving"]],
            declarations[payload["material"]], declarations[payload["flux"]])
        body = {
            "type": "constitutive-operator-family",
            "process": payload["process"],
            "operator": "flux = -material*driving",
            "state": payload["state"],
            "driving": payload["driving"],
            "material": payload["material"],
            "flux": payload["flux"],
        }
        obligations.append(_resolved_obligation(declaration, "constitutive-operator-values"))
    elif kind == "process":
        state_space = declarations[payload["state_space"]]
        flux_space = declarations[payload["flux_space"]]
        law = declarations[payload["constitutive"]]
        domain = declarations[state_space.payload["domain"]]
        process_type(
            declaration, domain, state_space, flux_space, law,
            declarations[law.payload["state"]], declarations[law.payload["driving"]],
            declarations[law.payload["material"]], declarations[law.payload["flux"]],
            declarations[payload["source"]], declarations[payload["residual"]])
        body = {
            "type": "steady-conservation-model",
            "state_space": payload["state_space"],
            "solution_set": {
                "tag": "zero-residual-set",
                "carrier": payload["state_space"],
                "predicate": "divergence(flux)+source=0",
                "constitutive": payload["constitutive"],
            },
        }
        obligations.append(_resolved_obligation(declaration, "process-weak-solution-semantics"))
    elif kind == "model":
        process_sets = []
        for reference in payload["processes"]:
            process = declarations.get(reference)
            boundary = declarations.get(payload["boundary"])
            require(process is not None, "MODEL_PROCESS_DECLARATION", reference)
            require(boundary is not None, "MODEL_BOUNDARY_DECLARATION", payload["boundary"])
            state_space = declarations[process.payload["state_space"]]
            domain = declarations[state_space.payload["domain"]]
            _require_model_process_boundary(declaration, boundary, process, domain, state_space)
            boundary_type(boundary, domain, state_space, declarations[state_space.payload["value_type"]])
            process_sets.append(child(reference).value["solution_set"])
        for key in payload["context"]:
            if key not in _MODEL_CONTEXT_KINDS:
                obligations.append(_resolved_obligation(
                    declaration, "untyped-model-context", context_key=key))
        body = {
            "type": "scientific-model",
            "space": payload["space"],
            "law": payload["law"],
            "boundary": payload["boundary"],
            "solution_set": ({"tag": "intersection", "members": process_sets}
                             if process_sets else {"tag": "unresolved", "reason": "no-processes"}),
            "context": deepcopy(payload["context"]),
        }
        if not process_sets:
            obligations.append(_resolved_obligation(declaration, "model-solution-set"))
        else:
            obligations.append(_resolved_obligation(
                declaration, "model-weak-boundary-semantics", boundary=payload["boundary"]))
    elif kind == "target":
        model = child(payload["model"])
        body = {
            "type": "model-defined-target-set",
            "model": payload["model"],
            "values": deepcopy(model.value["solution_set"]),
            "dimension": body_dimension(payload["output_unit"]),
            "mode": payload["mode"],
            "candidate_independent": True,
        }
        obligations.append(_resolved_obligation(
            declaration, "target-existence", evidence=payload["witness"]["existence"]))
        if payload["mode"] == "unique":
            obligations.append(_resolved_obligation(
                declaration, "target-uniqueness", evidence=payload["witness"]["uniqueness"]))
    elif kind == "qoi":
        target = child(payload["target"])
        require(target.value["model"] == payload["model"], "QOI_MODEL")
        body = {
            "type": "model-qoi-target-set",
            "model": payload["model"],
            "target": payload["target"],
            "functional": payload["functional"],
            "values": {
                "tag": "image",
                "functional": payload["functional"],
                "of": deepcopy(target.value["values"]),
            },
        }
        model = declarations.get(payload["model"])
        if model is not None and model.payload["processes"]:
            original_target = declarations.get(payload["target"])
            require(original_target is not None, "QOI_TARGET_DECLARATION", payload["target"])
            state_space = declarations[model.payload["context"]["state_space"]]
            domain = declarations[state_space.payload["domain"]]
            state = declarations[state_space.payload["value_type"]]
            unit = _qoi_output_unit(payload["functional"], domain, state)
            require(original_target.payload["output_unit"] == unit, "QOI_OUTPUT_UNIT")
            body.update({
                "state_space": state_space.identifier,
                "domain": domain.identifier,
                "dimension": body_dimension(unit),
            })
            obligations.append(_resolved_obligation(
                declaration, "qoi-integrability-and-unit",
                detail="Establish integrability on the original state space and the physical measure's unit"))
        else:
            obligations.append(_resolved_obligation(declaration, "qoi-integrability-and-unit"))
    elif kind == "transport":
        source, destination = child(payload["source"]), child(payload["destination"])
        require(source.kind == destination.kind, "TRANSPORT_TYPE")
        original_source = declarations.get(payload["source"])
        original_destination = declarations.get(payload["destination"])
        require(original_source is not None and original_destination is not None,
                "TRANSPORT_ORIGINAL_DECLARATIONS")
        _transport_binding(declaration, original_source, original_destination)
        source_dimensions = _transport_dimensions(original_source, declarations, resolved)
        destination_dimensions = _transport_dimensions(original_destination, declarations, resolved)
        require(source_dimensions == destination_dimensions, "DIMENSION_TRANSPORT")
        body = {
            "type": "scientific-transport-candidate",
            "source_declaration": payload["source"],
            "destination": payload["destination"],
            "witness": deepcopy(payload["witness"]),
            "solution_set_transport": False,
        }
        for name, evidence in payload["witness"].items():
            if name != "dimension" or not source_dimensions:
                obligations.append(_resolved_obligation(
                    declaration, f"{name}-transport", evidence=evidence))
    elif kind == "world":
        body = {
            "type": "semantic-world-candidate",
            "assumptions": list(payload["assumptions"]),
            "nonempty_witness": payload["nonempty_witness"],
            "authority": payload["authority"],
        }
        obligations.append(_resolved_obligation(
            declaration, "world-consistency-and-nonemptiness",
            evidence=payload["nonempty_witness"], authority=payload["authority"]))
    else:  # pragma: no cover - decode_declaration already closes this registry.
        require(False, "UNSUPPORTED_SCIENTIFIC_CONSTRUCTOR", kind)

    require({"format", "id", "kind", "source"}.isdisjoint(body), "RESOLVED_DENOTATION_FIELDS", kind)
    value = {
        "format": "scicert-resolved-denotation/0.1",
        "id": declaration.identifier,
        "kind": kind,
        "source": declaration.source_digest,
        **body,
    }
    return Denotation(kind, value, tuple(obligations))


def adapt_integer_dimension(declaration: Declaration) -> Denotation:
    """Lift one checked historical dimension without dropping its source index.

    This is only the exact dimensional denotation; native replay separately
    binds the original declaration and request bytes.
    """
    require(type(declaration) is Declaration and declaration.kind == "dimension", "DIMENSION_REQUIRED")
    declaration = revalidate_declaration(declaration)
    return _resolved_denotation(declaration, {}, {})


def resolve_context(
    declarations: Any,
    *,
    anchors: dict[str, Denotation] | None = None,
    limits: Limits | None = None,
) -> ResolvedContext:
    """Resolve original-byte declarations into canonical mathematical objects.

    References are resolved exactly once in dependency order.  Missing,
    wrong-kind, duplicate and cyclic references fail closed.  Explicit anchors
    are required for frame roots or externally supplied mathematical models;
    evidence identifiers remain obligations rather than fake graph nodes.
    """
    require(type(declarations) in (list, tuple), "CONTEXT_DECLARATIONS")
    anchors = {} if anchors is None else anchors
    require(type(anchors) is dict, "CONTEXT_ANCHORS")
    checked: dict[str, Declaration] = {}
    for item in declarations:
        if type(item) is bytes:
            declaration = decode_declaration(item, limits=limits)
        else:
            declaration = revalidate_declaration(item, limits=limits)
        require(declaration.identifier not in checked, "DUPLICATE_CONTEXT_DECLARATION")
        checked[declaration.identifier] = declaration
    for identifier, anchor in anchors.items():
        _identifier(identifier, "CONTEXT_ANCHOR")
        require(type(anchor) is Denotation and anchor.kind in _CHECKERS, "CONTEXT_ANCHOR")
        require(identifier not in checked, "DUPLICATE_CONTEXT_DECLARATION")

    resolved: dict[str, Denotation] = deepcopy(anchors)
    closure = {
        name: (digest({"anchor": name, "kind": anchor.kind, "value": anchor.value,
                       "obligations": list(anchor.obligations)}), True)
        for name, anchor in resolved.items()
    }
    states: dict[str, int] = {}

    def visit(identifier: str) -> None:
        state = states.get(identifier, 0)
        require(state != 1, "CYCLIC_CONTEXT_REFERENCE", identifier)
        if state == 2:
            return
        states[identifier] = 1
        declaration = checked[identifier]
        dependencies = []
        uses_anchor = False
        for role, reference, expected in _semantic_references(declaration):
            if reference in checked:
                visit(reference)
            else:
                require(reference in anchors, "DANGLING_CONTEXT_REFERENCE",
                        f"{declaration.identifier}:{role} -> {reference}")
            actual = resolved[reference]
            require(expected is None or actual.kind == expected, "CONTEXT_REFERENCE_KIND",
                    f"{declaration.identifier}:{role} expected {expected}, got {actual.kind}")
            dependency, from_anchor = closure[reference]
            dependencies.append({"role": role, "reference": reference, "closure": dependency})
            uses_anchor |= from_anchor
        if declaration.kind == "transport":
            source_kind = resolved[declaration.payload["source"]].kind
            destination_kind = resolved[declaration.payload["destination"]].kind
            require(source_kind == destination_kind, "TRANSPORT_TYPE")
        denotation = _resolved_denotation(declaration, checked, resolved)
        resolved[identifier] = denotation
        closure[identifier] = (digest({
            "format": "scicert-resolved-dependency/0.1",
            "denotation": denotation.value,
            "obligations": list(denotation.obligations),
            "dependencies": dependencies,
        }), uses_anchor)
        states[identifier] = 2

    for identifier in sorted(checked):
        visit(identifier)
    obligations = tuple(
        obligation
        for identifier in sorted(resolved)
        for obligation in resolved[identifier].obligations
    )
    identity = digest({
        "format": "scicert-resolved-context/0.1",
        "denotations": {identifier: resolved[identifier].value for identifier in sorted(resolved)},
        "obligations": list(obligations),
    })
    targets = []
    for identifier in sorted(checked):
        declaration = checked[identifier]
        if declaration.kind == "target":
            model = declaration.payload["model"]
            model_closure, uses_anchor = closure[model]
            target = resolved[identifier]
            denotation = digest(_denotation_view(target))
            targets.append(ModelTargetBinding(
                identifier, declaration.source_digest, model, model_closure, denotation, uses_anchor,
            ))
    return ResolvedContext(checked, resolved, obligations, identity, tuple(targets))


@dataclass(frozen=True)
class ResolvedContextIngress:
    """A closed context whose every declaration has per-input native evidence.

    The replay callback is selected by the verifier, not by the source producer.
    Receipts bind denotations and requests; they never discharge the separate
    mathematical, empirical or admission obligations retained by the context.
    """

    context: ResolvedContext
    correspondences: dict[str, Any]
    kernel_evidence: dict[str, dict[str, Any]]
    identity: str
    _replay_views: dict[str, dict[str, Any]] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        require(self.correspondences.keys() == self.kernel_evidence.keys() == self.context.declarations.keys(),
                "CONTEXT_INGRESS_EVIDENCE_ROSTER")
        object.__setattr__(self, "_replay_views", {
            identifier: {
                "correspondence": self.correspondences[identifier].receipt(),
                "kernel_evidence": deepcopy(self.kernel_evidence[identifier]),
            }
            for identifier in sorted(self.correspondences)
        })

    def consumer_view(
        self,
        identifier: str,
        kind: str | None = None,
        *,
        expected_context: str | None = None,
        expected_ingress: str | None = None,
        expected_target: str | None = None,
    ) -> dict[str, Any]:
        """Return a source/request-bound denotation for a downstream consumer.

        A target pin also applies to the original target named by a QoI.
        Propagate all ingress premises when a consumer selects a model target.
        """
        require(expected_context is None or expected_context == self.context.identity,
                "CONTEXT_INGRESS_IDENTITY")
        require(expected_ingress is None or expected_ingress == self.identity,
                "CONTEXT_INGRESS_EVIDENCE_IDENTITY")
        view = self.context.consumer_view(identifier, kind)
        require(identifier in self._replay_views, "CONTEXT_INGRESS_EVIDENCE_ROSTER", identifier)
        if expected_target is not None:
            denotation = view["denotation"]
            target = denotation["target"] if denotation["kind"] == "qoi" else identifier
            view["model_target_binding"] = self.context.bind_model_target(
                target, expected_identity=expected_target)
            view["context_assumptions"] = sorted({
                assumption
                for replay in self._replay_views.values()
                for assumption in replay["correspondence"]["assumptions"]
            })
            view["context_obligations"] = self.context._checked_obligations()
        return {
            "format": contract()["context_ingress"]["consumer_format"],
            "ingress": self.identity,
            "context": self.context.identity,
            **view,
            **deepcopy(self._replay_views[identifier]),
            "production_admitted": False,
        }

    def receipt(self) -> dict[str, Any]:
        """Return a defensive, explicitly unadmitted whole-context receipt."""
        obligations = self.context._checked_obligations()
        result = {
            "format": contract()["context_ingress"]["format"],
            "identity": self.identity,
            "context": self.context.identity,
            "status": "OPEN",
            "resolution": ("OBLIGATIONS_UNRESOLVED" if obligations
                           else "CONTEXT_DENOTATIONS_REPLAYED"),
            "declarations": deepcopy(self._replay_views),
            "obligations": obligations,
            "all_declarations_replayed": True,
            "kernel_checked": True,
            "per_input_kernel_proof": True,
            "production_admitted": False,
            "physical_qualification_established": False,
            "scientific_qualification": "separate profile-admission decision",
        }
        if self.context.model_targets:
            result["model_targets"] = {
                binding.identifier: binding.receipt() for binding in self.context.model_targets
            }
        return result


def resolve_context_ingress(
    records: Any, *, replay: Any, expected_targets=None, expected_context=None, limits: Limits | None = None,
) -> ResolvedContextIngress:
    """Resolve a closed original-byte context through verifier-selected replay.

    Each record has exactly ``source`` and ``request`` byte strings.  The callback
    receives ``(source, request, Declaration, SourceRequest)`` and must return the
    existing scientific-kernel result shape.  Every declaration is resolved and
    every request is checked before any backend invocation; every declaration is
    then replayed in identifier order.  External anchors are deliberately outside
    this closed slice because they do not yet have an original-byte binding.
    Optional host-selected identities pin the resolved context and model targets before replay.
    """
    from .source_correspondence import bind_correspondence, decode_request, validate_declaration_request

    require(callable(replay), "CONTEXT_INGRESS_REPLAY")
    require(type(records) in (list, tuple) and bool(records), "CONTEXT_INGRESS_RECORDS")
    staged: list[tuple[Declaration, bytes, bytes, Any]] = []
    seen: set[str] = set()
    for record in records:
        value = _fields(record, {"source", "request"})
        raw, request_raw = value["source"], value["request"]
        require(type(raw) is bytes and type(request_raw) is bytes, "CONTEXT_INGRESS_BYTES")
        declaration = decode_declaration(raw, limits=limits)
        require(declaration.identifier not in seen, "DUPLICATE_CONTEXT_DECLARATION")
        seen.add(declaration.identifier)
        request = decode_request(request_raw, source_digest=declaration.source_digest, limits=limits)
        require(request.root_kind == "scientific-declaration", "CONTEXT_INGRESS_ROOT_KIND")
        validate_declaration_request(declaration, request)
        staged.append((declaration, raw, request_raw, request))

    # Resolve and compare the host's target pins before compiling any declarations.
    context = resolve_context([declaration for declaration, _, _, _ in staged], limits=limits)
    require(expected_context is None or expected_context == context.identity, "CONTEXT_INGRESS_IDENTITY")
    if expected_targets is not None:
        require(type(expected_targets) is dict and all(
            type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None
            for value in expected_targets.values()
        ), "RESOLVED_MODEL_TARGET_PINS")
        for identifier, expected_identity in expected_targets.items():
            context.bind_model_target(identifier, expected_identity=expected_identity)
    correspondences: dict[str, Any] = {}
    evidence_by_identifier: dict[str, dict[str, Any]] = {}
    for declaration, raw, request_raw, request in sorted(
            staged, key=lambda item: item[0].identifier):
        result = replay(raw, request_raw, declaration, request)
        require(type(result) is dict and set(result) == {"correspondence", "kernel_evidence"},
                "CONTEXT_INGRESS_REPLAY_RESULT")
        evidence = result["kernel_evidence"]
        require(type(evidence) is dict, "CONTEXT_INGRESS_EVIDENCE")
        require(evidence.get("accepted") is True and
                evidence.get("kernel_checked") is True and
                evidence.get("per_input_kernel_proof") is True,
                "CONTEXT_INGRESS_EVIDENCE")
        returned = result["correspondence"]
        require(type(returned) is dict and "kernel_receipt" in returned,
                "CONTEXT_INGRESS_CORRESPONDENCE")
        correspondence = bind_correspondence(declaration, request, returned["kernel_receipt"], limits=limits)
        require(correspondence.receipt() == returned, "CONTEXT_INGRESS_CORRESPONDENCE")
        correspondences[declaration.identifier] = correspondence
        evidence_by_identifier[declaration.identifier] = deepcopy(evidence)

    identity = digest({
        "format": contract()["context_ingress"]["format"],
        "context": context.identity,
        "correspondences": {
            identifier: correspondences[identifier].receipt()
            for identifier in sorted(correspondences)
        },
    })
    return ResolvedContextIngress(context, correspondences, evidence_by_identifier, identity)


def constructor_coverage() -> set[str]:
    """Expose the exact owned constructor set for conformance and audit tests."""
    require(set(contract()["constructors"]) == set(_CHECKERS), "CONSTRUCTOR_REGISTRY")
    require(set(_REFERENCE_PATHS) == set(_CHECKERS), "SUBSTITUTION_REGISTRY")
    require(set(_STATIC_REFERENCE_KINDS) <= set(_CHECKERS), "RESOLUTION_REGISTRY")
    return frozenset(_CHECKERS)


_BlochVector = tuple[Fraction, Fraction, Fraction]


def _qubit_vector(value: tuple[Fraction, ...], size: int, code: str) -> tuple[Fraction, ...]:
    require(type(value) is tuple and len(value) == size, code)
    require(all(type(coordinate) in (int, Fraction) for coordinate in value), code)
    return tuple(Fraction(coordinate) for coordinate in value)


def _bloch_dot(first: _BlochVector, second: _BlochVector) -> Fraction:
    return sum((left * right for left, right in zip(first, second, strict=True)), Fraction(0))


@dataclass(frozen=True)
class QubitState:
    """An ideal single-qubit density operator in a fixed computational basis."""

    bloch: _BlochVector

    def __post_init__(self) -> None:
        bloch = _qubit_vector(self.bloch, 3, "QUBIT_STATE_COORDINATES")
        require(_bloch_dot(bloch, bloch) <= 1, "QUBIT_STATE_POSITIVITY")
        object.__setattr__(self, "bloch", bloch)

    @classmethod
    def from_density(cls, entries: tuple[Fraction, Fraction, Fraction, Fraction]) -> QubitState:
        """Decode (diagonal 00, diagonal 11, real 01, imaginary 01) of a Hermitian matrix."""
        diagonal_00, diagonal_11, real_01, imag_01 = _qubit_vector(
            entries, 4, "QUBIT_DENSITY_ENTRIES",
        )
        require(diagonal_00 + diagonal_11 == 1, "QUBIT_STATE_TRACE")
        return cls((2 * real_01, -2 * imag_01, diagonal_00 - diagonal_11))

    def density_entries(self) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        """Encode the Hermitian density matrix, with entry 10 the conjugate of 01."""
        x, y, z = self.bloch
        return (1 + z) / 2, (1 - z) / 2, x / 2, -y / 2


@dataclass(frozen=True)
class QubitRotation:
    """Active rotation of the Bloch state in the fixed basis."""

    rows: tuple[_BlochVector, _BlochVector, _BlochVector]

    def __post_init__(self) -> None:
        require(type(self.rows) is tuple and len(self.rows) == 3, "QUBIT_ROTATION_SHAPE")
        rows = tuple(_qubit_vector(row, 3, "QUBIT_ROTATION_SHAPE") for row in self.rows)
        matrix = [list(row) for row in rows]
        identity = [[int(i == j) for j in range(3)] for i in range(3)]
        require(_mul(_transpose(matrix), matrix) == identity and _determinant(matrix) == 1,
                "QUBIT_ROTATION_PROPER")
        object.__setattr__(self, "rows", rows)

    def apply(self, state: QubitState) -> QubitState:
        require(type(state) is QubitState, "QUBIT_STATE_REQUIRED")
        return QubitState(tuple(_bloch_dot(row, state.bloch) for row in self.rows))


@dataclass(frozen=True)
class QubitOutcome:
    probability: Fraction
    conditional_state: QubitState | None


@dataclass(frozen=True)
class QubitMeasurement:
    """The full outcome law and the state obtained by discarding the outcome."""

    plus: QubitOutcome
    minus: QubitOutcome
    unconditional_state: QubitState


@dataclass(frozen=True)
class QubitProjectiveInstrument:
    """Ideal two-outcome Lüders instrument for the observable axis · Pauli."""

    axis: _BlochVector

    def __post_init__(self) -> None:
        axis = _qubit_vector(self.axis, 3, "QUBIT_OBSERVABLE_COORDINATES")
        require(_bloch_dot(axis, axis) == 1, "QUBIT_OBSERVABLE_UNIT_AXIS")
        object.__setattr__(self, "axis", axis)

    def measure(self, state: QubitState) -> QubitMeasurement:
        require(type(state) is QubitState, "QUBIT_STATE_REQUIRED")
        expectation = _bloch_dot(self.axis, state.bloch)
        plus_probability = (1 + expectation) / 2
        minus_probability = 1 - plus_probability
        return QubitMeasurement(
            plus=QubitOutcome(
                plus_probability,
                QubitState(self.axis) if plus_probability else None,
            ),
            minus=QubitOutcome(
                minus_probability,
                QubitState(tuple(-coordinate for coordinate in self.axis)) if minus_probability else None,
            ),
            unconditional_state=QubitState(tuple(expectation * coordinate for coordinate in self.axis)),
        )
