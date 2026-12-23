"""Bind named boundary regions to closed coordinate faces of the original domain."""

from pathlib import Path
from tempfile import TemporaryDirectory

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..core.owned_kernel import check_owned_source
from ..core.owned_library import ordered_imports
from ..core.scientific_kernel import _rational, _string, _string_list
from ..numerics.rational import rational
from .closed_context_originals import original_consumer_row
from .geolean_handoff_common import LIMITS, fields
from .workload_measurement import _digest


SOURCE = "scicert-w38-rectangular-boundary-map/1"
REQUEST = "scicert-w38-rectangular-boundary-request/1"
_CODE = "W38_CONSTRUCTOR_BOUNDARY"
_MODULE = "SciCert.Scientific.RectangularBoundary"
_NAMESPACE = "SciCert.RectangularBoundaryInput"
_AXES = ("x", "y", "z")
_SIDES = ("lower", "upper")
_ROLES = ("boundary", "domain", "frame")
_SOURCE_LIMIT = 400_000


def _layout(raw, boundary, domain, budget):
    value = fields(decode(raw, LIMITS), ("format", "coverage", "regions"), _CODE + "_MAP")
    require(raw == canonical(value, LIMITS) and value["format"] == SOURCE
            and value["coverage"] in ("all-faces", "selected-faces"), _CODE + "_MAP")
    axes = _AXES[:domain["spatial_dimension"]]
    extent = domain["extent"]
    bits = budget.limits.input_integer_bits
    require(all(rational(extent[axis]["lower"], bits) < rational(extent[axis]["upper"], bits) for axis in axes),
            _CODE + "_DEGENERATE_DOMAIN")
    regions = value["regions"]
    require(type(regions) is list and len(regions) == len(boundary["regions"]), _CODE + "_REGIONS")
    used = set()
    resolved = []
    for raw_region, name, condition in zip(regions, boundary["regions"], boundary["conditions"], strict=True):
        region = fields(raw_region, ("region", "faces"), _CODE + "_REGION")
        require(region["region"] == name and type(region["faces"]) is list and region["faces"], _CODE + "_REGION")
        faces = []
        for entry in region["faces"]:
            budget.tick()
            face = fields(entry, ("axis", "side"), _CODE + "_FACE")
            axis, side = face["axis"], face["side"]
            require(axis in axes and side in _SIDES and (axis, side) not in used, _CODE + "_FACE")
            used.add((axis, side))
            faces.append({"axis": axis, "side": side, "coordinate": extent[axis][side]})
        resolved.append({"region": name, "condition": condition, "faces": faces})
    omitted = [{"axis": axis, "side": side} for axis in axes for side in _SIDES if (axis, side) not in used]
    require(value["coverage"] != "all-faces" or not omitted, _CODE + "_INCOMPLETE")
    return {"coverage": value["coverage"], "intervals": extent, "regions": resolved, "unassigned_faces": omitted}


def _expected_layout(layout):
    intervals = ", ".join(f"({_rational(bounds['lower'])}, {_rational(bounds['upper'])})"
                          for _, bounds in sorted(layout["intervals"].items()))
    regions = []
    for row in layout["regions"]:
        faces = ", ".join(f"⟨{_AXES.index(face['axis'])}, {str(face['side'] == 'upper').lower()}⟩"
                          for face in row["faces"])
        regions.append(f"⟨{_string(row['region'])}, [{faces}]⟩")
    complete = str(layout["coverage"] == "all-faces").lower()
    return f"⟨[{intervals}], [{', '.join(regions)}], {complete}⟩"


def _native_layout(documents, scope, layout, installation, budget, blocked):
    lines = SourceLines(_SOURCE_LIMIT)
    lines.extend([
        f"import {_MODULE}", "set_option maxRecDepth 20000", "set_option maxHeartbeats 4000000",
        f"namespace {_NAMESPACE}", f"open Set {_MODULE}",
        f"def wireLimits : SciCert.Wire.Limits := ⟨{LIMITS.bytes}, {LIMITS.depth}, {LIMITS.nodes}, {LIMITS.string_chars}⟩",
    ])
    for role, raw in documents.items():
        budget.tick(len(raw))
        lines.append(f"def {role}Bytes : List UInt8 := {byte_source(raw)}")
    pins = (scope["source"], scope["context"], *(scope[role][key] for role in _ROLES for key in ("source", "request")))
    require(all(map(_digest, pins)), _CODE + "_REQUEST")
    bits = budget.limits.input_integer_bits
    statement = f"evaluateOriginal boundaryBytes domainBytes mapBytes wireLimits {bits} = some layout"
    request_statement = "decodeRequest requestBytes wireLimits = some pins"
    lines.extend([
        f"def layout : Layout := {_expected_layout(layout)}", f"def pins : List String := {_string_list(pins)}",
        f"theorem exactLayout : {statement} := " + kernel_decision(statement, _CODE),
        f"theorem exactRequest : {request_statement} := " + kernel_decision(request_statement, _CODE),
        "theorem subset (label : String) : layout.region label ⊆ frontier layout.domain :=",
        "  layout.region_subset_frontier label",
    ])
    claims = ["exactLayout", "exactRequest", "subset"]
    if layout["coverage"] == "all-faces":
        lines.extend([
            "theorem complete : frontier layout.domain = {point | ∃ label, point ∈ layout.region label} :=",
            "  layout.frontier_eq_regions (by decide +kernel)",
        ])
        claims.append("complete")
    names = [f"{_NAMESPACE}.{claim}" for claim in claims]
    lines.extend([*(f"#print axioms {name}" for name in names), f"end {_NAMESPACE}"])
    source = lines.source()
    methods = ("SciCert.Wire.Fields.decodeBytes_sound", f"{_MODULE}.Layout.region_subset_frontier",
               f"{_MODULE}.Layout.frontier_eq_regions")
    with TemporaryDirectory(prefix="scicert-w38-boundary-") as folder:
        checked = check_owned_source(
            installation, ordered_imports(installation, [_MODULE], budget), methods, names,
            source, Path(folder) / "RectangularBoundaryInput.lean", budget, helpers=[Path(__file__)],
            source_limit=_SOURCE_LIMIT,
        )
    environment = installation.proof_environment.identity
    proof_pins = (checked["proof_source_sha256"], checked["proof_object_sha256"])
    require(all(checked[key] is True for key in ("accepted", "per_input_kernel_proof", "kernel_checked"))
            and checked["proof_environment"]["manifest_sha256"] == environment
            and checked["input_command"]["compiler_sha256"] == installation.compiler_digest
            and raw_digest(source.encode("utf-8")) == proof_pins[0] and all(map(_digest, proof_pins))
            and blocked.isdisjoint(proof_pins), _CODE + "_PROOF")
    return {
        "proof_source_sha256": proof_pins[0], "proof_object_sha256": proof_pins[1],
        "proof_environment_sha256": environment, "compiler_sha256": installation.compiler_digest,
        "originals": {role: raw_digest(raw) for role, raw in documents.items()},
        "method_audits": checked["method_audits"], "input_audits": checked["input_audits"],
    }


def bind_boundary_consumers(selections, *, contexts, rows, read, installation, budget, blocked):
    """Reconstruct the names, faces, and condition placement from the same original context."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    by_context = {pin: {} for pin in contexts}
    for row in rows:
        by_context[row["context"]][row["identifier"]] = row
    bound = {}
    for selected in selections:
        budget.tick()
        fields(selected, ("context", "boundary", "source", "request"), _CODE + "_SELECTION")
        context_pin, source_pin, request_pin = (selected[key] for key in ("context", "source", "request"))
        require(all(map(_digest, (context_pin, source_pin, request_pin))) and context_pin in contexts
                and source_pin != request_pin and request_pin not in bound, _CODE + "_SELECTION")
        context, group = contexts[context_pin], by_context[context_pin]

        def row(identifier, kind):
            return original_consumer_row(context, group, identifier, kind, budget, code=_CODE + "_DECLARATION")

        boundary, view = row(selected["boundary"], "boundary")
        domain, domain_view = row(view["domain"], "domain")
        frame, _ = row(domain_view["frame"], "frame")
        originals = {"boundary": boundary, "domain": domain, "frame": frame}
        scope = {"format": REQUEST, "context": context_pin, "source": source_pin,
                 **{role: {key: item[key] for key in ("source", "request")} for role, item in originals.items()}}
        request = read(request_pin, LIMITS.bytes)
        require(request == canonical(scope, LIMITS), _CODE + "_REQUEST")
        source = read(source_pin, LIMITS.bytes)
        layout = _layout(source, view, domain_view, budget)
        result = {"context": context_pin, "source": source_pin, "request": request_pin,
                  **originals, **layout, "field_trace_and_flux_established": False}
        if installation is not None:
            documents = {"boundary": read(boundary["source"], LIMITS.bytes), "domain": read(domain["source"], LIMITS.bytes),
                         "map": source, "request": request}
            result["native"] = _native_layout(documents, scope, layout, installation, budget, blocked)
        bound[request_pin] = result
    return [item for _, item in sorted(bound.items())]
