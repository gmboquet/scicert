"""Bind two original rectangular domains to an inverse pair of affine frame maps."""

from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..core.lean_source import SourceLines, byte_source, kernel_decision
from ..core.owned_kernel import check_owned_source
from ..core.owned_library import ordered_imports
from ..core.scientific_kernel import _rational, _rational_matrix, _rational_vector
from ..core.scientific_types import _apply, _format_matrix, _inverse_matrix, _matrix, _mul
from ..numerics.rational import format_q, rational
from .closed_context_originals import original_consumer_row
from .geolean_handoff_common import LIMITS, fields
from .workload_measurement import _digest


WITNESS = "scicert-w38-rectangular-transport-witness/1"
_CODE = "W38_CONSTRUCTOR_RECTANGULAR_TRANSPORT"
_MODULE = "SciCert.Scientific.RectangularTransportSource"
_NAMESPACE = "SciCert.RectangularTransportInput"
_SOURCE_LIMIT = 600_000


def _compose(outer, inner, budget):
    matrix, shift = outer
    inner_matrix, inner_shift = inner
    combined = [[budget.fraction(value) for value in row] for row in _mul(matrix, inner_matrix)]
    offset = [budget.fraction(a + b) for a, b in zip(_apply(matrix, inner_shift), shift, strict=True)]
    return combined, offset


def _inverse(affine, budget):
    matrix, shift = affine
    inverse = [[budget.fraction(value) for value in row] for row in _inverse_matrix(matrix)]
    return inverse, [budget.fraction(-value) for value in _apply(inverse, shift)]


def _frame_chain(identifier, row, budget):
    chain = []
    while identifier is not None:
        budget.tick()
        identity, value = row(identifier, "frame")
        chain.append((identity, value))
        identifier = value["parent"]
    chain.reverse()
    total = None
    for _, value in chain:
        own = (_matrix(value["matrix"], value["spatial_dimension"]), list(map(rational, value["translation"])))
        total = own if total is None else _compose(own, total, budget)
    return [identity for identity, _ in chain], total


def _box(extent, budget):
    return [(rational(bounds["lower"], budget.limits.input_integer_bits),
             rational(bounds["upper"], budget.limits.input_integer_bits))
            for _, bounds in sorted(extent.items())]


def _enclosure(source, affine, budget):
    matrix, offsets = affine
    enclosure = []
    for weights, offset in zip(matrix, offsets, strict=True):
        minimum, maximum = offset, offset
        for weight, (a, b) in zip(weights, source, strict=True):
            products = (budget.fraction(weight * a), budget.fraction(weight * b))
            minimum = budget.fraction(minimum + min(products))
            maximum = budget.fraction(maximum + max(products))
        enclosure.append((minimum, maximum))
    return enclosure


def _contained(source, destination, affine, budget):
    enclosed = _enclosure(source, affine, budget)
    require(all(lo <= minimum <= maximum <= hi
                for (lo, hi), (minimum, maximum) in zip(destination, enclosed, strict=True)), _CODE + "_SUPPORT")


def _wire(affine, budget):
    matrix, translation = affine
    wire = {"matrix": _format_matrix(matrix), "translation": list(map(format_q, translation))}
    for row in [*wire["matrix"], wire["translation"]]:
        for value in row:
            rational(value, budget.limits.input_integer_bits)
    return wire


def _real(value):
    numerator, denominator = format_q(value).split("/")
    return f"(({numerator} : ℝ) / {denominator})"


def _values(affine):
    matrix, shift = affine
    values = []
    for row, offset in zip(matrix, shift, strict=True):
        terms = [f"{_real(weight)} * point {axis}" for axis, weight in enumerate(row)]
        values.append(" + ".join([_real(offset), *terms]))
    return values


def _bounds(box, values):
    return [term for (lo, hi), value in zip(box, values, strict=True)
            for term in (f"{_real(lo)} ≤ ({value})", f"({value}) ≤ {_real(hi)}")]


def _region_image(lines, label, source, destination, forward_values, reverse_values, points, hypotheses):
    source_name, destination_name = f"source{label}", f"destination{label}"
    lines.extend([
        f"def {source_name} : Set Coordinates := {{point | {' ∧ '.join(_bounds(source, points))}}}",
        f"def {destination_name} : Set Coordinates := {{point | {' ∧ '.join(_bounds(destination, points))}}}",
    ])
    for direction, src, dst, bounds in (
        ("forward", source_name, destination_name, _bounds(destination, forward_values)),
        ("reverse", destination_name, source_name, _bounds(source, reverse_values)),
    ):
        lines.extend([
            f"theorem {direction}Inside{label} (point : Coordinates) (inside : point ∈ {src}) : {direction} point ∈ {dst} := by",
            f"  rcases inside with ⟨{', '.join(hypotheses)}⟩",
            f"  change {' ∧ '.join(bounds)}",
            f"  refine ⟨{', '.join('?_' for _ in bounds)}⟩",
            f"  all_goals linarith only [{', '.join(hypotheses)}]",
        ])
    name = f"image{label}"
    lines.extend([
        f"theorem {name} : forward '' {source_name} = {destination_name} := by",
        "  ext point",
        "  constructor",
        f"  · rintro ⟨source, inside, rfl⟩; exact forwardInside{label} source inside",
        f"  · intro inside; exact ⟨reverse point, reverseInside{label} point inside, forwardReverse point⟩",
    ])
    return name


def _proof_source(documents, source_frames, destination_frames, source_box, destination_box, forward, reverse, budget,
                  *, face_groups=()):
    lines = SourceLines(_SOURCE_LIMIT)
    lines.extend([
        f"import {_MODULE}", "import Mathlib.Data.Fin.VecNotation", "import Mathlib.Tactic.FinCases",
        "import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.Ring",
        "set_option maxRecDepth 30000", "set_option maxHeartbeats 8000000",
        f"namespace {_NAMESPACE}", f"open Set {_MODULE}",
        f"def wireLimits : SciCert.Wire.Limits := ⟨{LIMITS.bytes}, {LIMITS.depth}, {LIMITS.nodes}, {LIMITS.string_chars}⟩",
    ])
    for role, raw in documents.items():
        budget.tick(len(raw))
        lines.append(f"def {role}Bytes : List UInt8 := {byte_source(raw)}")
    for role, originals in (("sourceFrames", source_frames), ("destinationFrames", destination_frames)):
        budget.tick(sum(map(len, originals)))
        lines.append(f"def {role} : List (List UInt8) := [{', '.join(map(byte_source, originals))}]")
    bits = budget.limits.input_integer_bits
    statement = ("evaluateOriginal transportBytes sourceBytes destinationBytes witnessBytes "
                 f"sourceFrames destinationFrames wireLimits {bits} = some expected")
    box_literals = ["[" + ", ".join(f"({_rational(format_q(lo))}, {_rational(format_q(hi))})" for lo, hi in box) + "]"
                    for box in (source_box, destination_box)]
    maps = [_wire(affine, budget) for affine in (forward, reverse)]
    literals = [f"⟨{_rational_matrix(item['matrix'])}, {_rational_vector(item['translation'])}⟩" for item in maps]
    space = f"Fin {len(source_box)} → ℝ"
    points = [f"point {axis}" for axis in range(len(source_box))]
    hypotheses = [f"bound{index}" for index in range(2 * len(source_box))]
    forward_values, reverse_values = _values(forward), _values(reverse)
    lines.extend([
        f"abbrev Coordinates := {space}",
        f"def expected : Checked := ⟨{', '.join((*box_literals, *literals))}⟩",
        f"theorem exactOriginals : {statement} := " + kernel_decision(statement, _CODE),
        f"def forward (point : Coordinates) : Coordinates := ![{', '.join(forward_values)}]",
        f"def reverse (point : Coordinates) : Coordinates := ![{', '.join(reverse_values)}]",
    ])
    lines.extend([
        "theorem reverseForward (point : Coordinates) : reverse (forward point) = point := by",
        "  funext axis; fin_cases axis <;> simp [forward, reverse] <;> ring",
        "theorem forwardReverse (point : Coordinates) : forward (reverse point) = point := by",
        "  funext axis; fin_cases axis <;> simp [forward, reverse] <;> ring",
    ])
    image = _region_image(lines, "Region", source_box, destination_box, forward_values, reverse_values, points, hypotheses)
    lines.append(f"theorem exactImage : forward '' sourceRegion = destinationRegion := {image}")
    exported = ["exactOriginals", "reverseForward", "forwardReverse", "exactImage"]
    for region, group in enumerate(face_groups):
        labels = [f"Face{region}_{index}" for index in range(len(group))]
        images = [_region_image(lines, label, src, dst, forward_values, reverse_values, points, hypotheses)
                  for label, (src, dst) in zip(labels, group, strict=True)]
        incoming = " ∪ ".join(f"source{label}" for label in labels)
        outgoing = " ∪ ".join(f"destination{label}" for label in labels)
        claim = f"boundaryRegionImage{region}"
        lines.extend([
            f"theorem {claim} : forward '' ({incoming}) = ({outgoing}) := by",
            f"  simp only [Set.image_union, {', '.join(images)}]",
        ])
        exported.append(claim)
    claims = [f"{_NAMESPACE}.{name}" for name in exported]
    lines.extend([*(f"#print axioms {name}" for name in claims), f"end {_NAMESPACE}"])
    return lines.source(), claims


def _native(documents, chains, source_box, destination_box, forward, reverse, installation, budget, blocked, *, face_groups=()):
    generated, names = _proof_source(documents, *chains, source_box, destination_box, forward, reverse, budget,
                                     face_groups=face_groups)
    with TemporaryDirectory(prefix="scicert-w38-rectangular-transport-") as folder:
        receipt = check_owned_source(
            installation, ordered_imports(installation, [_MODULE], budget), ["SciCert.Wire.Fields.decodeBytes_sound"], names,
            generated, Path(folder) / "RectangularTransportInput.lean", budget, helpers=[Path(__file__)],
            source_limit=_SOURCE_LIMIT,
        )
    environment = installation.proof_environment.identity
    proof = (receipt["proof_source_sha256"], receipt["proof_object_sha256"])
    require(all(receipt[key] is True for key in ("accepted", "per_input_kernel_proof", "kernel_checked"))
            and receipt["proof_environment"]["manifest_sha256"] == environment
            and receipt["input_command"]["compiler_sha256"] == installation.compiler_digest
            and proof[0] == raw_digest(generated.encode("utf-8")) and all(map(_digest, proof))
            and blocked.isdisjoint(proof), _CODE + "_PROOF")
    return {"proof_source_sha256": proof[0], "proof_object_sha256": proof[1], "proof_environment_sha256": environment,
            "compiler_sha256": installation.compiler_digest, "input_audits": receipt["input_audits"],
            "method_audits": receipt["method_audits"]}


def transport_geometry(transport, budget):
    """Open exact geometry from an in-process rectangular transport result."""
    source = _box(transport["source_intervals"], budget)
    destination = _box(transport["destination_intervals"], budget)
    maps = []
    for direction in ("forward", "reverse"):
        wire = transport["map"][direction]
        offsets = [rational(value, budget.limits.input_integer_bits) for value in wire["translation"]]
        maps.append((_matrix(wire["matrix"], len(source)), offsets))
    return source, destination, *maps


def replay_region_images(transport, geometry, *, read, installation, budget, blocked, face_groups=()):
    """Replay the original affine transport and its finite unions of closed faces."""
    documents = {role: read(transport[role]["source"], LIMITS.bytes) for role in ("transport", "source", "destination")}
    documents["witness"] = read(transport["witness_sha256"], LIMITS.bytes)
    originals = [[read(frame["source"], LIMITS.bytes) for frame in transport[role]]
                 for role in ("source_frames", "destination_frames")]
    return _native(documents, originals, *geometry, installation, budget, blocked, face_groups=face_groups)


def bind_rectangular_transports(selections, *, contexts, rows, read, installation, budget, blocked):
    """Require the adopted witness to be the exact two-sided map for the selected domains."""
    require(type(selections) is list and selections, _CODE + "_SELECTION")
    indexed = {pin: {} for pin in contexts}
    for item in rows:
        indexed[item["context"]][item["identifier"]] = item
    bound = {}
    for selected in selections:
        budget.tick()
        fields(selected, ("context", "transport", "witness"), _CODE + "_SELECTION")
        context, pin = selected["context"], selected["witness"]
        require(_digest(context) and context in contexts and _digest(pin), _CODE + "_SELECTION")

        def row(identifier, kind):
            return original_consumer_row(contexts[context], indexed[context], identifier, kind, budget,
                                         code=_CODE + "_DECLARATION")

        transport, view = row(selected["transport"], "transport")
        key = (context, transport["identifier"])
        require(key not in bound, _CODE + "_DUPLICATE")
        source, incoming = row(view["source_declaration"], "domain")
        destination, outgoing = row(view["destination"], "domain")
        require(incoming["spatial_dimension"] == outgoing["spatial_dimension"] and incoming["time"] == outgoing["time"],
                _CODE + "_DOMAIN")
        previous, root_to_source = _frame_chain(incoming["frame"], row, budget)
        following, root_to_destination = _frame_chain(outgoing["frame"], row, budget)
        require(previous[0] == following[0], _CODE + "_ROOT")
        forward = _compose(root_to_destination, _inverse(root_to_source, budget), budget)
        reverse = _compose(root_to_source, _inverse(root_to_destination, budget), budget)
        source_box, destination_box = _box(incoming["extent"], budget), _box(outgoing["extent"], budget)
        _contained(source_box, destination_box, forward, budget)
        _contained(destination_box, source_box, reverse, budget)
        roles = view["witness"]
        material = {"format": WITNESS, "frame_witness": roles["frame"], "domain_witness": roles["domain"],
                    "forward": _wire(forward, budget), "reverse": _wire(reverse, budget)}
        raw = read(pin, LIMITS.bytes)
        require(raw == canonical(material, LIMITS), _CODE + "_WITNESS")
        result = {"context": context, "transport": transport, "source": source, "destination": destination,
                  "source_frames": previous, "destination_frames": following, "witness_sha256": pin,
                  "map": material, "source_intervals": incoming["extent"], "destination_intervals": outgoing["extent"],
                  "time": incoming["time"], "remaining_roles": sorted(roles.keys() - {"frame", "domain"}),
                  "physical_frame_calibration_established": False}
        if installation is not None:
            result["native"] = replay_region_images(
                result, (source_box, destination_box, forward, reverse), read=read, installation=installation,
                budget=budget, blocked=blocked,
            )
        bound[key] = result
    return [item for _, item in sorted(bound.items())]
