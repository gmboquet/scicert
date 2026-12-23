"""Reconstruct and prove a finite affine intended-use claim from its originals."""

from collections.abc import Mapping
from fractions import Fraction
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, byte_source, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.core.owned_library import ordered_imports
from scicert.evidence import affine_feasibility_native as feasibility
from scicert.evidence import affine_projection_native as projection
from scicert.numerics import model_relations

from .scientific import bind_source


MODULE = "SciCert.Dynamics.AffineIntendedUseSource"
NAMESPACE = "SciCertAffineIntendedUseInput"
METHODS = [
    "SciCert.Wire.Grammar.decoder_sound", "SciCert.Wire.Fields.decodeBytes_sound",
    MODULE + ".value_difference", *feasibility.METHODS, *projection.METHODS,
]
_MAX_WIRE_BYTES = 250_000
_MODEL_ROLES = ("source_model", "target_model", "structural_reference")
_NUMERIC_ROLES = (*_MODEL_ROLES, "observable_map", "intended_use")
_RESULT_ROLES = ("reduction_error", "structural_discrepancy", "combined_error")


def _original(attachments, pin, size=None):
    raw = attachments.get(pin)
    require(type(raw) is bytes and (size is None or len(raw) == size) and raw_digest(raw) == pin,
            "NATIVE_AFFINE_USE_ORIGINAL", pin)
    return raw


def _endpoints(form, bounds, budget):
    """For each directed objective, retain an attaining corner and tight box multipliers."""
    offset, *coefficients = form
    endpoints = {}
    for direction, side in ((-1, "lower"), (1, "upper")):
        corner, weights = [], []
        value = offset
        for coefficient, (lower, upper) in zip(coefficients, bounds, strict=True):
            signed = direction * coefficient
            chosen = upper if signed > 0 else lower
            corner.append(chosen)
            weights.extend((max(0, signed), max(0, -signed)))
            value = budget.fraction(value + budget.fraction(coefficient * chosen))
        endpoints[side] = (value, corner, weights)
    return endpoints


def _render(checked, originals, request, budget):
    report = checked["report"]
    coordinates, outputs = report["coordinate_order"], report["output_order"]
    dimension = len(coordinates)
    use = report["intended_use"]
    bounds = [tuple(map(Fraction, pair)) for pair in use["bounds"]]
    weights = tuple(map(Fraction, decode(originals["observable_map"], budget.limits)["weights"]))
    forms = []
    for role in _MODEL_ROLES:
        model = decode(originals[role], budget.limits)
        rows = model_relations._affine_rows(model, outputs, coordinates, 256, "NATIVE_AFFINE_USE_MODEL")
        forms.append(model_relations._project_rows(rows, weights, budget))
    cap = Fraction(checked["relation"]["maximum_intended_use_error"])

    def quote(value):
        return feasibility._rational(value, budget)

    def form_wire(form):
        offset, *coefficients = form
        return f"⟨{quote(offset)}, {feasibility._numbers(coefficients, budget)}⟩"

    lines = SourceLines(budget.limits.bytes)
    lines.extend([
        f"import {MODULE}",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 10000000",
        f"namespace {NAMESPACE}",
        f"open {MODULE} {feasibility.MODULE} {projection.MODULE}",
    ])
    for index, raw in enumerate([*(originals[role] for role in _NUMERIC_ROLES), request]):
        lines.append(f"def original{index} : List UInt8 := {byte_source(raw)}")
    box = "[" + ", ".join(f"({quote(lo)}, {quote(hi)})" for lo, hi in bounds) + "]"
    args = ", ".join([box, *map(form_wire, forms), quote(cap)])
    lines.append(f"def selected : Projection := ⟨{args}⟩")
    decoded = "readProjection original0 original1 original2 original3 original4 original5 = some selected"
    lines.extend([
        f"theorem originals_determine_projection : {decoded} := "
        + kernel_decision(decoded, "NATIVE_AFFINE_USE_PROJECTION"),
        "#print axioms originals_determine_projection",
    ])
    audits = ["originals_determine_projection"]

    differences = (
        ("target", "reduced"), ("reference", "target"), ("reference", "reduced"),
    )
    for index, (role, (left, right)) in enumerate(zip(_RESULT_ROLES, differences, strict=True)):
        row = use[role]
        coefficients = tuple(map(Fraction, row["coefficients"]))
        form = (Fraction(row["offset"]), *coefficients)
        endpoints = _endpoints(form, bounds, budget)
        require((endpoints["lower"][0], endpoints["upper"][0]) == tuple(map(Fraction, row["interval"])),
                "NATIVE_AFFINE_USE_ENDPOINTS", role)
        lines.append(f"def rows{index} : List Row := boxRows selected.bounds")
        fragment, names = projection.render(index, dimension, form[0], coefficients, endpoints, budget)
        lines.extend(fragment)
        audits.extend(names)
        lines.append(f"def difference{index} : Form := ⟨objectiveOffset{index}, objectiveCoeffs{index}⟩")
        difference = f"Difference {dimension} selected.{left} selected.{right} difference{index}"
        check = f"difference{index}_of_originals"
        bound = f"original_difference{index}_range"
        lines.extend([
            f"theorem {check} : {difference} := " + kernel_decision(difference, "NATIVE_AFFINE_USE_DIFFERENCE"),
            f"theorem {bound} (y : ℝ) :",
            f"    (∃ x, Fits {dimension} rows{index} x ∧",
            f"      value {dimension} selected.{left}.offset selected.{left}.coefficients x -",
            f"      value {dimension} selected.{right}.offset selected.{right}.coefficients x = y) ↔",
            f"    (lower{index} : ℝ) ≤ y ∧ y ≤ (upper{index} : ℝ) := by",
            f"  simpa only [← value_difference {check}] using range{index} y",
            f"#print axioms {check}",
            f"#print axioms {bound}",
        ])
        audits.extend((check, bound))

    cap_check = "-selected.cap ≤ lower2 ∧ upper2 ≤ selected.cap"
    original_error = (
        f"value {dimension} selected.reference.offset selected.reference.coefficients x - "
        f"value {dimension} selected.reduced.offset selected.reduced.coefficients x"
    )
    lines.extend([
        f"theorem adopted_cap_contains_range : {cap_check} := "
        + kernel_decision(cap_check, "NATIVE_AFFINE_USE_CAP"),
        f"theorem original_observable_error_within_cap (x : Fin {dimension} → ℝ)",
        f"    (hx : Fits {dimension} rows2 x) : |{original_error}| ≤ (selected.cap : ℝ) := by",
        f"  have bounds := (original_difference2_range ({original_error})).mp ⟨x, hx, rfl⟩",
        "  have capLow : -(selected.cap : ℝ) ≤ (lower2 : ℝ) := by",
        "    exact_mod_cast adopted_cap_contains_range.1",
        "  have capHigh : (upper2 : ℝ) ≤ (selected.cap : ℝ) := by",
        "    exact_mod_cast adopted_cap_contains_range.2",
        "  exact abs_le.mpr ⟨capLow.trans bounds.1, bounds.2.trans capHigh⟩",
        "#print axioms adopted_cap_contains_range",
        "#print axioms original_observable_error_within_cap",
        f"end {NAMESPACE}",
    ])
    audits.extend(("adopted_cap_contains_range", "original_observable_error_within_cap"))
    return lines.source(), [f"{NAMESPACE}.{name}" for name in audits]


def render_affine_intended_use_proof(source, request, *, adopted_source_sha256, adopted_request_sha256,
                                     attachments, binding, budget=None):
    """Render a verifier-owned proof while retaining the independently selected source bindings."""
    budget = budget or Budget()
    require(type(source) is bytes and raw_digest(source) == adopted_source_sha256, "NATIVE_AFFINE_USE_SOURCE_PIN")
    require(type(request) is bytes and raw_digest(request) == adopted_request_sha256,
            "NATIVE_AFFINE_USE_REQUEST_PIN")
    require(isinstance(attachments, Mapping), "NATIVE_AFFINE_USE_ATTACHMENTS")
    admitted = bind_source(source).binding(binding)
    require(admitted.profile == "dynamics.affine_model_reduction", "NATIVE_AFFINE_USE_PROFILE")
    require(admitted.value["request_digest"] == adopted_request_sha256, "NATIVE_AFFINE_USE_REQUEST_PIN")
    packet_pin = admitted.value["packet_digest"]
    packet = _original(attachments, packet_pin)
    checked = admitted.verify(request=request, attachments=attachments)["affine_model_reduction"]
    require(checked["format"] == model_relations.AFFINE_USE_RESULT, "NATIVE_AFFINE_USE_PROFILE")
    originals = {
        role: _original(attachments, checked["originals"][role]["sha256"], checked["originals"][role]["bytes"])
        for role in _NUMERIC_ROLES
    }
    require(all(len(raw) <= _MAX_WIRE_BYTES for raw in (request, *originals.values()))
            and len(source) + len(request) + len(packet) + sum(map(len, originals.values())) <= budget.limits.bytes,
            "BYTE_LIMIT")
    proof, audits = _render(checked, originals, request, budget)
    return proof, audits, checked


def certify_affine_intended_use(source, request, *, adopted_source_sha256, adopted_request_sha256,
                                attachments, binding, installation, proof_path, budget=None):
    """Check the original numeric relation and exact attainable ranges in an approved Lean installation."""
    from scicert.packages import catalog, dynamics

    require(isinstance(installation, LeanInstallation), "NATIVE_AFFINE_USE_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout))
    proof, audits, checked = render_affine_intended_use_proof(
        source, request, adopted_source_sha256=adopted_source_sha256, adopted_request_sha256=adopted_request_sha256,
        attachments=attachments, binding=binding, budget=budget,
    )
    result = check_owned_source(
        installation, ordered_imports(installation, [MODULE], budget), METHODS, audits, proof, proof_path, budget,
        helpers=[Path(__file__), *(Path(module.__file__) for module in
                                   (model_relations, feasibility, projection, catalog, dynamics))],
        source_limit=budget.limits.bytes,
    )
    return {
        "format": "scicert-native-affine-intended-use/1",
        "source_sha256": adopted_source_sha256,
        "binding": binding,
        "relation": checked,
        "native": result,
        "scope": "Kernel reconstruction of the original numeric projections, three exact real affine ranges and the adopted combined error cap.",
        "kernel_checked": True,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
