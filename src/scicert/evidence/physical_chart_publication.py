"""Prepare original rectangular chart inputs for GeoLean's real transport theorems."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.scientific_kernel import _rational, _string
from ..core.scientific_types import decode_declaration
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .physical_chart_acceptance import INTAKE, PREFIX, SELECTION_PATH, revalidate_physical_chart
from .published_originals import write_publication
from .workload_measurement import _digest


REFERENCE_SELECTION = "scicert-w38-chart-reference-selection/1"
FORMAT = "scicert-w38-physical-chart-proof-inputs/1"
MANIFEST = "w38-physical-chart-proof-inputs.json"
PROOF_FILE = "SelectedPhysicalCharts.lean"
VARIATIONAL_FORMAT = "scicert-w38-physical-chart-variational-proof-inputs/1"
VARIATIONAL_MANIFEST = "w38-physical-chart-variational-proof-inputs.json"
VARIATIONAL_PROOF_FILE = "SelectedPhysicalChartVariational.lean"
PRODUCER = "GL-W38-A05-HANDOFF"
_CODE = "W38_PHYSICAL_CHART_PUBLICATION"
_CHARTS = (("2d", 2, "TwoD", ""), ("3d", 3, "ThreeD", "3"))
_REFERENCES = (("measure", "measure_source"), ("gradient", "gradient_source"), ("diffusion", "operator_source"))
_NAMESPACE = "GeoLean.SciCertPhysicalChart"
METHOD_DECLARATIONS = tuple(
    f"GeoLean.General.PhysicalChartSource.OriginalPhysicalChart{suffix}Certificate.{name}"
    for _, _, _, suffix in _CHARTS for name in ("rectangle_geometry", "rectangle_weakForm")
)
VARIATIONAL_METHOD_DECLARATIONS = (
    *METHOD_DECLARATIONS,
    *(f"GeoLean.General.PhysicalChartSource.OriginalPhysicalChart{suffix}Certificate.rectangle_variationalTransport"
      for _, _, _, suffix in _CHARTS),
    "GeoLean.Scientific.VariationalTransport.Transport.solutionSet",
    "GeoLean.Scientific.VariationalTransport.Transport.outputTarget_image",
)
_OBLIGATIONS = (
    "Independent calibration must bind the selected chart, original fields and actual physical region.",
    "Weak-form transport requires matched operator and covectors and integrability on the chart image.",
    "A whole-space solution and output transport still requires the actual variational equivalence and form/load premises.",
)


def _source_index(reference):
    return f'⟨"{reference["sha256"]}", {reference["bytes"]}⟩'


def _variational_target(dimension):
    return f"""theorem variational_target
    {{V W : Type*}} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {{sourceProblem : GeoLean.FEM.Variational.Problem V}}
    {{targetProblem : GeoLean.FEM.Variational.Problem W}}
    (stateMap : V ≃L[ℝ] W)
    (forms : RectangleDiffusionForms sourceProblem targetProblem region chart.chart.realMapFin)
    {{calibrated : RectangleCalibration {dimension}}}
    (fields : ∀ u v, CalibratedFields source domain references region chart.chart.realMapFin
      chart.chart.realPhysicalDiffusion chart.chart.realPhysicalCovector
      (forms.referenceFields u v) (forms.physicalFields (stateMap u) (stateMap v)) calibrated)
    (load : ∀ v, targetProblem.load (stateMap v) = sourceProblem.load v)
    (sourceOutput : V →L[ℝ] ℝ) (targetOutput : W →L[ℝ] ℝ) (convert : ℝ → ℝ)
    (outputMap : ∀ state ∈ VariationalTransport.solutionSet sourceProblem,
      targetOutput (stateMap state) = convert (sourceOutput state)) :
    VariationalTransport.solutionSet targetProblem = stateMap '' VariationalTransport.solutionSet sourceProblem ∧
      VariationalTransport.outputTarget targetProblem targetOutput =
        convert '' VariationalTransport.outputTarget sourceProblem sourceOutput"""


def _proof_case(data, dimension, namespace, suffix, *, variational=False):
    originals = data["originals"]
    bounds = data["domain"]["extent"]
    axes = ("x", "y", "z")[:dimension]
    lower = ", ".join(_rational(bounds[axis]["lower"]) for axis in axes)
    upper = ", ".join(_rational(bounds[axis]["upper"]) for axis in axes)
    time = data["domain"]["time"]
    time_declaration = ".none" if time is False else (
        f".interval {_rational(time['lower'])} {_rational(time['upper'])} (by decide +kernel)"
    )
    measure, gradient, diffusion = (_source_index(data["references"][role]) for role, _ in _REFERENCES)
    chart, request = (originals[key]["sha256"].removeprefix("sha256:") for key in ("chart", "request"))
    source_volume, image_volume = (_rational(data["results"][role]) for role in ("source_volume", "physical_volume"))
    geometry = f"""theorem geometry :
    volume region = ENNReal.ofReal ({source_volume} : ℝ) ∧
      Measure.map chart.chart.realMapFin (volume.restrict region) =
        ENNReal.ofReal |(chart.chart.matrix.det : ℝ)⁻¹| • volume.restrict (chart.chart.realMapFin '' region) ∧
      volume (chart.chart.realMapFin '' region) = ENNReal.ofReal ({image_volume} : ℝ)"""
    weak_form = f"""theorem weak_form {{reference physical : PhysicalChart.DiffusionFields {dimension}}}
    {{calibrated : RectangleCalibration {dimension}}}
    (fields : CalibratedFields source domain references region chart.chart.realMapFin
      chart.chart.realPhysicalDiffusion chart.chart.realPhysicalCovector reference physical calibrated) :
    calibrated source domain references region chart.chart.realMapFin reference physical ∧
      IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) =
        ∫ point in chart.chart.realMapFin '' region, physical.density point"""
    binding = "\n".join(
        f"  | .{role} => {_string(name)}"
        for role, name in (
            ("domain", data["domain_identifier"]), ("physicalFrame", data["physical_frame_identifier"]),
            *((role, data["reference_names"][role]) for role, _ in _REFERENCES),
        )
    )
    statements = {"geometry": geometry, "weak_form": weak_form}
    variational_source = ""
    if variational:
        statement = _variational_target(dimension)
        statements["variational_target"] = statement
        variational_source = f"""
{statement} := by
  let transport := original.rectangle_variationalTransport admitted rfl stateMap forms fields load
  exact ⟨transport.solutionSet, transport.outputTarget_image sourceOutput targetOutput convert outputMap⟩
"""
    source = f'''
namespace {namespace}

private def frame : CoordinateFrame :=
  ⟨{_source_index(originals["source_frame"])}, {_string(data["source_frame_parent"] or "")}, {dimension}⟩
private def domain : Domain :=
  ⟨{_source_index(originals["domain"])}, frame, {_string(data["domain_identifier"])}, {time_declaration}⟩
private def references : ChartReferences :=
  ⟨⟨{_source_index(originals["physical_frame"])}, {_string(data["physical_frame_parent"] or "")}, {dimension}⟩,
    {measure}, {gradient}, {diffusion}⟩
private def expectedName : ChartReferenceRole → String
{binding}
private def resolve : ResolveChartReference := fun role name =>
  if name = expectedName role then some (references.reference domain role) else none

private def rectangle : RectangularDomain frame := ⟨![{lower}], ![{upper}], by decide +kernel⟩
private def region := rectangle.realRegion (dimension := {dimension}) rfl
private def chartBytes := bytes (include_str "objects/{chart}")
private def requestBytes := bytes (include_str "objects/{request}")
private def source : SourceIndex := {_source_index(originals["chart"])}
private def decodedChart := GeoLean.Wire.Fields.decodeBytes (physicalChart{suffix}? bits) chartBytes limits
private theorem chartPresent : decodedChart.isSome = true := by decide +kernel
private def chart : PhysicalChart.Declaration{suffix} := decodedChart.get chartPresent
private def decodedRequest := GeoLean.Wire.Fields.decodeBytes (request? source.digest) requestBytes limits
private theorem requestPresent : decodedRequest.isSome = true := by decide +kernel
private def request : ChartRequest := decodedRequest.get requestPresent
private def original : OriginalPhysicalChart{suffix}Certificate chartBytes requestBytes limits bits source.digest chart request :=
  ⟨Option.eq_some_of_isSome chartPresent, Option.eq_some_of_isSome requestPresent⟩
private theorem admitted :
    original.checkRectangle source "{data["requested_target"]}" (domain := domain) rectangle references resolve = true := by
  decide +kernel

{geometry} := by
  have checked := original.rectangle_geometry admitted rfl
  have sourceExact : chart.sourceVolume = {source_volume} := by decide +kernel
  have imageExact : chart.chart.physicalVolume chart.sourceVolume = {image_volume} := by decide +kernel
  exact ⟨checked.1.trans (congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) sourceExact),
    checked.2.1, checked.2.2.trans (congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) imageExact)⟩

{weak_form} :=
  (original.rectangle_weakForm admitted rfl fields).2
{variational_source}
end {namespace}
'''
    return source, {f"{_NAMESPACE}.{namespace}.{name}": statement.encode("utf-8")
                    for name, statement in statements.items()}


def _proof_source(cases, preparation_pin, *, variational=False):
    module = "PhysicalChartVariational" if variational else "PhysicalChartReplay"
    variational_scope = "open GeoLean.Scientific\n" if variational else ""
    source = f'''import GeoLean.Scientific.{module}

namespace {_NAMESPACE}

open GeoLean.General GeoLean.General.PhysicalChartSource GeoLean.General.ScientificTypeSource MeasureTheory
{variational_scope}open scoped BigOperators

set_option maxRecDepth 30000
set_option maxHeartbeats 72000000

-- Exact host preparation {preparation_pin}
private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def bits : Nat := {LIMITS.input_integer_bits}
private def limits : GeoLean.Wire.Limits :=
  {{ bytes := {LIMITS.bytes}, depth := {LIMITS.depth}, nodes := {LIMITS.nodes},
     stringChars := {LIMITS.string_chars} }}
'''
    statements = {}
    for role, dimension, namespace, suffix in _CHARTS:
        case_source, case_statements = _proof_case(cases[role], dimension, namespace, suffix, variational=variational)
        source += case_source
        statements.update(case_statements)
    methods = VARIATIONAL_METHOD_DECLARATIONS if variational else METHOD_DECLARATIONS
    audits = "\n".join(f"#print axioms {name}" for name in (*methods, *statements))
    source += f"\nend {_NAMESPACE}\n\n{audits}\n"
    return source.encode("utf-8"), statements


def _prepare_case(case, reference_case, artifacts, read, budget):
    scope = fields(reference_case, (role for role, _ in _REFERENCES), _CODE + "_REFERENCES")
    pins = case["originals"]
    originals = {role: {"sha256": pin, "bytes": len(artifacts[PREFIX + "objects/" + pin.removeprefix("sha256:")])}
                 for role, pin in pins.items()}

    def raw(role):
        return artifacts[PREFIX + "objects/" + pins[role].removeprefix("sha256:")]

    chart, domain, frame, physical = (
        decode_declaration(raw(role), limits=LIMITS) for role in ("chart", "domain", "source_frame", "physical_frame")
    )
    references, names = {}, {}
    for role, field in _REFERENCES:
        selected = fields(scope[role], ("identifier", "original"), _CODE + "_REFERENCE")
        require(selected["identifier"] == chart.payload[field], _CODE + "_REFERENCE_IDENTITY", role)
        verify_source_index(selected["original"], read, budget, prefix=_CODE)
        references[role], names[role] = selected["original"], selected["identifier"]
    request = decode(raw("request"), LIMITS)
    return {
        "originals": originals, "references": references, "reference_names": names,
        "requested_target": request["target"], "domain_identifier": domain.identifier, "domain": domain.payload,
        "source_frame_parent": frame.payload["parent"], "physical_frame_parent": physical.payload["parent"],
        "physical_frame_identifier": physical.identifier,
        "results": {role: case["transport"][role] for role in ("source_volume", "physical_volume", "determinant")},
    }


def assemble_physical_chart_proof_inputs(
    artifacts, reference_selection, *, adopted_digest, reference_digest, reference_originals, candidate, trust, now, max_age,
    variational=False,
):
    """Prepare restricted measure and conditional weak-form claims from the host's selected originals."""
    require(_digest(reference_digest) and type(reference_selection) is bytes
            and 0 < len(reference_selection) <= LIMITS.bytes and raw_digest(reference_selection) == reference_digest,
            _CODE + "_SELECTION_PIN")
    selected = fields(decode(reference_selection, LIMITS), ("format", "chart_selection_sha256", "cases"),
                      _CODE + "_SELECTION")
    require(selected["format"] == REFERENCE_SELECTION and reference_selection == canonical(selected, LIMITS)
            and selected["chart_selection_sha256"] == adopted_digest, _CODE + "_SELECTION")
    originals = {path: body for path, body in artifacts.items() if path.startswith(PREFIX)}
    observed, paths = revalidate_physical_chart(
        originals, approval=adopted_digest, candidate=candidate, trust=trust, now=now, max_age=max_age,
    )
    blocked = trust.withdrawn | trust.advisories
    require(reference_digest not in blocked, _CODE + "_RESTRICTED")
    references = {}

    def original(pin):
        raw = reference_originals[pin]
        references[pin] = raw
        return raw

    read = original_reader(original, blocked, prefix=_CODE)
    cases = fields(selected["cases"], (role for role, *_ in _CHARTS), _CODE + "_CASES")
    budget = Budget(LIMITS)
    prepared = {role: _prepare_case(observed["charts"][role], cases[role], originals, read, budget)
                for role, *_ in _CHARTS}
    preparation = canonical({
        "selection_sha256": adopted_digest, "reference_selection_sha256": reference_digest, "candidate": candidate,
        "trust_snapshot": trust.identity(), "cases": prepared, "separate_unit_reading": observed["unit_reading"],
        "remaining_premises": list(_OBLIGATIONS),
    }, LIMITS)
    preparation_pin = raw_digest(preparation)
    source, statements = _proof_source(prepared, preparation_pin, variational=variational)
    require(len(source) <= LIMITS.bytes, _CODE + "_SOURCE_LIMIT")
    original_paths = {path: raw_digest(originals[path]) for path in paths}
    require(original_paths[SELECTION_PATH] == adopted_digest, _CODE + "_ORIGINAL_ROLES")
    statements_by_pin = {raw_digest(raw): raw for raw in statements.values()}
    statement_pins = {decl: raw_digest(raw) for decl, raw in statements.items()}
    statement_roster = canonical({"format": "scicert-w38-physical-chart-statements/1", "statements": statement_pins}, LIMITS)
    source_pin, roster_pin = raw_digest(source), raw_digest(statement_roster)
    derived = {preparation_pin: preparation, source_pin: source, roster_pin: statement_roster, **statements_by_pin}
    require(set(derived).isdisjoint(blocked), _CODE + "_RESTRICTED")
    contents = {pin: originals[path] for path, pin in original_paths.items()}
    contents.update({**references, reference_digest: reference_selection, **derived})
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "bytes": len(raw), "sha256": pin}
             for pin, raw in contents.items()}
    return {
        "format": VARIATIONAL_FORMAT if variational else FORMAT,
        "status": "OPEN", "candidate": dict(candidate), "trust_snapshot": trust.identity(),
        "formal_intake": INTAKE, "producer": PRODUCER, "chart_selection_sha256": adopted_digest,
        "reference_selection_sha256": reference_digest, "originals": original_paths, "cases": prepared,
        "host_preparation_sha256": preparation_pin, "proof_source_sha256": source_pin,
        "proof_file": VARIATIONAL_PROOF_FILE if variational else PROOF_FILE,
        "statement_sha256": roster_pin, "statements": statement_pins,
        "required_theorems": list(VARIATIONAL_METHOD_DECLARATIONS if variational else METHOD_DECLARATIONS),
        "remaining_premises": list(_OBLIGATIONS), "files": files,
        "kernel_checked": False, "empirical_calibration_established": False,
    }, contents


def publish_physical_chart_proof_inputs(artifacts, reference_selection, *, output, variational=False, **options):
    """Publish original chart proof inputs with an optional variational companion scope."""
    manifest, contents = assemble_physical_chart_proof_inputs(
        artifacts, reference_selection, variational=variational, **options,
    )
    name = VARIATIONAL_MANIFEST if variational else MANIFEST
    write_publication(output, name, canonical(manifest, LIMITS), contents, manifest["files"])
    return manifest
