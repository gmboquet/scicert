"""Candidate-bound Lean replay for owned scientific declarations."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
from typing import Any

from .budget import Budget
from .errors import require
from .lean_bridge import LeanInstallation
from .lean_source import byte_source
from .owned_kernel import PACKAGE, check_owned_source
from .scientific_types import Declaration, _physical_chart_numerics, decode_declaration
from .source_correspondence import (
    Correspondence, SourceRequest, bind_correspondence, conclusion_identity, declaration_request_target,
    decode_request, validate_declaration_request,
)
from ..numerics.rational import format_q

MODULES = [
    "SciCert.Wire.StrictJson",
    "SciCert.Wire.FormalGrammar",
    "SciCert.Wire.GrammarLemmas",
    "SciCert.Wire.ParserSoundness",
    "SciCert.Wire.RecursiveSoundness",
    "SciCert.Wire.ResourceSoundness",
    "SciCert.Wire.RationalText",
    "SciCert.Wire.Fields",
    "SciCert.General.ScientificTypeSource",
]
METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalChartCertificate.source_meaning"]
INPUT_AUDITS = [
    "SciCert.ScientificTypeInput.source_decode",
    "SciCert.ScientificTypeInput.request_decode",
    "SciCert.ScientificTypeInput.original_meaning",
    "SciCert.ScientificTypeInput.scale_positive",
]
PHYSICAL_CHART_MODULES = MODULES + [
    "SciCert.General.PhysicalChart",
    "SciCert.General.PhysicalChartSource",
]
PHYSICAL_CHART_METHOD_AUDITS = [
    "SciCert.General.PhysicalChartSource.OriginalPhysicalChartCertificate.source_meaning",
    "SciCert.General.PhysicalChart.Chart.diffusion_density",
    "SciCert.General.PhysicalChart.Declaration.change_of_variables",
    "SciCert.General.PhysicalChart.Declaration.orientation_sign",
]
PHYSICAL_CHART_INPUT_AUDITS = [
    "SciCert.ScientificPhysicalChartInput.source_decode",
    "SciCert.ScientificPhysicalChartInput.request_decode",
    "SciCert.ScientificPhysicalChartInput.original_meaning",
    "SciCert.ScientificPhysicalChartInput.jacobian_nonzero",
    "SciCert.ScientificPhysicalChartInput.source_volume_nonnegative",
    "SciCert.ScientificPhysicalChartInput.diffusion_symmetric",
    "SciCert.ScientificPhysicalChartInput.inverse_roundtrip",
    "SciCert.ScientificPhysicalChartInput.change_of_variables",
    "SciCert.ScientificPhysicalChartInput.orientation_sign",
]
PHYSICAL_CHART3_METHOD_AUDITS = [
    "SciCert.General.PhysicalChartSource.OriginalPhysicalChart3Certificate.source_meaning",
    "SciCert.General.PhysicalChart.Chart3.diffusion_density",
    "SciCert.General.PhysicalChart.Declaration3.change_of_variables",
    "SciCert.General.PhysicalChart.Declaration3.orientation_sign",
]
PHYSICAL_CHART3_INPUT_AUDITS = [
    "SciCert.ScientificPhysicalChart3Input.source_decode",
    "SciCert.ScientificPhysicalChart3Input.request_decode",
    "SciCert.ScientificPhysicalChart3Input.original_meaning",
    "SciCert.ScientificPhysicalChart3Input.jacobian_nonzero",
    "SciCert.ScientificPhysicalChart3Input.source_volume_nonnegative",
    "SciCert.ScientificPhysicalChart3Input.diffusion_symmetric",
    "SciCert.ScientificPhysicalChart3Input.inverse_roundtrip",
    "SciCert.ScientificPhysicalChart3Input.change_of_variables",
    "SciCert.ScientificPhysicalChart3Input.orientation_sign",
    "SciCert.ScientificPhysicalChart3Input.determinant_result",
    "SciCert.ScientificPhysicalChart3Input.signed_volume_result",
    "SciCert.ScientificPhysicalChart3Input.unsigned_volume_result",
    "SciCert.ScientificPhysicalChart3Input.gradient_result",
    "SciCert.ScientificPhysicalChart3Input.diffusion_result",
    "SciCert.ScientificPhysicalChart3Input.weak_density_result",
]
PHYSICAL_CHART3_NEGATIVE_AUDITS = {
    "matrix": "SciCert.ScientificPhysicalChart3Negative.source_binding_rejected",
    "source": "SciCert.ScientificPhysicalChart3Negative.source_binding_rejected",
    "request": "SciCert.ScientificPhysicalChart3Negative.request_binding_rejected",
    "result": "SciCert.ScientificPhysicalChart3Negative.result_binding_rejected",
    "invalid-source": "SciCert.ScientificPhysicalChart3Negative.source_rejected",
}
DOMAIN_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalDomainCertificate.source_meaning"]
DOMAIN_INPUT_AUDITS = [
    "SciCert.ScientificDomainInput.source_decode",
    "SciCert.ScientificDomainInput.request_decode",
    "SciCert.ScientificDomainInput.original_meaning",
    "SciCert.ScientificDomainInput.extent_present",
]
DIMENSION_MODULES = [
    "SciCert.Units",
    "SciCert.Scientific.Measures",
    "SciCert.Scientific.Dimensions",
] + MODULES
DIMENSION_METHOD_AUDITS = [
    "SciCert.General.ScientificTypeSource.OriginalDimensionCertificate.source_meaning",
    "SciCert.Scientific.Dimensions.fromIntegerWire_integerWire",
    "SciCert.Scientific.Dimensions.fromIntegerWire_injective",
    "SciCert.Scientific.Dimensions.fromIntegerWire_rejects_short_wire",
    "SciCert.Scientific.Dimensions.fromIntegerWire_rejects_extra_axis",
    "SciCert.Scientific.Dimensions.fromIntegerWire_rejects_out_of_range",
    "SciCert.Scientific.Dimensions.fromIntegerWire_changed_exponent_is_not_identified",
]
DIMENSION_INPUT_AUDITS = [
    "SciCert.ScientificDimensionInput.source_decode",
    "SciCert.ScientificDimensionInput.request_decode",
    "SciCert.ScientificDimensionInput.original_meaning",
    "SciCert.ScientificDimensionInput.seven_exponents",
    "SciCert.ScientificDimensionInput.historical_adapter",
]
AFFINE_UNIT_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalAffineUnitCertificate.source_meaning"]
AFFINE_UNIT_INPUT_AUDITS = [
    "SciCert.ScientificAffineUnitInput.source_decode",
    "SciCert.ScientificAffineUnitInput.request_decode",
    "SciCert.ScientificAffineUnitInput.original_meaning",
    "SciCert.ScientificAffineUnitInput.scale_nonzero",
]
FRAME_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalFrameCertificate.source_meaning"]
FRAME_INPUT_AUDITS = [
    "SciCert.ScientificFrameInput.source_decode",
    "SciCert.ScientificFrameInput.request_decode",
    "SciCert.ScientificFrameInput.original_meaning",
    "SciCert.ScientificFrameInput.transform_nonsingular",
    "SciCert.ScientificFrameInput.root_transform_identity",
]
VECTOR_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalVectorCertificate.source_meaning"]
VECTOR_INPUT_AUDITS = [
    "SciCert.ScientificVectorInput.source_decode",
    "SciCert.ScientificVectorInput.request_decode",
    "SciCert.ScientificVectorInput.original_meaning",
    "SciCert.ScientificVectorInput.length_positive",
]
TENSOR_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalTensorCertificate.source_meaning"]
TENSOR_INPUT_AUDITS = [
    "SciCert.ScientificTensorInput.source_decode",
    "SciCert.ScientificTensorInput.request_decode",
    "SciCert.ScientificTensorInput.original_meaning",
    "SciCert.ScientificTensorInput.rows_positive",
    "SciCert.ScientificTensorInput.columns_positive",
]
BOUNDARY_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalBoundaryCertificate.source_meaning"]
BOUNDARY_INPUT_AUDITS = [
    "SciCert.ScientificBoundaryInput.source_decode",
    "SciCert.ScientificBoundaryInput.request_decode",
    "SciCert.ScientificBoundaryInput.original_meaning",
    "SciCert.ScientificBoundaryInput.regions_nonempty",
    "SciCert.ScientificBoundaryInput.lengths_equal",
    "SciCert.ScientificBoundaryInput.regions_nodup",
]
SPACE_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalSpaceCertificate.source_meaning"]
SPACE_INPUT_AUDITS = [
    "SciCert.ScientificSpaceInput.source_decode",
    "SciCert.ScientificSpaceInput.request_decode",
    "SciCert.ScientificSpaceInput.original_meaning",
    "SciCert.ScientificSpaceInput.dimension_positive",
    "SciCert.ScientificSpaceInput.extent_positive",
]
FUNCTION_SPACE_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalFunctionSpaceCertificate.source_meaning"]
FUNCTION_SPACE_INPUT_AUDITS = [
    "SciCert.ScientificFunctionSpaceInput.source_decode",
    "SciCert.ScientificFunctionSpaceInput.request_decode",
    "SciCert.ScientificFunctionSpaceInput.original_meaning",
    "SciCert.ScientificFunctionSpaceInput.regularity_supported",
]
NORM_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalNormCertificate.source_meaning"]
NORM_INPUT_AUDITS = [
    "SciCert.ScientificNormInput.source_decode",
    "SciCert.ScientificNormInput.request_decode",
    "SciCert.ScientificNormInput.original_meaning",
    "SciCert.ScientificNormInput.kind_supported",
    "SciCert.ScientificNormInput.weight_valid",
]
RANDOM_VARIABLE_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalRandomVariableCertificate.source_meaning"]
RANDOM_VARIABLE_INPUT_AUDITS = [
    "SciCert.ScientificRandomVariableInput.source_decode",
    "SciCert.ScientificRandomVariableInput.request_decode",
    "SciCert.ScientificRandomVariableInput.original_meaning",
    "SciCert.ScientificRandomVariableInput.output_unit_complete",
]
LAW_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalLawCertificate.source_meaning"]
LAW_INPUT_AUDITS = [
    "SciCert.ScientificLawInput.source_decode",
    "SciCert.ScientificLawInput.request_decode",
    "SciCert.ScientificLawInput.original_meaning",
    "SciCert.ScientificLawInput.family_valid",
]
CONSTITUTIVE_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalConstitutiveCertificate.source_meaning"]
CONSTITUTIVE_INPUT_AUDITS = [
    "SciCert.ScientificConstitutiveInput.source_decode",
    "SciCert.ScientificConstitutiveInput.request_decode",
    "SciCert.ScientificConstitutiveInput.original_meaning",
    "SciCert.ScientificConstitutiveInput.process_supported",
]
PROCESS_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalProcessCertificate.source_meaning"]
PROCESS_INPUT_AUDITS = [
    "SciCert.ScientificProcessInput.source_decode",
    "SciCert.ScientificProcessInput.request_decode",
    "SciCert.ScientificProcessInput.original_meaning",
    "SciCert.ScientificProcessInput.process_supported",
]
MODEL_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalModelCertificate.source_meaning"]
MODEL_INPUT_AUDITS = [
    "SciCert.ScientificModelInput.source_decode",
    "SciCert.ScientificModelInput.request_decode",
    "SciCert.ScientificModelInput.original_meaning",
    "SciCert.ScientificModelInput.processes_nodup",
]
TARGET_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalTargetCertificate.source_meaning"]
TARGET_INPUT_AUDITS = [
    "SciCert.ScientificTargetInput.source_decode",
    "SciCert.ScientificTargetInput.request_decode",
    "SciCert.ScientificTargetInput.original_meaning",
    "SciCert.ScientificTargetInput.mode_supported",
    "SciCert.ScientificTargetInput.uniqueness_valid",
]
QOI_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalQoiCertificate.source_meaning"]
QOI_INPUT_AUDITS = [
    "SciCert.ScientificQoiInput.source_decode",
    "SciCert.ScientificQoiInput.request_decode",
    "SciCert.ScientificQoiInput.original_meaning",
    "SciCert.ScientificQoiInput.functional_supported",
]
TRANSPORT_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalTransportCertificate.source_meaning"]
TRANSPORT_INPUT_AUDITS = [
    "SciCert.ScientificTransportInput.source_decode",
    "SciCert.ScientificTransportInput.request_decode",
    "SciCert.ScientificTransportInput.original_meaning",
    "SciCert.ScientificTransportInput.witness_nonempty",
    "SciCert.ScientificTransportInput.witness_nodup",
    "SciCert.ScientificTransportInput.witness_supported",
    "SciCert.ScientificTransportInput.dimension_valid",
]
WORLD_METHOD_AUDITS = ["SciCert.General.ScientificTypeSource.OriginalWorldCertificate.source_meaning"]
WORLD_INPUT_AUDITS = [
    "SciCert.ScientificWorldInput.source_decode",
    "SciCert.ScientificWorldInput.request_decode",
    "SciCert.ScientificWorldInput.original_meaning",
    "SciCert.ScientificWorldInput.assumptions_nonempty",
    "SciCert.ScientificWorldInput.assumptions_nodup",
    "SciCert.ScientificWorldInput.authority_supported",
]


def _string(value: str) -> str:
    return json.dumps(value, ensure_ascii=True)


def _string_list(values: tuple[str, ...]) -> str:
    return "[" + ",".join(_string(value) for value in values) + "]"


def _rational(value: str) -> str:
    numerator, denominator = value.split("/")
    return f"(({numerator} : ℚ) / {denominator})"


def _rational_vector(values: list[str]) -> str:
    return "[" + ",".join(_rational(value) for value in values) + "]"


def _rational_matrix(values: list[list[str]]) -> str:
    return "[" + ",".join(_rational_vector(row) for row in values) + "]"


def _interval(value: dict[str, str]) -> str:
    return f"⟨{_rational(value['lower'])},{_rational(value['upper'])},by decide +kernel⟩"


def _optional_interval(value: dict[str, Any] | None) -> str:
    return "none" if value is None else f"some {_interval(value)}"


def _expected_request(request: SourceRequest) -> str:
    return (
        f"⟨{_string(request.root_kind)},{_string(request.target)},{_string(request.authority)},"
        f"{_string_list(request.assumptions)},{_string(request.source_digest)}⟩"
    )


def _request_decoder(declaration: Declaration) -> str:
    source = _string(declaration.source_digest)
    target = _string(declaration_request_target(declaration))
    return f"request? {source} {target}"


def render_chart_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact chart and request bytes."""
    scale = declaration.payload["meters_per_coordinate"]
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificTypeInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : ChartDeclaration := ⟨{_string(declaration.identifier)},{_string(declaration.payload['domain'])},{_rational(scale)},by decide +kernel⟩
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (chart? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalChartCertificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      chart? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem scale_positive : 0 < expected.metersPerCoordinate := expected.scale_positive
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms scale_positive
end SciCert.ScientificTypeInput
"""


def _render_physical_chart2_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render the unchanged fixed-2D exact-byte affine replay."""
    payload = declaration.payload
    matrix_values = payload["map"]["matrix"]
    matrix = (
        f"⟨{_rational(matrix_values[0][0])},{_rational(matrix_values[0][1])},"
        f"{_rational(matrix_values[1][0])},{_rational(matrix_values[1][1])}⟩"
    )
    translation_values = payload["map"]["translation"]
    translation = f"⟨{_rational(translation_values[0])},{_rational(translation_values[1])}⟩"
    gradient_values = payload["source_gradient"]
    gradient = f"⟨{_rational(gradient_values[0])},{_rational(gradient_values[1])}⟩"
    diffusion_values = payload["source_diffusion"]
    diffusion = (
        f"⟨{_rational(diffusion_values[0][0])},{_rational(diffusion_values[0][1])},"
        f"{_rational(diffusion_values[1][0])},{_rational(diffusion_values[1][1])}⟩"
    )
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['domain'])},"
        f"{_string(payload['physical_frame'])},{_string(payload['measure_source'])},"
        f"{_string(payload['gradient_source'])},{_string(payload['operator_source'])},"
        f"{_rational(payload['source_volume'])},{matrix},{translation},{gradient},{diffusion},"
        "by decide +kernel,by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.PhysicalChartSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificPhysicalChartInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource
open SciCert.General.PhysicalChart SciCert.General.PhysicalChartSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : SciCert.General.PhysicalChart.Declaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (physicalChart? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalPhysicalChartCertificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      physicalChart? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem jacobian_nonzero : expected.matrix.det ≠ 0 := expected.jacobian_nonzero
theorem source_volume_nonnegative : 0 ≤ expected.sourceVolume := expected.source_volume_nonnegative
theorem diffusion_symmetric : expected.sourceDiffusion.transpose = expected.sourceDiffusion := expected.diffusion_symmetric
theorem inverse_roundtrip (source : Vector2) : expected.chart.inverseMap (expected.chart.map source) = source :=
  expected.chart.inverseMap_map source
theorem change_of_variables :
    expected.chart.physicalVolume expected.sourceVolume = expected.chart.absoluteJacobian * expected.sourceVolume ∧
    expected.chart.signedPhysicalVolume expected.sourceVolume = expected.matrix.det * expected.sourceVolume ∧
    expected.matrix.covectorApply (expected.chart.physicalGradient expected.sourceGradient) = expected.sourceGradient ∧
    expected.chart.absoluteJacobian * (expected.chart.physicalDiffusion expected.sourceDiffusion).bilinear
      (expected.chart.physicalGradient expected.sourceGradient) (expected.chart.physicalGradient expected.sourceGradient) =
    expected.sourceDiffusion.bilinear expected.sourceGradient expected.sourceGradient := expected.change_of_variables
theorem orientation_sign :
    (0 < expected.matrix.det → expected.chart.signedPhysicalVolume expected.sourceVolume = expected.chart.physicalVolume expected.sourceVolume) ∧
    (expected.matrix.det < 0 → expected.chart.signedPhysicalVolume expected.sourceVolume = -expected.chart.physicalVolume expected.sourceVolume) :=
  expected.orientation_sign
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms jacobian_nonzero
#print axioms source_volume_nonnegative
#print axioms diffusion_symmetric
#print axioms inverse_roundtrip
#print axioms change_of_variables
#print axioms orientation_sign
end SciCert.ScientificPhysicalChartInput
"""


def _vector3_literal(values: list[str]) -> str:
    return "⟨" + ",".join(_rational(value) for value in values) + "⟩"


def _matrix3_literal(values: list[list[str]]) -> str:
    return "⟨" + ",".join(_rational(entry) for row in values for entry in row) + "⟩"


def _physical_chart3_expected(declaration: Declaration) -> str:
    payload = declaration.payload
    matrix = _matrix3_literal(payload["map"]["matrix"])
    translation = _vector3_literal(payload["map"]["translation"])
    gradient = _vector3_literal(payload["source_gradient"])
    diffusion = _matrix3_literal(payload["source_diffusion"])
    return (
        f"⟨{_string(declaration.identifier)},{_string(payload['domain'])},"
        f"{_string(payload['physical_frame'])},{_string(payload['measure_source'])},"
        f"{_string(payload['gradient_source'])},{_string(payload['operator_source'])},"
        f"{_rational(payload['source_volume'])},{matrix},{translation},{gradient},{diffusion},"
        "by decide +kernel,by decide +kernel,by decide +kernel⟩"
    )


def _physical_chart3_selected_result(
    payload: dict[str, Any], result: dict[str, Any] | None,
) -> dict[str, Any]:
    computed = _physical_chart_numerics(payload, 3)
    keys = (
        "determinant", "signed_physical_volume", "physical_volume",
        "source_weak_density", "jacobian_times_physical_weak_density",
    )
    selected = {key: format_q(computed[key]) for key in keys}
    selected["physical_gradient"] = [format_q(entry) for entry in computed["physical_gradient"]]
    selected["physical_diffusion"] = _format_lean_result_matrix(computed["physical_diffusion"])
    if result is not None:
        require(type(result) is dict, "CHART_RESULT")
        selected = {key: result[key] for key in selected}
    return selected


def _render_physical_chart3_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
    result: dict[str, Any] | None,
) -> str:
    """Render fixed-3D decoding, symbolic transport and exact result bindings."""
    payload = declaration.payload
    expected = _physical_chart3_expected(declaration)
    selected = _physical_chart3_selected_result(payload, result)
    expected_gradient = _vector3_literal(selected["physical_gradient"])
    expected_diffusion = _matrix3_literal(selected["physical_diffusion"])
    return f"""import SciCert.General.PhysicalChartSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificPhysicalChart3Input
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource
open SciCert.General.PhysicalChart SciCert.General.PhysicalChartSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : SciCert.General.PhysicalChart.Declaration3 := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (physicalChart3? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalPhysicalChart3Certificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      physicalChart3? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem jacobian_nonzero : expected.matrix.det ≠ 0 := expected.jacobian_nonzero
theorem source_volume_nonnegative : 0 ≤ expected.sourceVolume := expected.source_volume_nonnegative
theorem diffusion_symmetric : expected.sourceDiffusion.transpose = expected.sourceDiffusion := expected.diffusion_symmetric
theorem inverse_roundtrip (source : Vector3) : expected.chart.inverseMap (expected.chart.map source) = source :=
  expected.chart.inverseMap_map source
theorem change_of_variables :
    expected.chart.physicalVolume expected.sourceVolume = expected.chart.absoluteJacobian * expected.sourceVolume ∧
    expected.chart.signedPhysicalVolume expected.sourceVolume = expected.matrix.det * expected.sourceVolume ∧
    expected.matrix.covectorApply (expected.chart.physicalGradient expected.sourceGradient) = expected.sourceGradient ∧
    expected.chart.absoluteJacobian * (expected.chart.physicalDiffusion expected.sourceDiffusion).bilinear
      (expected.chart.physicalGradient expected.sourceGradient) (expected.chart.physicalGradient expected.sourceGradient) =
    expected.sourceDiffusion.bilinear expected.sourceGradient expected.sourceGradient := expected.change_of_variables
theorem orientation_sign :
    (0 < expected.matrix.det → expected.chart.signedPhysicalVolume expected.sourceVolume = expected.chart.physicalVolume expected.sourceVolume) ∧
    (expected.matrix.det < 0 → expected.chart.signedPhysicalVolume expected.sourceVolume = -expected.chart.physicalVolume expected.sourceVolume) :=
  expected.orientation_sign
theorem determinant_result : expected.matrix.det = {_rational(selected['determinant'])} := by decide +kernel
theorem signed_volume_result : expected.chart.signedPhysicalVolume expected.sourceVolume =
    {_rational(selected['signed_physical_volume'])} := by decide +kernel
theorem unsigned_volume_result : expected.chart.physicalVolume expected.sourceVolume =
    {_rational(selected['physical_volume'])} := by decide +kernel
theorem gradient_result : expected.chart.physicalGradient expected.sourceGradient = {expected_gradient} := by decide +kernel
theorem diffusion_result : expected.chart.physicalDiffusion expected.sourceDiffusion = {expected_diffusion} := by decide +kernel
theorem weak_density_result :
    expected.sourceDiffusion.bilinear expected.sourceGradient expected.sourceGradient =
      {_rational(selected['source_weak_density'])} ∧
    expected.chart.absoluteJacobian * (expected.chart.physicalDiffusion expected.sourceDiffusion).bilinear
      (expected.chart.physicalGradient expected.sourceGradient) (expected.chart.physicalGradient expected.sourceGradient) =
      {_rational(selected['jacobian_times_physical_weak_density'])} := by decide +kernel
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms jacobian_nonzero
#print axioms source_volume_nonnegative
#print axioms diffusion_symmetric
#print axioms inverse_roundtrip
#print axioms change_of_variables
#print axioms orientation_sign
#print axioms determinant_result
#print axioms signed_volume_result
#print axioms unsigned_volume_result
#print axioms gradient_result
#print axioms diffusion_result
#print axioms weak_density_result
end SciCert.ScientificPhysicalChart3Input
"""


def _format_lean_result_matrix(matrix: list[list[Any]]) -> list[list[str]]:
    return [[format_q(entry) for entry in row] for row in matrix]


def render_physical_chart3_negative_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
    *,
    binding: str,
    result: dict[str, Any] | None = None,
) -> str:
    """Render a bounded Lean proof that one selected 3D binding is rejected."""
    require(len(declaration.payload["map"]["matrix"]) == 3, "CHART_DIMENSION")
    expected = _physical_chart3_expected(declaration)
    source_decoder = f"decodeBytes (physicalChart3? {limits.input_integer_bits}) sourceBytes wireLimits"
    request_decoder = (
        f"decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits"
    )
    if binding == "invalid-source":
        name, proposition = "source_rejected", f"{source_decoder} = none"
    elif binding in ("matrix", "source"):
        name, proposition = "source_binding_rejected", f"{source_decoder} ≠ some expected"
    elif binding == "request":
        name, proposition = "request_binding_rejected", f"{request_decoder} ≠ some expectedRequest"
    elif binding == "result":
        selected = _physical_chart3_selected_result(declaration.payload, result)
        name = "result_binding_rejected"
        proposition = f"expected.matrix.det ≠ {_rational(selected['determinant'])}"
    else:
        require(False, "CHART_NEGATIVE_BINDING")
    return f"""import SciCert.General.PhysicalChartSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificPhysicalChart3Negative
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource
open SciCert.General.PhysicalChart SciCert.General.PhysicalChartSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : SciCert.General.PhysicalChart.Declaration3 := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem {name} : {proposition} := by decide +kernel
#print axioms {name}
end SciCert.ScientificPhysicalChart3Negative
"""


def render_physical_chart_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
    *,
    result: dict[str, Any] | None = None,
) -> str:
    """Render the fixed-arity certificate selected by the checked matrix."""
    size = len(declaration.payload["map"]["matrix"])
    require(size in (2, 3), "CHART_DIMENSION")
    if size == 3:
        return _render_physical_chart3_certificate(raw, request_raw, declaration, request, limits, result)
    require(result is None, "CHART_RESULT_DIMENSION")
    return _render_physical_chart2_certificate(raw, request_raw, declaration, request, limits)


def render_domain_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact domain and request bytes."""
    extent = declaration.payload["extent"]
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(declaration.payload['frame'])},"
        f"⟨{_optional_interval(extent.get('x'))},{_optional_interval(extent.get('y'))},"
        f"{_optional_interval(extent.get('z'))}⟩,"
        f"{_optional_interval(declaration.payload['time'] or None)}⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificDomainInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : DomainDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (domain? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalDomainCertificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      domain? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem extent_present : expected.extent.x.isSome || expected.extent.y.isSome || expected.extent.z.isSome = true := by decide +kernel
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms extent_present
end SciCert.ScientificDomainInput
"""


def render_dimension_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact dimension and request bytes."""
    exponents = json.dumps(declaration.payload["exponents"])
    fields = exponents[1:-1]
    return f"""import SciCert.General.ScientificTypeSource
import SciCert.Scientific.Dimensions
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificDimensionInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : DimensionDeclaration := ⟨{_string(declaration.identifier)},{exponents}⟩
def expectedRequest : ChartRequest := {_expected_request(request)}
def canonicalDimension : SciCert.Dimension := ⟨{fields}⟩
theorem source_decode : decodeBytes dimension? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalDimensionCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      dimension? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem seven_exponents : expected.exponents.length = 7 := by decide +kernel
theorem historical_adapter :
    SciCert.Scientific.Dimensions.fromIntegerWire expected.exponents =
      some (SciCert.Scientific.Dimensions.embed canonicalDimension) := by decide +kernel
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms seven_exponents
#print axioms historical_adapter
end SciCert.ScientificDimensionInput
"""


def render_affine_unit_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact affine-unit and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{json.dumps(payload['dimension'])},"
        f"{_rational(payload['scale'])},{_rational(payload['offset'])},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificAffineUnitInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : AffineUnitDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (affineUnit? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalAffineUnitCertificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      affineUnit? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem scale_nonzero : expected.scale ≠ 0 := expected.scale_nonzero
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms scale_nonzero
end SciCert.ScientificAffineUnitInput
"""


def render_frame_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact frame and request bytes."""
    payload = declaration.payload
    transform = payload["transform"]
    parent = "none" if payload["parent"] is None else f"some {_string(payload['parent'])}"
    expected = (
        f"⟨{_string(declaration.identifier)},{payload['dimension']},{parent},"
        f"{_rational_matrix(transform['matrix'])},{_rational_vector(transform['translation'])},"
        "by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificFrameInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : FrameDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (frame? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalFrameCertificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      frame? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem transform_nonsingular : determinant expected.matrix ≠ 0 := expected.nonsingular
theorem root_transform_identity (root : expected.parent = none) :
    expected.matrix = identityFrameMatrix expected.dimension ∧
    expected.translation = List.replicate expected.dimension 0 :=
  expected.root_identity root
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms transform_nonsingular
#print axioms root_transform_identity
end SciCert.ScientificFrameInput
"""


def render_vector_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact vector and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{payload['length']},{json.dumps(payload['unit'])},"
        f"{_string(payload['frame'])},{_string(payload['domain'])},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificVectorInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : VectorDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes vectorDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalVectorCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      vectorDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem length_positive : 0 < expected.length := expected.length_positive
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms length_positive
end SciCert.ScientificVectorInput
"""


def render_tensor_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact tensor and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{payload['rows']},{payload['columns']},{json.dumps(payload['unit'])},"
        f"{_string(payload['row_frame'])},{_string(payload['column_frame'])},"
        f"{_string(payload['row_domain'])},{_string(payload['column_domain'])},"
        "by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificTensorInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : TensorDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes tensorDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalTensorCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      tensorDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem rows_positive : 0 < expected.rows := expected.rows_positive
theorem columns_positive : 0 < expected.columns := expected.columns_positive
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms rows_positive
#print axioms columns_positive
end SciCert.ScientificTensorInput
"""


def render_boundary_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact boundary and request bytes."""
    payload = declaration.payload
    conditions = "[" + ",".join(
        f"⟨{_string(condition['kind'])},{json.dumps(condition['value_unit'])}⟩"
        for condition in payload["conditions"]
    ) + "]"
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['domain'])},{_string_list(payload['regions'])},"
        f"{conditions},by decide +kernel,by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificBoundaryInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : BoundaryDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes boundaryDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalBoundaryCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      boundaryDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem regions_nonempty : expected.regions ≠ [] := expected.regions_nonempty
theorem lengths_equal : expected.conditions.length = expected.regions.length := expected.lengths_equal
theorem regions_nodup : expected.regions.Nodup := expected.regions_nodup
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms regions_nonempty
#print axioms lengths_equal
#print axioms regions_nodup
end SciCert.ScientificBoundaryInput
"""


def render_space_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact space and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{payload['dimension']},{json.dumps(payload['unit'])},"
        f"{_string(payload['frame'])},{_string(payload['domain'])},{_string(payload['boundary'])},"
        f"{payload['extent']},by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificSpaceInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : SpaceDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes spaceDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalSpaceCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      spaceDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem dimension_positive : 0 < expected.dimension := expected.dimension_positive
theorem extent_positive : 0 < expected.extent := expected.extent_positive
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms dimension_positive
#print axioms extent_positive
end SciCert.ScientificSpaceInput
"""


def render_function_space_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact function-space and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['domain'])},{_string(payload['value_type'])},"
        f"{_string(payload['regularity'])},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificFunctionSpaceInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : FunctionSpaceDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes functionSpaceDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalFunctionSpaceCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      functionSpaceDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem regularity_supported : expected.regularity ∈ ["measurable/v1", "continuous/v1", "sobolev-h1/v1", "h-div/v1"] := expected.regularity_supported
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms regularity_supported
end SciCert.ScientificFunctionSpaceInput
"""


def render_norm_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact norm and request bytes."""
    payload = declaration.payload
    weight = "none" if payload["weight"] is None else f"some {_rational(payload['weight'])}"
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['space'])},{_string(payload['kind'])},"
        f"{weight},by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificNormInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : NormDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes (normDeclaration? {limits.input_integer_bits}) sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalNormCertificate sourceBytes requestBytes wireLimits {limits.input_integer_bits} {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      normDeclaration? {limits.input_integer_bits} value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem kind_supported : expected.kind ∈ ["euclidean/v1", "weighted-euclidean/v1", "energy/v1", "l2-squared/v1"] := expected.kind_supported
theorem weight_valid : normWeightValid expected.kind expected.weight := expected.weight_valid
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms kind_supported
#print axioms weight_valid
end SciCert.ScientificNormInput
"""


def render_random_variable_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact random-variable and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['space'])},{_string(payload['law'])},"
        f"{json.dumps(payload['output_unit'])}⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificRandomVariableInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : RandomVariableDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes randomVariableDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalRandomVariableCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      randomVariableDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem output_unit_complete : expected.outputUnit.length = 7 := by decide +kernel
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms output_unit_complete
end SciCert.ScientificRandomVariableInput
"""


def render_law_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact law and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['family'])},"
        f"{_string(payload['parameter_space'])},{_string(payload['sample_space'])}⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificLawInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : LawDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes lawDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalLawCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      lawDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem family_valid : identifierSyntax expected.family = true := by decide +kernel
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms family_valid
end SciCert.ScientificLawInput
"""


def render_constitutive_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact constitutive and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['process'])},{_string(payload['state'])},"
        f"{_string(payload['driving'])},{_string(payload['material'])},{_string(payload['flux'])},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificConstitutiveInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : ConstitutiveDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes constitutiveDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalConstitutiveCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      constitutiveDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem process_supported : expected.process ∈ ["fourier-conduction/v1", "darcy-flow/v1"] := expected.process_supported
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms process_supported
end SciCert.ScientificConstitutiveInput
"""


def render_process_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact process and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['process'])},{_string(payload['state_space'])},"
        f"{_string(payload['flux_space'])},{_string(payload['constitutive'])},{_string(payload['source'])},"
        f"{_string(payload['residual'])},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificProcessInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : ProcessDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes processDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalProcessCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      processDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem process_supported : expected.process ∈ ["steady-conservation/v1"] := expected.process_supported
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms process_supported
end SciCert.ScientificProcessInput
"""


def render_model_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact model and request bytes."""
    payload = declaration.payload
    processes = _string_list(tuple(payload["processes"]))
    context = "[" + ",".join(
        f"⟨{_string(key)},{_string(value)}⟩" for key, value in payload["context"].items()
    ) + "]"
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['space'])},{_string(payload['law'])},"
        f"{_string(payload['boundary'])},{processes},{context},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificModelInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : ModelDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes modelDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalModelCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      modelDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem processes_nodup : expected.processes.Nodup := expected.processes_nodup
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms processes_nodup
end SciCert.ScientificModelInput
"""


def render_target_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact target and request bytes."""
    payload = declaration.payload
    uniqueness = payload["witness"]["uniqueness"]
    uniqueness_lean = "none" if uniqueness is None else f"some {_string(uniqueness)}"
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['model'])},{json.dumps(payload['output_unit'])},"
        f"{_string(payload['mode'])},{_string(payload['witness']['existence'])},{uniqueness_lean},"
        "by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificTargetInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : TargetDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes targetDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalTargetCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      targetDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem mode_supported : expected.mode ∈ ["unique", "set-valued"] := expected.mode_supported
theorem uniqueness_valid : (expected.mode = "unique" ∧ expected.uniqueness ≠ none) ∨
    (expected.mode = "set-valued" ∧ expected.uniqueness = none) := expected.uniqueness_valid
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms mode_supported
#print axioms uniqueness_valid
end SciCert.ScientificTargetInput
"""


def render_qoi_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact QoI and request bytes."""
    payload = declaration.payload
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['model'])},{_string(payload['target'])},"
        f"{_string(payload['functional'])},by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificQoiInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : QoiDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes qoiDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalQoiCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      qoiDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem functional_supported : expected.functional ∈ ["state-integral/v1", "state-l2-squared/v1"] := expected.functional_supported
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms functional_supported
end SciCert.ScientificQoiInput
"""


def render_transport_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact transport and request bytes."""
    payload = declaration.payload
    witness = "[" + ",".join(
        f"⟨{_string(key)},{_string(value)}⟩" for key, value in payload["witness"].items()
    ) + "]"
    expected = (
        f"⟨{_string(declaration.identifier)},{_string(payload['source'])},"
        f"{_string(payload['destination'])},{witness}⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificTransportInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : TransportDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes transportDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalTransportCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      transportDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem witness_nonempty : expected.witness ≠ [] := by decide +kernel
theorem witness_nodup : (expected.witness.map Prod.fst).Nodup := by decide +kernel
theorem witness_supported : expected.witness.all (fun entry =>
    entry.1 ∈ ["dimension", "frame", "domain", "law", "boundary"]) = true := by decide +kernel
theorem dimension_valid : expected.witness.all (fun entry =>
    entry.1 != "dimension" || entry.2 == "equal") = true := by decide +kernel
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms witness_nonempty
#print axioms witness_nodup
#print axioms witness_supported
#print axioms dimension_valid
end SciCert.ScientificTransportInput
"""


def render_world_certificate(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    limits,
) -> str:
    """Render verifier-owned Lean from exact world and request bytes."""
    payload = declaration.payload
    assumptions = _string_list(tuple(payload["assumptions"]))
    expected = (
        f"⟨{_string(declaration.identifier)},{assumptions},{_string(payload['nonempty_witness'])},"
        f"{_string(payload['authority'])},by decide +kernel,by decide +kernel,by decide +kernel⟩"
    )
    return f"""import SciCert.General.ScientificTypeSource
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificWorldInput
open SciCert.Wire SciCert.Wire.Fields SciCert.General.ScientificTypeSource

def sourceBytes : List UInt8 := {byte_source(raw)}
def requestBytes : List UInt8 := {byte_source(request_raw)}
def wireLimits : Limits := ⟨{limits.bytes},{limits.depth},{limits.nodes},{limits.string_chars}⟩
def expected : WorldDeclaration := {expected}
def expectedRequest : ChartRequest := {_expected_request(request)}
theorem source_decode : decodeBytes worldDeclaration? sourceBytes wireLimits = some expected := by decide +kernel
theorem request_decode : decodeBytes ({_request_decoder(declaration)}) requestBytes wireLimits = some expectedRequest := by decide +kernel
def certificate : OriginalWorldCertificate sourceBytes requestBytes wireLimits {_string(declaration.source_digest)} expected expectedRequest := ⟨source_decode,request_decode⟩
theorem original_meaning :
    (∃ value, Grammar.ByteDocument sourceBytes value ∧ Grammar.Admissible wireLimits sourceBytes value ∧
      worldDeclaration? value = some expected) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible wireLimits requestBytes value ∧
      {_request_decoder(declaration)} value = some expectedRequest) := certificate.source_meaning
theorem assumptions_nonempty : expected.assumptions ≠ [] := expected.assumptions_nonempty
theorem assumptions_nodup : expected.assumptions.Nodup := expected.assumptions_nodup
theorem authority_supported : expected.authority ∈ ["mathematical", "empirical", "review", "operational"] :=
  expected.authority_supported
#print axioms source_decode
#print axioms request_decode
#print axioms original_meaning
#print axioms assumptions_nonempty
#print axioms assumptions_nodup
#print axioms authority_supported
end SciCert.ScientificWorldInput
"""


def _replay_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None,
    budget: Budget | None,
    *,
    kind: str,
    kind_error: str,
    renderer,
    method_audits: list[str],
    input_audits: list[str],
    modules: list[str] | None = None,
) -> dict[str, Any]:
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    budget = budget or Budget()
    budget.tick()
    original = decode_declaration(raw, limits=budget.limits)
    require(original == declaration, "SOURCE_IDENTITY")
    decoded_request = decode_request(request_raw, source_digest=original.source_digest, limits=budget.limits)
    require(decoded_request == request, "REQUEST_IDENTITY")
    declaration, request = original, decoded_request
    require(declaration.kind == kind, kind_error)
    validate_declaration_request(declaration, request)
    generated = renderer(raw, request_raw, declaration, request, budget.limits)
    with tempfile.TemporaryDirectory(prefix="scicert-scientific-type-") as directory:
        source_path = Path(directory) / "Certificate.lean" if proof_source is None else proof_source
        evidence = check_owned_source(
            installation, MODULES if modules is None else modules,
            method_audits, input_audits, generated, source_path, budget,
            helpers=[Path(__file__), PACKAGE / "core/scientific_types.py", PACKAGE / "core/source_correspondence.py"],
        )
    axioms = sorted({
        axiom
        for audits in (evidence["method_audits"], evidence["input_audits"])
        for audit in audits.values()
        for axiom in audit["axioms"]
    })
    receipt = {
        "format": "scicert-kernel-source-receipt/0.1",
        "backend": "owned-lean-kernel/v1",
        "source": declaration.source_digest,
        "request": request.request_digest,
        "conclusion": conclusion_identity(declaration, request),
        "accepted": evidence["accepted"],
        "axioms": axioms,
        "environment": installation.proof_environment.identity,
    }
    correspondence: Correspondence = bind_correspondence(declaration, request, receipt, limits=budget.limits)
    evidence["declaration_binding"] = {
        "source": declaration.source_digest,
        "request": request.request_digest,
        "conclusion": correspondence.conclusion_digest,
    }
    return {"correspondence": correspondence.receipt(), "kernel_evidence": evidence}


def replay_chart_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a chart and its request in Lean, then bind their exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="chart", kind_error="CHART_REQUIRED", renderer=render_chart_certificate,
        method_audits=METHOD_AUDITS, input_audits=INPUT_AUDITS,
    )


def replay_physical_chart_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode and replay bounded 2D/3D affine change of variables exactly."""
    three_dimensional = len(declaration.payload["map"]["matrix"]) == 3
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="physical-chart", kind_error="PHYSICAL_CHART_REQUIRED",
        renderer=render_physical_chart_certificate,
        method_audits=(PHYSICAL_CHART3_METHOD_AUDITS if three_dimensional
                       else PHYSICAL_CHART_METHOD_AUDITS),
        input_audits=(PHYSICAL_CHART3_INPUT_AUDITS if three_dimensional
                      else PHYSICAL_CHART_INPUT_AUDITS),
        modules=PHYSICAL_CHART_MODULES,
    )


def replay_domain_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a domain and its request in Lean, then bind their exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="domain", kind_error="DOMAIN_REQUIRED", renderer=render_domain_certificate,
        method_audits=DOMAIN_METHOD_AUDITS, input_audits=DOMAIN_INPUT_AUDITS,
    )



def replay_dimension_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a dimension and its request in Lean, then bind their exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="dimension", kind_error="DIMENSION_REQUIRED", renderer=render_dimension_certificate,
        method_audits=DIMENSION_METHOD_AUDITS, input_audits=DIMENSION_INPUT_AUDITS,
        modules=DIMENSION_MODULES,
    )



def replay_affine_unit_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode an affine unit and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="affine-unit", kind_error="AFFINE_UNIT_REQUIRED", renderer=render_affine_unit_certificate,
        method_audits=AFFINE_UNIT_METHOD_AUDITS, input_audits=AFFINE_UNIT_INPUT_AUDITS,
    )



def replay_frame_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a coordinate frame and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="frame", kind_error="FRAME_REQUIRED", renderer=render_frame_certificate,
        method_audits=FRAME_METHOD_AUDITS, input_audits=FRAME_INPUT_AUDITS,
    )



def replay_vector_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a vector declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="vector", kind_error="VECTOR_REQUIRED", renderer=render_vector_certificate,
        method_audits=VECTOR_METHOD_AUDITS, input_audits=VECTOR_INPUT_AUDITS,
    )


def replay_tensor_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a tensor declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="tensor", kind_error="TENSOR_REQUIRED", renderer=render_tensor_certificate,
        method_audits=TENSOR_METHOD_AUDITS, input_audits=TENSOR_INPUT_AUDITS,
    )


def replay_boundary_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a boundary declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="boundary", kind_error="BOUNDARY_REQUIRED", renderer=render_boundary_certificate,
        method_audits=BOUNDARY_METHOD_AUDITS, input_audits=BOUNDARY_INPUT_AUDITS,
    )


def replay_space_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a space declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="space", kind_error="SPACE_REQUIRED", renderer=render_space_certificate,
        method_audits=SPACE_METHOD_AUDITS, input_audits=SPACE_INPUT_AUDITS,
    )


def replay_function_space_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a function-space declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="function-space", kind_error="FUNCTION_SPACE_REQUIRED", renderer=render_function_space_certificate,
        method_audits=FUNCTION_SPACE_METHOD_AUDITS, input_audits=FUNCTION_SPACE_INPUT_AUDITS,
    )


def replay_norm_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a norm declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="norm", kind_error="NORM_REQUIRED", renderer=render_norm_certificate,
        method_audits=NORM_METHOD_AUDITS, input_audits=NORM_INPUT_AUDITS,
    )


def replay_random_variable_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a random-variable declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="random-variable", kind_error="RANDOM_VARIABLE_REQUIRED", renderer=render_random_variable_certificate,
        method_audits=RANDOM_VARIABLE_METHOD_AUDITS, input_audits=RANDOM_VARIABLE_INPUT_AUDITS,
    )


def replay_law_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a law declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="law", kind_error="LAW_REQUIRED", renderer=render_law_certificate,
        method_audits=LAW_METHOD_AUDITS, input_audits=LAW_INPUT_AUDITS,
    )


def replay_constitutive_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a constitutive declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="constitutive", kind_error="CONSTITUTIVE_REQUIRED", renderer=render_constitutive_certificate,
        method_audits=CONSTITUTIVE_METHOD_AUDITS, input_audits=CONSTITUTIVE_INPUT_AUDITS,
    )


def replay_process_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a process declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="process", kind_error="PROCESS_REQUIRED", renderer=render_process_certificate,
        method_audits=PROCESS_METHOD_AUDITS, input_audits=PROCESS_INPUT_AUDITS,
    )


def replay_model_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a model declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="model", kind_error="MODEL_REQUIRED", renderer=render_model_certificate,
        method_audits=MODEL_METHOD_AUDITS, input_audits=MODEL_INPUT_AUDITS,
    )


def replay_target_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a target declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="target", kind_error="TARGET_REQUIRED", renderer=render_target_certificate,
        method_audits=TARGET_METHOD_AUDITS, input_audits=TARGET_INPUT_AUDITS,
    )


def replay_qoi_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a QoI declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="qoi", kind_error="QOI_REQUIRED", renderer=render_qoi_certificate,
        method_audits=QOI_METHOD_AUDITS, input_audits=QOI_INPUT_AUDITS,
    )


def replay_transport_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a transport declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="transport", kind_error="TRANSPORT_REQUIRED", renderer=render_transport_certificate,
        method_audits=TRANSPORT_METHOD_AUDITS, input_audits=TRANSPORT_INPUT_AUDITS,
    )


def replay_world_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Decode a world declaration and its request in Lean, then bind exact bytes."""
    return _replay_declaration(
        raw, request_raw, declaration, request, installation, proof_source, budget,
        kind="world", kind_error="WORLD_REQUIRED", renderer=render_world_certificate,
        method_audits=WORLD_METHOD_AUDITS, input_audits=WORLD_INPUT_AUDITS,
    )


_REPLAY_BY_KIND = {
    "chart": replay_chart_declaration,
    "physical-chart": replay_physical_chart_declaration,
    "domain": replay_domain_declaration,
    "dimension": replay_dimension_declaration,
    "affine-unit": replay_affine_unit_declaration,
    "frame": replay_frame_declaration,
    "vector": replay_vector_declaration,
    "tensor": replay_tensor_declaration,
    "boundary": replay_boundary_declaration,
    "space": replay_space_declaration,
    "function-space": replay_function_space_declaration,
    "norm": replay_norm_declaration,
    "random-variable": replay_random_variable_declaration,
    "law": replay_law_declaration,
    "constitutive": replay_constitutive_declaration,
    "process": replay_process_declaration,
    "model": replay_model_declaration,
    "target": replay_target_declaration,
    "qoi": replay_qoi_declaration,
    "transport": replay_transport_declaration,
    "world": replay_world_declaration,
}


def declaration_replay_kinds() -> frozenset[str]:
    """Return the declaration kinds with actual per-input native dispatch."""
    return frozenset(_REPLAY_BY_KIND)


def replay_declaration(
    raw: bytes,
    request_raw: bytes,
    declaration: Declaration,
    request: SourceRequest,
    installation: LeanInstallation,
    proof_source: str | Path | None = None,
    *,
    budget: Budget | None = None,
) -> dict[str, Any]:
    """Dispatch only to an implemented kind-specific original-byte Lean replay."""
    require(declaration.kind in _REPLAY_BY_KIND, "UNSUPPORTED_DECLARATION_REPLAY",
            declaration.kind)
    return _REPLAY_BY_KIND[declaration.kind](
        raw, request_raw, declaration, request, installation, proof_source, budget=budget,
    )
