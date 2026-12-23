"""Kernel proofs for source-bound polynomial physical models."""
from fractions import Fraction
import re
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.owned_kernel import check_owned_source

from scicert.numerics.rational import rational

from . import physical_field_native as fields
from .physical_source import _quantity
from .scientific import bind_source


MODULE = "SciCert.Language.V1.PhysicalPolynomial"
METHODS = [MODULE + "." + name for name in ("balance", "failsAt")]
THEOREMS = ["SciCertHydro." + name for name in ("linearInitial", "linearInterval", "adverseConservation", "interiorViolation")]
SOURCE_ID = "sha256:b12423cb5cfb46c54ab47c1faa24c402cc2a468155f4df27177c8c51661199b4"


def _polynomial(entries):
    terms = []
    for power, entry in enumerate(entries):
        q = _quantity(entry).value
        if q:
            terms.append(f"(C (({q.numerator} : ℝ) / {q.denominator}) * X ^ {power})")
    return " + ".join(terms) or "0"


def render_hydrology_proof(source, request, linear, adverse):
    """Emit trusted Lean syntax from numeric coefficients for a fixed source model.

    The exact source pin specializes the proof to the two store equations,
    exchange of 2, total of 12, and initial states of 10 and 2. Changing the
    model requires a new proof profile. Candidate strings never become code.
    """
    require(type(source) is bytes and raw_digest(source) == SOURCE_ID, "HYDRO_NATIVE_MODEL")
    binding = bind_source(source).binding("water_stores")
    definitions, receipts = [], []
    for name, raw in (("linear", linear), ("adverse", adverse)):
        require(type(raw) is bytes and len(raw) <= 65536, "HYDRO_NATIVE_CANDIDATE")
        receipt = binding.verify(attachments={raw_digest(raw): raw}, request=request)
        require(type(receipt.get("candidate_satisfies_equations_on_interval")) is bool and
                receipt["candidate_satisfies_equations_on_interval"] == (name == "linear"),
                "HYDRO_NATIVE_EXPECTED_FINDING")
        packet = decode(raw)
        for field, suffix in (("surface", "Surface"), ("groundwater", "Groundwater")):
            definitions.append(f"noncomputable def {name}{suffix} : Polynomial ℝ := " + _polynomial(packet["states"][field]))
        receipts.append(receipt)
    header = f"import {MODULE}\nnamespace SciCertHydro\nopen Polynomial\n"
    text = header + "\n".join(definitions) + """

theorem linearInitial : linearSurface.eval 0 = 10 ∧ linearGroundwater.eval 0 = 2 := by
  norm_num [linearSurface, linearGroundwater]

theorem linearInterval (t : ℝ) (_t_domain : t ∈ Set.Icc 0 2) :
    HasDerivAt (fun x => linearSurface.eval x) (-2) t ∧
    HasDerivAt (fun x => linearGroundwater.eval x) 2 t ∧
    linearSurface.eval t + linearGroundwater.eval t = 12 := by
  apply SciCert.Language.V1.PhysicalPolynomial.balance linearSurface linearGroundwater (2 : ℝ) 12 (t := t)
  · norm_num [linearSurface, derivative_mul]
  · norm_num [linearGroundwater, derivative_mul]
  · simp [linearSurface, linearGroundwater]
    ring_nf
    rw [← map_add]
    norm_num

theorem adverseConservation (t : ℝ) : adverseSurface.eval t + adverseGroundwater.eval t = 12 := by
  simp [adverseSurface, adverseGroundwater] <;> ring

theorem interiorViolation :
    (1/2 : ℝ) ∈ Set.Icc 0 2 ∧
    deriv (fun t => adverseSurface.eval t) (1/2) - (-2) = -3/16 ∧
    ¬ HasDerivAt (fun t => adverseSurface.eval t) (-2) (1/2) := by
  have h : adverseSurface.derivative.eval (1/2 : ℝ) = -35/16 := by
    norm_num [adverseSurface, derivative_mul, derivative_pow]
  refine ⟨by constructor <;> norm_num, ?_, ?_⟩
  · rw [(adverseSurface.hasDerivAt _).deriv, h]
    norm_num
  · apply SciCert.Language.V1.PhysicalPolynomial.failsAt
    rw [h]
    norm_num

#print axioms linearInitial
#print axioms linearInterval
#print axioms adverseConservation
#print axioms interiorViolation
end SciCertHydro
"""
    return text, receipts


def check_hydrology_proof(source, request, linear, adverse, *, installation, proof_path):
    """Compile the owned method, compile this input instance, and audit named theorem axioms."""
    generated, host = render_hydrology_proof(source, request, linear, adverse)
    native = check_owned_source(
        installation, [*fields.WIRE, fields.MODULE, MODULE], METHODS, THEOREMS, generated, proof_path,
        Budget(Limits(seconds=360)), helpers=[Path(__file__), Path(__file__).with_name("physical_source.py"),
                                               Path(__file__).with_name("physical_polynomial.py")],
    )
    return {
        "format": "scicert-native-two-water-stores/1",
        "source_sha256": SOURCE_ID, "request_sha256": raw_digest(request),
        "linear_sha256": raw_digest(linear), "adverse_sha256": raw_digest(adverse),
        "host_findings": [r["status"] for r in host], "native": native,
        "kernel_checked": True, "candidate_coefficients_translated_by_host": True,
        "source_lowering_verified": False, "scientific_qualification_established": False,
    }


HEAT = MODULE + ".Heat"
HEAT_METHODS = [*fields.METHODS, HEAT + ".original_source", HEAT + ".residual_semantics"]
HEAT_INPUTS = ["SciCertPolynomial." + name for name in (
    "source_bytes", "request_bytes", "candidate_bytes", "pde_residual", "initial_residual",
    "neumann_residual", "dirichlet_residual", "conclusion")]
_DIFFUSIVITY = re.compile(rb'(parameter D: Quantity<"m\^2/s"> = )([1-9][0-9]{0,2})( \[m\^2/s\];)')


def render_physical_field_proof(source: bytes, request: bytes, candidate: bytes):
    """Produce a kernel instance for the heat template with a declared SI diffusivity."""
    require(type(source) is bytes and 0 < len(source) <= 4096, "NATIVE_HEAT_SOURCE")
    found = _DIFFUSIVITY.search(source)
    require(found is not None, "NATIVE_HEAT_SOURCE")
    start, end = found.span(2)
    require(raw_digest(source[:start] + b"1" + source[end:]) == fields.SOURCE_ID, "NATIVE_HEAT_SOURCE")
    diffusivity = int(found[2])
    require(type(request) is bytes and 0 < len(request) <= 1536 and
            type(candidate) is bytes and 0 < len(candidate) <= 4096, "NATIVE_HEAT_INPUT")
    evidence = bind_source(source).binding("thermal").verify(
        request=request, attachments={raw_digest(candidate): candidate})
    checks = evidence.get("checks", [])
    require([item["name"] for item in checks] == ["diffusion", "initial_u", "left", "upper"],
            "NATIVE_HEAT_MODEL")
    rows = decode(candidate)["states"]["u"]
    require(len(rows) <= 32, "NATIVE_HEAT_PROFILE")
    coefficients = []
    for row in rows:
        unit = row["coefficient"]["unit"]
        require(sum(row["powers"]) <= 8 and unit in fields.UNITS, "NATIVE_HEAT_PROFILE")
        rational(row["coefficient"]["value"], 128)
        coefficients.append((row["powers"], _quantity(row["coefficient"]).value))
    polys = [fields._terms([(term["powers"], Fraction(term["value"]))
              for term in check["residual_coefficients"]]) for check in checks]
    generated = f"""import {MODULE}
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace SciCertPolynomial
open SciCert.Language.V1.PhysicalField SciCert.Wire.Fields
abbrev HeatSource := {HEAT}.sourceFor
def limits : SciCert.Wire.Limits := ⟨4096,32,1024,256⟩
def d : Nat := {diffusivity}
def id : String := "{raw_digest(source)}"
def source : List UInt8 := {fields._literal(source)}
def request : List UInt8 := {fields._literal(request)}
def candidate : List UInt8 := {fields._literal(candidate)}
def p : List Term := {fields._terms(coefficients)}
def heat : List Term := {polys[0]}
def initial : List Term := {polys[1]}
def left : List Term := {polys[2]}
def upper : List Term := {polys[3]}
theorem source_bytes : 0 < d ∧ d < 1000 ∧ HeatSource d = source := by decide +kernel
theorem request_bytes : decodeBytes ({HEAT}.forSource id decodeRequest) request limits = some () := by decide +kernel
theorem candidate_bytes : decodeBytes ({HEAT}.forSource id decodeField) candidate limits = some p := by decide +kernel
"""
    algebra = "norm_num [d, p, heat, initial, left, upper, eval, mon, dx, dy, dt] <;> ring"
    generated += f"""
theorem pde_residual (x y t : ℝ) :
    {HEAT}.residual d p x y t = eval heat x y t := by
  rw [{HEAT}.residual_semantics]
  {algebra}
theorem initial_residual (x y : ℝ) :
    eval p x y 5 - (x^2+y^2) = eval initial x y 5 := by
  {algebra}
theorem neumann_residual (y t : ℝ) :
    deriv (fun x => eval p x y t) 1 - 2 = eval left 1 y t := by
  rw [(eval_dx _ _ _ _).deriv]
  {algebra}
theorem dirichlet_residual (x t : ℝ) :
    eval p x 1 t - (x^2+1+4*(d:ℝ)*(t-5)) = eval upper x 1 t := by
  {algebra}
theorem conclusion : HeatSource d = source ∧
    decodeBytes ({HEAT}.forSource id decodeRequest) request limits = some () ∧
    ∃ field, decodeBytes ({HEAT}.forSource id decodeField) candidate limits = some field ∧
        {HEAT}.Correct d field := by
  refine ⟨source_bytes.2.2, request_bytes, p, candidate_bytes, ?_, ?_, ?_, ?_⟩
  · intro x _ y _ t _
    rw [pde_residual]
    {algebra}
  · intro x _ y _
    apply sub_eq_zero.mp
    rw [initial_residual]
    {algebra}
  · intro y _ t _
    apply sub_eq_zero.mp
    rw [neumann_residual]
    {algebra}
  · intro x _ t _
    apply sub_eq_zero.mp
    rw [dirichlet_residual]
    {algebra}
"""
    generated += "".join("#print axioms " + name + "\n" for name in HEAT_INPUTS)
    return generated + "end SciCertPolynomial\n", evidence, diffusivity


def check_physical_field(source: bytes, request: bytes, candidate: bytes, *, installation, proof_path, budget=None):
    """Kernel-check a polynomial heat field with a source-selected SI diffusivity."""
    generated, host, diffusivity = render_physical_field_proof(source, request, candidate)
    proof = check_owned_source(
        installation, [*fields.WIRE, fields.MODULE, MODULE], HEAT_METHODS, HEAT_INPUTS, generated,
        proof_path, budget or Budget(Limits(seconds=360)),
        helpers=[Path(__file__), Path(fields.__file__), Path(__file__).with_name("physical_polynomial.py"),
                 Path(__file__).with_name("physical_source.py"), Path(__file__).with_name("physical_models.py")],
    )
    return {
        "format": "scicert-native-physical-polynomial-field/1", "kernel_checked": True,
        "theorem": HEAT_INPUTS[-1], "source_sha256": raw_digest(source), "request_sha256": raw_digest(request),
        "candidate_sha256": raw_digest(candidate), "diffusivity": {"value": f"{diffusivity}/1", "unit": "m^2/s"},
        "source_binding": "exact template bytes with positive integer SI diffusivity",
        "source_lowering_verified": False, "uniqueness_established": False, "physical_qualification_established": False,
        "host_checks": host["checks"], "native": proof,
    }
