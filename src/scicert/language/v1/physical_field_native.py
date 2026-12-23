"""Pinned-source heat equation specialization with kernel-decoded request and field bytes.

The theorem is reusable over sparse heat-field candidates. The owned Lean module
declares the denotation of one literal source. General SciCert source lowering
and scientific model selection are outside the native proof.
"""
from fractions import Fraction
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.core.owned_kernel import check_owned_source
from scicert.numerics.rational import rational

from .physical_source import _quantity
from .scientific import bind_source


MODULE = "SciCert.Language.V1.PhysicalField"
SOURCE_ID = "sha256:2e10bc1fbd16e77265e918f50192ad08ca4bd3248c168e0920783f16b934ee4e"
WIRE = ["SciCert.Wire." + n for n in ("StrictJson", "FormalGrammar", "GrammarLemmas",
        "ParserSoundness", "RecursiveSoundness", "ResourceSoundness", "RationalText", "Fields")]
METHODS = ["SciCert.Wire.Grammar.decoder_sound", "SciCert.Wire.Fields.decodeBytes_sound"] + [
    MODULE + "." + name for name in ("eval_dx", "eval_dy", "eval_dt", "residual_semantics", "sound")]
INPUTS = ["SciCertHeat." + name for name in (
    "source_literal", "request_bytes", "field_bytes", "residual_coefficients", "initial_coefficients",
    "left_coefficients", "upper_coefficients", "conclusion")]
UNITS = {"m^2", "m", "cm", "1", "m^2/s", "1/m", "1/m^2"}


def _terms(rows):
    return "[" + ", ".join(
        f"⟨{i},{j},{k},(({q.numerator}:ℚ)/{q.denominator})⟩" for (i,j,k),q in rows
    ) + "]"


def _literal(raw):
    return "[" + ",".join(map(str, raw)) + "]"


def render_heat_field_proof(source, request, candidate):
    """Return the numeric proof instance and the independent general-algebra findings."""
    require(type(source) is bytes and raw_digest(source) == SOURCE_ID, "NATIVE_HEAT_SOURCE")
    require(type(request) is bytes and 0 < len(request) <= 1536 and type(candidate) is bytes and
            0 < len(candidate) <= 4096, "NATIVE_HEAT_INPUT")
    binding = bind_source(source).binding("thermal")
    host = binding.verify(attachments={raw_digest(candidate):candidate}, request=request)
    require("candidate_satisfies_equations_on_box" in host, "NATIVE_HEAT_REQUEST")
    rows = decode(candidate)["states"]["u"]
    require(len(rows) <= 32, "NATIVE_HEAT_PROFILE")
    for row in rows:
        require(sum(row["powers"]) <= 8 and row["coefficient"]["unit"] in UNITS, "NATIVE_HEAT_PROFILE")
        rational(row["coefficient"]["value"], 128)
    supplied = _terms([(row["powers"], _quantity(row["coefficient"]).value) for row in rows])
    residuals = [_terms([(term["powers"], Fraction(term["value"])) for term in check["residual_coefficients"]])
                 for check in host["checks"]]
    require([check["name"] for check in host["checks"]] == ["diffusion", "initial_u", "left", "upper"],
            "NATIVE_HEAT_MODEL")
    # The original source is compared with the owned Lean source literal. Raw JSON
    # is decoded by the existing Lean grammar; only integers and rationals become
    # generated terms. All four coefficient formulas are independently reproved.
    head = f"""import {MODULE}
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
namespace SciCertHeat
open SciCert.Language.V1.PhysicalField SciCert.Wire.Fields Set
def limits : SciCert.Wire.Limits := ⟨4096,32,1024,256⟩
def source : List UInt8 := {_literal(source)}
def request : List UInt8 := {_literal(request)}
def candidate : List UInt8 := {_literal(candidate)}
def p : List Term := {supplied}
def heat : List Term := {residuals[0]}
def initial : List Term := {residuals[1]}
def left : List Term := {residuals[2]}
def upper : List Term := {residuals[3]}
theorem source_literal : originalSource.toUTF8.data.toList = source := by decide +kernel
theorem request_bytes : decodeBytes decodeRequest request limits = some () := by decide +kernel
theorem field_bytes : decodeBytes decodeField candidate limits = some p := by decide +kernel
"""
    tactic = "norm_num [p, heat, initial, left, upper, heatResidual, eval, mon, dx, dy, dt] <;> ring"
    body = f"""
theorem residual_coefficients (x y t : ℝ) :
    differentialResidual p x y t = eval heat x y t := by
  rw [residual_semantics]
  {tactic}
theorem initial_coefficients (x y : ℝ) :
    eval p x y 5 - (x^2+y^2) = eval initial x y 5 := by
  {tactic}
theorem left_coefficients (y t : ℝ) :
    deriv (fun x => eval p x y t) 1 - 2 = eval left 1 y t := by
  rw [(eval_dx _ _ _ _).deriv]
  {tactic}
theorem upper_coefficients (x t : ℝ) :
    eval p x 1 t - (x^2+1+4*(t-5)) = eval upper x 1 t := by
  {tactic}
theorem conclusion : originalSource.toUTF8.data.toList = source ∧
    decodeBytes decodeRequest request limits = some () ∧
    ∃ field, decodeBytes decodeField candidate limits = some field ∧ Correct field := by
  refine ⟨source_literal, request_bytes, p, field_bytes, sound p ?_ ?_ ?_ ?_⟩
  · intro x y t
    rw [← residual_semantics, residual_coefficients]
    {tactic}
  · intro x y
    apply sub_eq_zero.mp
    rw [initial_coefficients]
    {tactic}
  · intro y t
    apply sub_eq_zero.mp
    rw [← (eval_dx _ _ _ _).deriv, left_coefficients]
    {tactic}
  · intro x t
    apply sub_eq_zero.mp
    rw [upper_coefficients]
    {tactic}
"""
    return head + body + "".join("#print axioms " + n + "\n" for n in INPUTS) + "end SciCertHeat\n", host


def check_heat_field(source: bytes, request: bytes, candidate: bytes, *, installation, proof_path, budget=None):
    """Freshly kernel-check the submitted heat field, or raise a typed rejection."""
    instance, host = render_heat_field_proof(source, request, candidate)
    evidence = check_owned_source(
        installation, [*WIRE, MODULE], METHODS, INPUTS, instance, proof_path, budget or Budget(Limits(seconds=360)),
        helpers=[Path(__file__), Path(__file__).with_name("physical_source.py"),
                 Path(__file__).with_name("physical_models.py"), Path(__file__).with_name("physical_polynomial.py")])
    return {"format":"scicert-native-polynomial-heat-field/1", "kernel_checked":True,
            "source_sha256":raw_digest(source), "request_sha256":raw_digest(request), "candidate_sha256":raw_digest(candidate),
            "theorem":"SciCertHeat.conclusion", "field_identity":"two-dimensional heat equation on the requested box",
            "source_binding":"literal source equality to owned mathematical interpretation",
            "source_lowering_verified": False, "physical_qualification_established":False, "native":evidence,
            "host_checks":host["checks"]}
