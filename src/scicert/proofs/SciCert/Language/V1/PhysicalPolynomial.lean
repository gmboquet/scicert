import SciCert.Language.V1.PhysicalField
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! Real-time consequences of exact polynomial balance equations. SI dimensions
and source-to-polynomial translation are checked by the host adapter. -/
namespace SciCert.Language.V1.PhysicalPolynomial

open Polynomial

theorem balance (surface groundwater : Polynomial ℝ) (exchange total : ℝ)
    (hs : surface.derivative = C (-exchange))
    (hg : groundwater.derivative = C exchange)
    (hc : surface + groundwater = C total) (t : ℝ) :
    HasDerivAt (fun x => surface.eval x) (-exchange) t ∧
    HasDerivAt (fun x => groundwater.eval x) exchange t ∧
    surface.eval t + groundwater.eval t = total := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [hs] using surface.hasDerivAt t
  · simpa [hg] using groundwater.hasDerivAt t
  · simpa using congrArg (fun p : Polynomial ℝ => p.eval t) hc

theorem failsAt (surface : Polynomial ℝ) (exchange t : ℝ)
    (different : surface.derivative.eval t ≠ -exchange) :
    ¬ HasDerivAt (fun x => surface.eval x) (-exchange) t := by
  intro claimed
  exact different ((surface.hasDerivAt t).unique claimed)

#print axioms balance
#print axioms failsAt
end SciCert.Language.V1.PhysicalPolynomial

namespace SciCert.Language.V1.PhysicalPolynomial.Heat
open SciCert.Wire SciCert.Wire.Fields SciCert.Language.V1.PhysicalField Set

/-- Source family for the positive integer SI diffusivity profile. The remaining
    source bytes, including the equations, boundary data, and units, are fixed. -/
private def digit (n : Nat) : UInt8 := (48 + n % 10).toUInt8

private def digits (d : Nat) : List UInt8 :=
  if d < 10 then [digit d]
  else if d < 100 then [digit (d/10), digit d]
  else [digit (d/100), digit (d/10), digit d]

def sourceFor (d : Nat) : List UInt8 :=
  "language \"1.0\";\nmodule verification.cartesian version \"1\";\nlet result = \"exact polynomial heat field\";\nmodel thermal {\n    domain = {y: {start: 0 [m], end: 1 [m]}, t: {start: 5 [s], end: 7 [s]},\n              x: {start: 100 [cm], end: 300 [cm]}};\n    state u: Quantity<\"m^2\">;\n    parameter D: Quantity<\"m^2/s\"> = ".toUTF8.data.toList ++
  digits d ++
  " [m^2/s];\n    equation diffusion = dt(u) == D * (partial(u, x, 2) + partial(u, y, 2));\n    initial = {u: x^2 + y^2};\n    boundaries = {\n        left: {at: {x: 1 [m]}, residual: partial(u, x) - 2 [m]},\n        upper: {at: {y: 1 [m]}, residual: u - x^2 - 1 [m^2] - 4 * D * (t - 5 [s])}\n    };\n}\n".toUTF8.data.toList

theorem original_source : sourceFor 1 = originalSource.toUTF8.data.toList := by decide +kernel

/-- Reuse the existing strict dimensioned field/request decoders. Only the
    independently checked source reference varies in this family. -/
def forSource {α : Type} (id : String) (decode : Value → Option α) : Value → Option α
  | .object fields => do
    literal? id (← field? fields "model_source_sha256")
    decode (.object (fields.map fun e =>
      if e.1 == "model_source_sha256" then (e.1, .string sourceId) else e))
  | _ => none

noncomputable def residual (d : ℝ) (p : List Term) (x y t : ℝ) : ℝ :=
  deriv (fun z => eval p x y z) t - d * (
    deriv (fun z => deriv (fun w => eval p w y t) z) x +
    deriv (fun z => deriv (fun w => eval p x w t) z) y)

theorem residual_semantics (d : ℝ) (p : List Term) (x y t : ℝ) :
    residual d p x y t = eval (p.map dt) x y t -
      d * (eval ((p.map dx).map dx) x y t + eval ((p.map dy).map dy) x y t) := by
  simp only [residual, (eval_dt _ _ _ _).deriv, (eval_dx _ _ _ _).deriv,
    (eval_dy _ _ _ _).deriv]

def Correct (d : ℝ) (p : List Term) : Prop :=
  (∀ x ∈ Icc (1:ℝ) 3, ∀ y ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (5:ℝ) 7, residual d p x y t = 0) ∧
  (∀ x ∈ Icc (1:ℝ) 3, ∀ y ∈ Icc (0:ℝ) 1, eval p x y 5 = x^2 + y^2) ∧
  (∀ y ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (5:ℝ) 7, deriv (fun x => eval p x y t) 1 = 2) ∧
  (∀ x ∈ Icc (1:ℝ) 3, ∀ t ∈ Icc (5:ℝ) 7, eval p x 1 t = x^2 + 1 + 4*d*(t-5))

#print axioms original_source
#print axioms residual_semantics
end SciCert.Language.V1.PhysicalPolynomial.Heat
