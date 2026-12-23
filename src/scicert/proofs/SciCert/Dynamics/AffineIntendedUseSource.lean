import SciCert.Statistics.AffineProjection
import SciCert.Wire.Fields

/-! Read the original affine models and observable and establish their scoped
numeric relationship on one closed box. Physical interpretation is external. -/
namespace SciCert.Dynamics.AffineIntendedUseSource

open SciCert.Statistics.AffineFeasibility
open SciCert.Statistics.AffineProjection
open SciCert.Wire SciCert.Wire.Fields
open scoped BigOperators

structure Form where
  offset : ℚ
  coefficients : List ℚ
  deriving DecidableEq

structure Projection where
  bounds : List (ℚ × ℚ)
  reduced : Form
  target : Form
  reference : Form
  cap : ℚ
  deriving DecidableEq

private def wireLimits : Limits := ⟨250000, 20, 20000, 512⟩
private def qs := array? (rational? 256)

private def form? (v : Value) : Option Form := do
  let fields ← object? ["offset", "coefficients"] v
  return ⟨← rational? 256 (← field? fields "offset"), ← qs (← field? fields "coefficients")⟩

private def model? (v : Value) : Option (List Form) := do
  let fields ← object? ["format", "frame", "coordinates", "outputs", "output_dimension", "rows"] v
  literal? "scicert-finite-affine-reduction-model/1" (← field? fields "format")
  array? form? (← field? fields "rows")

private def weights? (v : Value) : Option (List ℚ) := do
  let fields ← object? ["format", "frame", "outputs", "weights"] v
  literal? "scicert-finite-affine-reduction-observable/1" (← field? fields "format")
  qs (← field? fields "weights")

private def bound? (v : Value) : Option (ℚ × ℚ) := do
  let [lo, hi] ← qs v | none
  guard (lo ≤ hi)
  return (lo, hi)

private def bounds? (v : Value) : Option (List (ℚ × ℚ)) := do
  let fields ← object? ["format", "frame", "coordinates", "bounds", "purpose"] v
  literal? "scicert-finite-affine-intended-use/1" (← field? fields "format")
  array? bound? (← field? fields "bounds")

private def cap? (v : Value) : Option ℚ := do
  let fields ← object? ["format", "declaration"] v
  literal? "geolean-model-relation-request/1" (← field? fields "format")
  let declaration ← object? ["source_model", "target_model", "observable_map", "regime", "assumptions",
    "relation", "authority", "truncation", "correlated_remainder"] (← field? fields "declaration")
  let relation ← object? ["kind", "omitted_coordinates", "maximum_observable_error", "intended_use",
    "structural_reference", "maximum_intended_use_error"] (← field? declaration "relation")
  literal? "finite_affine_intended_use" (← field? relation "kind")
  let cap ← rational? 256 (← field? relation "maximum_intended_use_error")
  guard (0 ≤ cap)
  return cap

private def project? (d : Nat) (weights : List ℚ) (rows : List Form) : Option Form := do
  guard (weights.length == rows.length && rows.all (fun row => row.coefficients.length == d))
  let weighted := weights.zip rows
  return ⟨(weighted.map (fun (w, f) => w * f.offset)).sum,
    (List.range d).map (fun j => (weighted.map (fun (w, f) => w * entry f.coefficients j)).sum)⟩

def readProjection (reduced target reference observable useBytes request : List UInt8) : Option Projection := do
  let bounds ← decodeBytes bounds? useBytes wireLimits
  let weights ← decodeBytes weights? observable wireLimits
  let d := bounds.length
  guard (0 < d && d ≤ 16 && 0 < weights.length && weights.length ≤ 16)
  return ⟨bounds,
    ← project? d weights (← decodeBytes model? reduced wireLimits),
    ← project? d weights (← decodeBytes model? target wireLimits),
    ← project? d weights (← decodeBytes model? reference wireLimits),
    ← decodeBytes cap? request wireLimits⟩

def boxRows (bounds : List (ℚ × ℚ)) : List Row :=
  (List.range bounds.length).flatMap fun i =>
    let (lo, hi) := (bounds[i]?).getD (0, 0)
    let axis := (List.range bounds.length).map (fun j => if i = j then (1 : ℚ) else 0)
    [⟨axis, hi⟩, ⟨axis.map Neg.neg, -lo⟩]

def Difference (d : Nat) (left right result : Form) : Prop :=
  result.offset = left.offset - right.offset ∧
  ∀ j : Fin d, entry result.coefficients j = entry left.coefficients j - entry right.coefficients j

instance (d : Nat) (left right result : Form) : Decidable (Difference d left right result) := by
  unfold Difference
  infer_instance

theorem value_difference {d : Nat} {left right result : Form} (h : Difference d left right result)
    (x : Fin d → ℝ) :
    value d result.offset result.coefficients x =
      value d left.offset left.coefficients x - value d right.offset right.coefficients x := by
  unfold Difference at h
  obtain ⟨offset, coefficients⟩ := h
  unfold value
  simp_rw [offset, coefficients, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

#print axioms value_difference
end SciCert.Dynamics.AffineIntendedUseSource
