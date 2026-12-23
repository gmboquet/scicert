import SciCert.FEM.SimplexPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual nondegenerate affine simplex geometry and Lebesgue transport.
The matrix and origin define the cell. Its Jacobian is derived, rather than a
producer label, and its sign cannot turn a reflected cell's volume negative. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
noncomputable section

structure Cell (n : Nat) where
  origin : Coordinates n
  edge : Matrix (Fin n) (Fin n) ℝ
  nondegenerate : edge.det ≠ 0

def Cell.linear {n : Nat} (cell : Cell n) : Coordinates n ≃L[ℝ] Coordinates n :=
  ((Matrix.toLin' cell.edge).equivOfDetNeZero
    (by simpa only [LinearMap.det_toLin'] using cell.nondegenerate)).toContinuousLinearEquiv

theorem Cell.linear_apply {n : Nat} (cell : Cell n) (x : Coordinates n) :
    cell.linear x=cell.edge.mulVec x := by
  change Matrix.toLin' cell.edge x=cell.edge.mulVec x
  exact Matrix.toLin'_apply _ _

def Cell.homeomorph {n : Nat} (cell : Cell n) : Coordinates n ≃ₜ Coordinates n :=
  cell.linear.toHomeomorph.trans (Homeomorph.addLeft cell.origin)

def Cell.map {n : Nat} (cell : Cell n) : Coordinates n → Coordinates n := cell.homeomorph

def Cell.inverse {n : Nat} (cell : Cell n) : Coordinates n → Coordinates n := cell.homeomorph.symm

theorem Cell.map_apply {n : Nat} (cell : Cell n) (x : Coordinates n) :
    cell.map x=cell.origin+cell.edge.mulVec x := by
  change cell.origin+cell.linear x=_
  rw [cell.linear_apply]

theorem Cell.inverse_map {n : Nat} (cell : Cell n) (x : Coordinates n) :
    cell.inverse (cell.map x)=x := cell.homeomorph.symm_apply_apply x

theorem Cell.map_inverse {n : Nat} (cell : Cell n) (y : Coordinates n) :
    cell.map (cell.inverse y)=y := cell.homeomorph.apply_symm_apply y

def Cell.jacobian {n : Nat} (cell : Cell n) : ℝ := |cell.edge.det|

theorem Cell.jacobian_positive {n : Nat} (cell : Cell n) : 0 < cell.jacobian :=
  abs_pos.mpr cell.nondegenerate

def Cell.domain {n : Nat} (cell : Cell n) : Set (Coordinates n) := cell.map '' reference n

theorem Cell.domain_compact {n : Nat} (cell : Cell n) : IsCompact cell.domain :=
  (reference_compact n).image cell.homeomorph.continuous

def edgeFromVertices {n : Nat} (vertices : Fin (n+1) → Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => vertices j.succ i-vertices 0 i

def Cell.ofVertices {n : Nat} (vertices : Fin (n+1) → Coordinates n)
    (nondegenerate : (edgeFromVertices vertices).det ≠ 0) : Cell n :=
  ⟨vertices 0,edgeFromVertices vertices,nondegenerate⟩

def Cell.vertex {n : Nat} (cell : Cell n) : Fin (n+1) → Coordinates n :=
  Fin.cases cell.origin (fun j => cell.map (Pi.single j 1))

theorem Cell.ofVertices_vertex {n : Nat} (vertices : Fin (n+1) → Coordinates n)
    (nondegenerate : (edgeFromVertices vertices).det ≠ 0) (i : Fin (n+1)) :
    (Cell.ofVertices vertices nondegenerate).vertex i=vertices i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change (Cell.ofVertices vertices nondegenerate).map (Pi.single j 1)=_
    rw [Cell.map_apply]
    ext k
    simp [Cell.ofVertices,edgeFromVertices,Matrix.mulVec,dotProduct]

theorem Cell.map_measure {n : Nat} (cell : Cell n) :
    Measure.map cell.map (volume : Measure (Coordinates n)) =
      ENNReal.ofReal cell.jacobian⁻¹ • (volume : Measure (Coordinates n)) := by
  have linearMeasure : Measure.map cell.linear (volume : Measure (Coordinates n)) =
      ENNReal.ofReal cell.jacobian⁻¹ • (volume : Measure (Coordinates n)) := by
    have result := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Coordinates n))
      (f := Matrix.toLin' cell.edge) (by simpa only [LinearMap.det_toLin'] using cell.nondegenerate)
    simpa only [LinearMap.det_toLin',abs_inv,Cell.jacobian] using result
  change Measure.map ((fun y : Coordinates n => cell.origin+y) ∘ cell.linear) volume = _
  rw [← Measure.map_map (measurable_const_add cell.origin) cell.linear.continuous.measurable,
    linearMeasure,Measure.map_smul]
  rw [(measurePreserving_add_left (volume : Measure (Coordinates n)) cell.origin).map_eq]

/-- Change of variables on the actual image cell, including the absolute
Jacobian. It holds for arbitrary real integrands under Bochner conventions. -/
theorem Cell.integral_change {n : Nat} (cell : Cell n) (f : Coordinates n → ℝ) :
    (∫ y in cell.domain,f y) = cell.jacobian*(∫ x in reference n,f (cell.map x)) := by
  have indicator (x : Coordinates n) : cell.domain.indicator f (cell.map x) =
      (reference n).indicator (fun x => f (cell.map x)) x := by
    by_cases inside : x ∈ reference n
    · rw [indicator_of_mem (show cell.map x ∈ cell.domain from ⟨x,inside,rfl⟩),indicator_of_mem inside]
    · have outside : cell.map x ∉ cell.domain := by
        rintro ⟨z,member,same⟩
        exact inside ((cell.homeomorph.injective same) ▸ member)
      rw [indicator_of_notMem outside,indicator_of_notMem inside]
  have changeOfMeasure := integral_map_equiv (μ := volume) cell.homeomorph.toMeasurableEquiv (cell.domain.indicator f)
  change (∫ y,cell.domain.indicator f y ∂Measure.map cell.map volume) =
    ∫ x,cell.domain.indicator f (cell.map x) at changeOfMeasure
  rw [cell.map_measure,integral_smul_measure,ENNReal.toReal_ofReal
    (inv_nonneg.mpr cell.jacobian_positive.le),smul_eq_mul] at changeOfMeasure
  simp_rw [indicator] at changeOfMeasure
  rw [integral_indicator cell.domain_compact.measurableSet,
    integral_indicator (reference_closed n).measurableSet] at changeOfMeasure
  have zero : cell.jacobian ≠ 0 := ne_of_gt cell.jacobian_positive
  rw [inv_mul_eq_div] at changeOfMeasure
  have result := (eq_div_iff zero).mp changeOfMeasure.symm
  simpa only [mul_comm] using result.symm

theorem Cell.volume {n : Nat} (cell : Cell n) :
    volume.real cell.domain=cell.jacobian/(n.factorial : ℝ) := by
  have result := cell.integral_change (fun _ => (1 : ℝ))
  rw [reference_integral_one] at result
  simpa [div_eq_mul_inv] using result

#print axioms Cell.linear_apply
#print axioms Cell.map_apply
#print axioms Cell.inverse_map
#print axioms Cell.map_inverse
#print axioms Cell.jacobian_positive
#print axioms Cell.domain_compact
#print axioms Cell.ofVertices_vertex
#print axioms Cell.map_measure
#print axioms Cell.integral_change
#print axioms Cell.volume
end
end SciCert.FEM.SimplexIntegration
