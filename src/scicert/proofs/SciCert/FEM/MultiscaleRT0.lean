import SciCert.FEM.MultiscaleTransfer
import SciCert.FEM.NodalP1

/-! Real affine-cell meaning of the bounded multiscale reference RT0 data.
The finite decoder and predicate remain in MultiscaleTransfer.Source. This module
reuses the actual simplex facet integral and nodal P1 derivative theorems; it
makes no general FEM, continuum-solution or physical-validation claim. -/
namespace SciCert.FEM.MultiscaleTransfer

open SciCert.FEM.AnisotropicSource
open SciCert.FEM.SimplexIntegration
open MeasureTheory
noncomputable section

def NodalValues.values (values : NodalValues) : Fin 3 → ℚ :=
  ![values.first,values.second,values.third]

def RT0Cell.vertices (data : RT0Cell) : Fin 3 → Fin 2 → ℚ :=
  ![![data.cell.p0.x,data.cell.p0.y],![data.cell.p1.x,data.cell.p1.y],
    ![data.cell.p2.x,data.cell.p2.y]]

theorem RT0Cell.determinant_vertices (data : RT0Cell) :
    (rationalEdges data.vertices).det=data.determinant := by
  simp [rationalEdges,RT0Cell.vertices,RT0Cell.determinant,
    AnisotropicSource.determinant,Matrix.det_fin_two]

/-- The submitted reference RT0 trace is the actual integrated physical outward
flux on bottom reference facet 2, whose physical image is cell edge p0 -> p1. -/
theorem RT0Cell.facet_integral (data : RT0Cell)
    (nondegenerate : (rationalEdges data.vertices).det ≠ 0) :
    (Cell.ofRationalVertices data.vertices nondegenerate).facetIntegral
      (rt0Flux (fun i => ((![data.flux.constant.x,data.flux.constant.y] : Fin 2 → ℚ) i : ℝ))
        (data.flux.drift : ℝ)) 2 (fun _ => 1)=(data.fullFacetOutflow : ℝ) := by
  rw [Cell.rt0_facetIntegral_constant]
  simp only [Nat.factorial_one,Nat.cast_one,div_one,one_mul]
  rw [rationalRT0Trace_cast]
  change ((-(![data.flux.constant.x,data.flux.constant.y] : Fin 2 → ℚ) (1 : Fin 2) : ℚ) : ℝ)=_
  simp [RT0Cell.fullFacetOutflow]

/-- The rational gradient used by the constitutive predicate is the actual
physical derivative of the affine P1 field with the declared nodal values. -/
theorem RT0Cell.p1_derivative (data : RT0Cell)
    (nondegenerate : (rationalEdges data.vertices).det ≠ 0) :
    (Cell.ofRationalVertices data.vertices nondegenerate).p1Derivative
      (fun k => (data.candidate.values k : ℝ))=
        covector (fun j => ((![data.gradient.x,data.gradient.y] : Fin 2 → ℚ) j : ℝ)) := by
  have det_ne : data.determinant ≠ 0 := by
    rw [← data.determinant_vertices]
    exact nondegenerate
  change AnisotropicSource.determinant data.cell ≠ 0 at det_ne
  apply Cell.rational_p1_derivative
  intro k
  fin_cases k <;>
    simp [RT0Cell.gradient,RT0Cell.vertices,NodalValues.values,
      rationalEdges,Fin.sum_univ_succ] <;>
    field_simp [det_ne] <;>
    simp [AnisotropicSource.determinant] <;> ring

def RT0Cell.Semantics (data : RT0Cell) : Prop :=
  ∀ nondegenerate : (rationalEdges data.vertices).det ≠ 0,
    ((Cell.ofRationalVertices data.vertices nondegenerate).facetIntegral
      (rt0Flux (fun i => ((![data.flux.constant.x,data.flux.constant.y] : Fin 2 → ℚ) i : ℝ))
        (data.flux.drift : ℝ)) 2 (fun _ => 1)=(data.fullFacetOutflow : ℝ)) ∧
    ((Cell.ofRationalVertices data.vertices nondegenerate).p1Derivative
      (fun k => (data.candidate.values k : ℝ))=
        covector (fun j => ((![data.gradient.x,data.gradient.y] : Fin 2 → ℚ) j : ℝ)))

def PacketRT0Semantics (packet : Packet) : Prop :=
  (∀ data ∈ packet.left.rt0Cells,data.Semantics) ∧
    (∀ data ∈ packet.right.rt0Cells,data.Semantics)

theorem packet_rt0_semantics (packet : Packet) : PacketRT0Semantics packet := by
  constructor <;> intro data _membership nondegenerate
  · exact ⟨data.facet_integral nondegenerate,data.p1_derivative nondegenerate⟩
  · exact ⟨data.facet_integral nondegenerate,data.p1_derivative nondegenerate⟩

#print axioms RT0Cell.determinant_vertices
#print axioms RT0Cell.facet_integral
#print axioms RT0Cell.p1_derivative
#print axioms packet_rt0_semantics
end
end SciCert.FEM.MultiscaleTransfer
