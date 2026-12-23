import ScientificDimensions
import Mathlib.Tactic.FinCases
import IntervalElements
import StatisticalCertificates

namespace SciCert.Scientific.General

private def testVertices : Vector Rat 3 := Vector.ofFn fun i => if i.val=0 then 0 else if i.val=1 then 1/2 else 1
private def testMesh : IntervalMesh 2 := ⟨testVertices,by decide,by intro i; fin_cases i <;> norm_num [testVertices,Vector.get]⟩
private def testMaterial : DiffusionElements testMesh := ⟨Vector.replicate 2 1,by decide⟩
private def testNodal : Vector Rat 3 := Vector.ofFn fun i => if i.val=1 then 1 else 0

theorem two_cell_exact_energy : discreteEnergy testMaterial testNodal=4 := by
  norm_num [discreteEnergy,elementForm,elementStiffness,IntervalMesh.length,nodalDifference,
    testMaterial,testMesh,testVertices,testNodal,Fin.sum_univ_succ,Vector.get]

theorem repeated_vertex_rejected :
    (certifyIntervalMesh (Vector.replicate 2 (0 : Rat))).isNone=true := by decide

theorem reversed_cell_rejected :
    (certifyIntervalMesh (Vector.ofFn (fun i : Fin 2 => if i.val=0 then (1 : Rat) else 0))).isNone=true := by decide

theorem empty_mesh_rejected :
    (certifyIntervalMesh (Vector.replicate 1 (0 : Rat))).isNone=true := by decide

theorem zero_diffusion_rejected :
    (certifyDiffusionElements testMesh (Vector.replicate 2 0)).isNone=true := by decide

theorem wrong_boundary_rejected :
    (certifyHomogeneousField testMesh (Vector.replicate 3 1)).isNone=true := by decide

theorem fractional_norm_dimension :
    l2Dimension dimensionZero (fun i => if i.val=0 then 3 else 0) ⟨0,by decide⟩=3/2 := by norm_num [l2Dimension,dimensionZero,dimensionAdd,dimensionScale]

#print axioms two_cell_exact_energy
#print axioms repeated_vertex_rejected
#print axioms reversed_cell_rejected
#print axioms empty_mesh_rejected
#print axioms zero_diffusion_rejected
#print axioms wrong_boundary_rejected
#print axioms fractional_norm_dimension
end SciCert.Scientific.General
