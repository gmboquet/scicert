import ScientificCertificate
import ObjectTests

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

/- Kernel regressions use deliberately synthetic identities, not hash-verified
   science receipts. The original-byte runtime corpus tests the full query. -/
def identityEntries := replacePayload testEntries matrixRef.raw.digest
  (matrixValue {testMatrix with values := [q1,q1]})
def fixedSpace (entries : List Graph.Entry) (member : makeEntry spaceRef (spaceValue testSpace) ∈ entries) :
    BoundObject entries "space" spaceCodec spaceRef :=
  ⟨makeEntry spaceRef (spaceValue testSpace),member,rfl,⟨testSpace,rfl,rfl,rfl,by change SpaceValid testSpace; decide⟩⟩
def fixedModel (entries : List Graph.Entry) (rows columns : List Nat) (values : List RationalLiteral)
    (matrixValid : MatrixValid ⟨spaceRef,rows,columns,values⟩)
    (compatible : MatrixSpaceValid ⟨spaceRef,rows,columns,values⟩ testSpace)
    (sm : makeEntry spaceRef (spaceValue testSpace) ∈ entries)
    (am : makeEntry matrixRef (matrixValue ⟨spaceRef,rows,columns,values⟩) ∈ entries)
    (vm : makeEntry vectorRef (vectorValue testVector) ∈ entries)
    (mm : makeEntry modelRef (modelValue testModel) ∈ entries) : ModelView entries modelRef :=
  let matrix : MatrixData := ⟨spaceRef,rows,columns,values⟩
  {
    object := ⟨makeEntry modelRef (modelValue testModel),mm,rfl,⟨testModel,rfl,rfl,rfl,by change ModelValid testModel; decide⟩⟩
    matrix := {
      object := ⟨makeEntry matrixRef (matrixValue matrix),am,rfl,⟨matrix,rfl,rfl,rfl,matrixValid⟩⟩
      space := fixedSpace entries sm
      compatible := compatible }
    rhs := {
      object := ⟨makeEntry vectorRef (vectorValue testVector),vm,rfl,⟨testVector,rfl,rfl,rfl,by change VectorValid testVector; decide⟩⟩
      space := fixedSpace entries sm
      extent := by change 2 = 2; rfl }
    sameSpace := rfl
    coordinate := by change 0 < 2; decide
    sameUnit := rfl }
def identityModel : ModelView identityEntries modelRef :=
  fixedModel identityEntries [0,1,2] [0,1] [q1,q1] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
theorem identityEntries_unique : Graph.UniqueEntries identityEntries := by decide
def identityStable : MatrixStability identityModel.matrix where
  lower := 1
  positive := by decide
  symmetric := by
    intro i j; change Fin 2 at i; change Fin 2 at j
    change coefficient ⟨spaceRef,[0,1,2],[0,1],[q1,q1]⟩ i.val j.val =
      coefficient ⟨spaceRef,[0,1,2],[0,1],[q1,q1]⟩ j.val i.val
    fin_cases i <;> fin_cases j <;> norm_num [coefficient,rowEntries,q1]
  dominant := by
    intro i
    change Fin 2 at i
    change 1 + ∑ j : Fin 2,|if i = j then (0 : Rat) else coefficient ⟨spaceRef,[0,1,2],[0,1],[q1,q1]⟩ i.val j.val| ≤
      coefficient ⟨spaceRef,[0,1,2],[0,1],[q1,q1]⟩ i.val i.val
    fin_cases i <;> norm_num [Fin.sum_univ_two,coefficient,rowEntries,q1]
def identityCandidate : AlignedCandidate identityModel :=
  ⟨vectorRef,identityModel.rhs,identityModel.sameSpace⟩
theorem exact_identity_residual : residualSquare identityEntries_unique identityModel identityCandidate = 0 := by
  change (∑ i : Fin 2,((([q1,q1][i.val]'(by exact i.isLt)).value) -
    ∑ j : Fin 2,coefficient ⟨spaceRef,[0,1,2],[0,1],[q1,q1]⟩ i.val j.val * ([q1,q1][j.val]'(by exact j.isLt)).value)^2) = 0
  norm_num [Fin.sum_univ_two,coefficient,rowEntries,q1]
def identityNumerical : NumericalCertificate identityEntries_unique identityModel identityCandidate identityStable where
  error := 0
  nonnegative := by decide
  residual := by rw [exact_identity_residual]; norm_num
theorem exact_identity_zero_error : identityNumerical.error = 0 := by decide
theorem exact_identity_range : OutputRange identityEntries_unique identityModel identityStable := by
  apply rangeCertificate_sound _ _ _ _ identityNumerical
  exact {
    zeroLower := by change (0 : Rat) ≤ 0; decide
    zeroUpper := by change (0 : Rat) ≤ 1; decide
    lower := by change (0 : Rat) ≤ 1-0; norm_num
    upper := by change (1 : Rat)+0 ≤ 1; norm_num }
theorem negative_numerical_budget_rejected :
    (certifyNumerical identityEntries_unique identityModel identityCandidate identityStable (-1)).isNone = true := by decide

def singularEntries := replacePayload testEntries matrixRef.raw.digest
  (matrixValue {testMatrix with rows := [0,2,4],columns := [0,1,0,1],values := [q1,q1,q1,q1]})
def singularModel : ModelView singularEntries modelRef :=
  fixedModel singularEntries [0,2,4] [0,1,0,1] [q1,q1,q1,q1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem singular_model_has_no_stability_certificate : ¬ Nonempty (MatrixStability singularModel.matrix) := by
  rintro ⟨cert⟩
  have bound := cert.dominant ⟨0,by change 0 < 2; decide⟩
  change cert.lower + ∑ j : Fin 2,|if (0 : Fin 2) = j then (0 : Rat) else
    coefficient ⟨spaceRef,[0,2,4],[0,1,0,1],[q1,q1,q1,q1]⟩ 0 j.val| ≤
      coefficient ⟨spaceRef,[0,2,4],[0,1,0,1],[q1,q1,q1,q1]⟩ 0 0 at bound
  norm_num [Fin.sum_univ_two,coefficient,rowEntries,q1] at bound
  linarith [cert.positive]
theorem exact_model_mean_from_numerical_certificate :
    modelCoefficient identityEntries_unique identityModel identityStable = 1 := by
  have error := numerical_coordinate_error identityEntries_unique identityModel identityCandidate identityStable identityNumerical
    (modelCoordinate identityModel)
  have candidate : realCandidate identityEntries_unique identityCandidate (modelCoordinate identityModel) = 1 := by
    change ((1 : Rat) : ℝ) = 1
    norm_num
  have zero : (identityNumerical.error : ℝ) = 0 := by rw [exact_identity_zero_error]; norm_num
  rw [candidate,zero] at error
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm error (abs_nonneg _)))

theorem insufficient_taylor_degree_is_rejected : rationalExpLower 10 1 < 20 := by norm_num [rationalExpLower,Finset.sum_range_succ]
theorem sufficient_taylor_degree_is_exact : rationalExpLower 10 2 = 61 := by norm_num [rationalExpLower,Finset.sum_range_succ]

#print axioms identityEntries_unique
#print axioms exact_identity_residual
#print axioms exact_identity_zero_error
#print axioms exact_identity_range
#print axioms negative_numerical_budget_rejected
#print axioms singular_model_has_no_stability_certificate
#print axioms exact_model_mean_from_numerical_certificate
#print axioms insufficient_taylor_degree_is_rejected
#print axioms sufficient_taylor_degree_is_exact
end SciCert.Scientific.Predicates
