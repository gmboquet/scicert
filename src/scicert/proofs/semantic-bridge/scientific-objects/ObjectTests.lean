import ObjectPackets

namespace SciCert.Scientific.Objects
open SciCert.Wire
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def testRef (kind digest : String) (k : Graph.identifier kind = true) (d : Graph.digestSyntax digest = true) : TypedRef kind :=
  ⟨⟨digest,kind,"0.2"⟩,⟨d,k,rfl⟩,rfl⟩

def spaceRef := testRef "space" "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" (by decide) (by decide)
def otherSpaceRef := testRef "space" "sha256:9999999999999999999999999999999999999999999999999999999999999999" (by decide) (by decide)
def matrixRef := testRef "matrix" "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb" (by decide) (by decide)
def vectorRef := testRef "vector" "sha256:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc" (by decide) (by decide)
def modelRef := testRef "model" "sha256:dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd" (by decide) (by decide)
def experimentRef := testRef "experiment" "sha256:eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee" (by decide) (by decide)
def procedureRef := testRef "procedure" "sha256:ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" (by decide) (by decide)

def q0 : RationalLiteral := ⟨"0/1",0,rational_sound (by decide)⟩
def q1 : RationalLiteral := ⟨"1/1",1,rational_sound (by decide)⟩
def q2 : RationalLiteral := ⟨"2/1",2,rational_sound (by decide)⟩
def q3 : RationalLiteral := ⟨"3/1",3,rational_sound (by decide)⟩
def qRisk : RationalLiteral := ⟨"1/10",mkRat 1 10,rational_sound (by decide)⟩

def testSpace : SpaceData := ⟨⟨2,by decide⟩,dimensionless,"frame","domain"⟩
def testVector : VectorData := ⟨spaceRef,[q1,q1]⟩
def testMatrix : MatrixData := ⟨spaceRef,[0,1,2],[0,1],[q2,q3]⟩
def testModel : ModelData := ⟨matrixRef,vectorRef,[q0,q1],0,dimensionless,⟨q0,q1,by decide⟩⟩
def testExperiment : ExperimentData := ⟨"theta",⟨q0,q1,by decide⟩,⟨4,by decide⟩,[0,1],modelRef,"study-a"⟩
def testProcedure : ProcedureData := ⟨experimentRef,vectorRef,qRisk,q1,qRisk,[.observed "study-a"]⟩

def makeEntry {kind} (r : TypedRef kind) (payload : Json) : Graph.Entry :=
  ⟨r.raw.digest,⟨kind,"0.2",payload⟩⟩

def testEntries : List Graph.Entry := [
  makeEntry spaceRef (spaceValue testSpace),makeEntry otherSpaceRef (spaceValue testSpace),
  makeEntry matrixRef (matrixValue testMatrix),makeEntry vectorRef (vectorValue testVector),
  makeEntry modelRef (modelValue testModel),makeEntry experimentRef (experimentValue testExperiment),
  makeEntry procedureRef (procedureValue testProcedure)]

def replacePayload (entries : List Graph.Entry) (digest : String) (payload : Json) : List Graph.Entry :=
  entries.map (fun e => if e.digest = digest then {e with object := {e.object with payload}} else e)

theorem fixed_space_codec_roundtrip : decodeSpace (spaceValue testSpace) = some testSpace :=
  decodeSpace_complete testSpace (by decide)

theorem exact_reference_kind_rejected : (decodeTypedRef "matrix" (refJson spaceRef)).isNone = true := by decide
theorem exact_numeric_vector_accepted : (resolveVector testEntries vectorRef).isSome = true := by decide
theorem exact_numeric_matrix_accepted : (resolveMatrix testEntries matrixRef).isSome = true := by decide
theorem exact_model_accepted : (resolveModel testEntries modelRef).isSome = true := by decide
theorem exact_procedure_accepted : (resolveProcedure testEntries procedureRef).isSome = true := by decide

theorem same_dimension_different_nominal_space_rejected :
    (resolveModel (replacePayload testEntries vectorRef.raw.digest (vectorValue {testVector with space := otherSpaceRef})) modelRef).isNone = true := by decide

theorem short_vector_rejected :
    (resolveVector (replacePayload testEntries vectorRef.raw.digest (vectorValue {testVector with values := [q1]})) vectorRef).isNone = true := by decide

theorem duplicate_csr_columns_rejected :
    (resolveMatrix (replacePayload testEntries matrixRef.raw.digest
      (matrixValue {testMatrix with rows := [0,2,2],columns := [0,0],values := [q1,q1]})) matrixRef).isNone = true := by decide

theorem out_of_range_coordinate_rejected :
    (resolveModel (replacePayload testEntries modelRef.raw.digest (modelValue {testModel with coordinate := 2})) modelRef).isNone = true := by decide

theorem latent_procedure_information_rejected :
    (resolveProcedure (replacePayload testEntries procedureRef.raw.digest
      (procedureValue {testProcedure with permitted := [.latent "theta"]})) procedureRef).isNone = true := by decide

theorem altered_sampler_support_rejected :
    (decodeExperiment (experimentValue {testExperiment with support := [1,0]})).isNone = true := by decide

theorem exact_sparse_diagonal : coefficient testMatrix 0 0 = 2 ∧ coefficient testMatrix 1 1 = 3 := by simp [coefficient,rowEntries,testMatrix,q2,q3]
theorem exact_sparse_absent_entry : coefficient testMatrix 0 1 = 0 := by decide

#print axioms fixed_space_codec_roundtrip
#print axioms exact_reference_kind_rejected
#print axioms exact_numeric_vector_accepted
#print axioms exact_numeric_matrix_accepted
#print axioms exact_model_accepted
#print axioms exact_procedure_accepted
#print axioms same_dimension_different_nominal_space_rejected
#print axioms short_vector_rejected
#print axioms duplicate_csr_columns_rejected
#print axioms out_of_range_coordinate_rejected
#print axioms latent_procedure_information_rejected
#print axioms altered_sampler_support_rejected
#print axioms exact_sparse_diagonal
#print axioms exact_sparse_absent_entry
end SciCert.Scientific.Objects
