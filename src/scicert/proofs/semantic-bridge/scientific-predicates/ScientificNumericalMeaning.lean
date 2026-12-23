import ScientificModelMeaning

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects SciCert.MatrixBounds
open scoped BigOperators

structure AlignedCandidate {entries reference} (m : ModelView entries reference) where
  reference : TypedRef "vector"
  vector : VectorView entries reference
  sameSpace : vector.object.payload.value.space = m.matrix.object.payload.value.space

theorem candidate_extent {entries reference} (unique : Graph.UniqueEntries entries)
    {m : ModelView entries reference} (candidate : AlignedCandidate m) :
    candidate.vector.object.payload.value.values.length = m.matrix.space.payload.value.dimension.val := by
  have spaceEqual := boundObject_value_unique unique candidate.vector.space m.matrix.space
    (congrArg TypedRef.raw candidate.sameSpace)
  rw [← spaceEqual]
  exact candidate.vector.extent

def procedureCandidate {entries reference} (p : ProcedureView entries reference) : AlignedCandidate p.experiment.model :=
  ⟨p.object.payload.value.candidate,p.candidate,p.sameSpace⟩

def rationalCandidate {entries reference} (unique : Graph.UniqueEntries entries)
    {m : ModelView entries reference} (candidate : AlignedCandidate m) : ModelIndex m → Rat :=
  fun i => (candidate.vector.object.payload.value.values[i.val]'(by rw [candidate_extent unique candidate]; exact i.isLt)).value

def realCandidate {entries reference} (unique : Graph.UniqueEntries entries)
    {m : ModelView entries reference} (candidate : AlignedCandidate m) : ModelIndex m → ℝ :=
  fun i => ((rationalCandidate unique candidate i : Rat) : ℝ)

def rationalResidual {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) : ModelIndex m → Rat :=
  fun i => rationalRhs unique m i - ∑ j,matrixDenote m.matrix i j * rationalCandidate unique candidate j

def residualSquare {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) : Rat :=
  ∑ i,(rationalResidual unique m candidate i)^2

structure NumericalCertificate {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix) where
  error : Rat
  nonnegative : 0 ≤ error
  residual : residualSquare unique m candidate ≤ (stable.lower * error)^2

def certifyNumerical {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix)
    (error : Rat) : Option (NumericalCertificate unique m candidate stable) :=
  if hn : 0 ≤ error then
    if hr : residualSquare unique m candidate ≤ (stable.lower * error)^2 then some ⟨error,hn,hr⟩
    else none
  else none

theorem rationalResidual_cast {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (i : ModelIndex m) :
    ((rationalResidual unique m candidate i : Rat) : ℝ) =
      realRhs unique m i - applyMatrix (realMatrix m.matrix) (realCandidate unique candidate) i := by
  simp only [rationalResidual,realRhs,applyMatrix,realMatrix,realCandidate,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul]

theorem residualSquare_cast {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) :
    ((residualSquare unique m candidate : Rat) : ℝ) =
      squareNorm (fun i => realRhs unique m i - applyMatrix (realMatrix m.matrix) (realCandidate unique candidate) i) := by
  simp only [residualSquare,squareNorm,Rat.cast_sum,Rat.cast_pow,rationalResidual_cast]

theorem numerical_coordinate_error {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix)
    (cert : NumericalCertificate unique m candidate stable) (i : ModelIndex m) :
    |unitSolution unique m stable i - realCandidate unique candidate i| ≤ (cert.error : ℝ) := by
  obtain ⟨positive,symmetric,dominant⟩ := stability_real_conditions stable
  have errorNonnegative : 0 ≤ (cert.error : ℝ) := by exact_mod_cast cert.nonnegative
  have castBound : ((residualSquare unique m candidate : Rat) : ℝ) ≤
      (((stable.lower * cert.error)^2 : Rat) : ℝ) := by exact_mod_cast cert.residual
  rw [residualSquare_cast] at castBound
  simp only [Rat.cast_pow,Rat.cast_mul] at castBound
  have bound := coordinate_error (realMatrix m.matrix) (stable.lower : ℝ) ((stable.lower : ℝ)*(cert.error : ℝ))
    positive (mul_nonneg positive.le errorNonnegative) symmetric dominant
    (unitSolution unique m stable) (realCandidate unique candidate) (realRhs unique m)
    (unitSolution_solves unique m stable) castBound i
  simpa only [mul_div_cancel_left₀ _ (ne_of_gt positive)] using bound

/- Proving an enclosure inside the declared range discharges range meaning.
   Merely intersecting with the declaration would not establish this premise. -/
theorem numerical_output_range {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix)
    (cert : NumericalCertificate unique m candidate stable)
    (zeroLower : m.object.payload.value.outputRange.lower.value ≤ 0)
    (zeroUpper : 0 ≤ m.object.payload.value.outputRange.upper.value)
    (lower : m.object.payload.value.outputRange.lower.value ≤ rationalCandidate unique candidate (modelCoordinate m) - cert.error)
    (upper : rationalCandidate unique candidate (modelCoordinate m) + cert.error ≤ m.object.payload.value.outputRange.upper.value) :
    OutputRange unique m stable := by
  apply (outputRange_iff unique m stable).mpr
  obtain ⟨errorLower,errorUpper⟩ := abs_le.mp (numerical_coordinate_error unique m candidate stable cert (modelCoordinate m))
  have lo : ((m.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤
      ((rationalCandidate unique candidate (modelCoordinate m) : Rat) : ℝ) - (cert.error : ℝ) := by exact_mod_cast lower
  have hi : ((rationalCandidate unique candidate (modelCoordinate m) : Rat) : ℝ) + (cert.error : ℝ) ≤
      ((m.object.payload.value.outputRange.upper.value : Rat) : ℝ) := by exact_mod_cast upper
  refine ⟨by exact_mod_cast zeroLower,by exact_mod_cast zeroUpper,?_,?_⟩
  · change _ ≤ unitSolution unique m stable (modelCoordinate m)
    change -(cert.error : ℝ) ≤ unitSolution unique m stable (modelCoordinate m) -
      ((rationalCandidate unique candidate (modelCoordinate m) : Rat) : ℝ) at errorLower
    linarith
  · change unitSolution unique m stable (modelCoordinate m) ≤ _
    change unitSolution unique m stable (modelCoordinate m) -
      ((rationalCandidate unique candidate (modelCoordinate m) : Rat) : ℝ) ≤ (cert.error : ℝ) at errorUpper
    linarith

structure RangeCertificate {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix)
    (cert : NumericalCertificate unique m candidate stable) : Type where
  zeroLower : m.object.payload.value.outputRange.lower.value ≤ 0
  zeroUpper : 0 ≤ m.object.payload.value.outputRange.upper.value
  lower : m.object.payload.value.outputRange.lower.value ≤ rationalCandidate unique candidate (modelCoordinate m) - cert.error
  upper : rationalCandidate unique candidate (modelCoordinate m) + cert.error ≤ m.object.payload.value.outputRange.upper.value

def certifyRange {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix)
    (cert : NumericalCertificate unique m candidate stable) : Option (RangeCertificate unique m candidate stable cert) :=
  if hl0 : m.object.payload.value.outputRange.lower.value ≤ 0 then
    if hu0 : 0 ≤ m.object.payload.value.outputRange.upper.value then
      if hl : m.object.payload.value.outputRange.lower.value ≤ rationalCandidate unique candidate (modelCoordinate m) - cert.error then
        if hu : rationalCandidate unique candidate (modelCoordinate m) + cert.error ≤ m.object.payload.value.outputRange.upper.value then
          some ⟨hl0,hu0,hl,hu⟩
        else none
      else none
    else none
  else none

theorem rangeCertificate_sound {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (candidate : AlignedCandidate m) (stable : MatrixStability m.matrix)
    (cert : NumericalCertificate unique m candidate stable) (range : RangeCertificate unique m candidate stable cert) :
    OutputRange unique m stable :=
  numerical_output_range unique m candidate stable cert range.zeroLower range.zeroUpper range.lower range.upper

#print axioms candidate_extent
#print axioms rationalResidual_cast
#print axioms residualSquare_cast
#print axioms numerical_coordinate_error
#print axioms numerical_output_range
#print axioms rangeCertificate_sound
end SciCert.Scientific.Predicates
