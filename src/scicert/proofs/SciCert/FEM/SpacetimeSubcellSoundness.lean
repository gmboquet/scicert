import SciCert.FEM.SpacetimeRemapUncertainty
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic

/-! Real receiver-overlap averages under the exact donor-wise zero-integral
constraint. The rational checker supplies all coefficients, areas and
density limits; the residual averages may be arbitrary real numbers. -/
namespace SciCert.FEM.SpacetimeSubcellSoundness

noncomputable section

open SciCert.FEM.SpacetimeOverlaySource (Projection Weight Support)
open SciCert.FEM.SpacetimeRemapUncertainty

structure RealPiece where
  coefficient : ℚ
  volume : ℚ
  average : ℝ

private def pairs (pieces : List RealPiece) : List (ℚ × ℚ) :=
  pieces.map fun piece => (piece.coefficient, piece.volume)

private def donorIntegral (pieces : List RealPiece) : ℝ :=
  (pieces.map fun piece => (piece.volume : ℝ) * piece.average).sum

private def weightedIntegral (pieces : List RealPiece) : ℝ :=
  (pieces.map fun piece => (piece.coefficient : ℝ) * (piece.volume : ℝ) * piece.average).sum

private def centeredIntegral (center : ℚ) (pieces : List RealPiece) : ℝ :=
  (pieces.map fun piece => (↑(piece.coefficient - center) : ℝ) * (piece.volume : ℝ) * piece.average).sum

private theorem subtractCenter (center : ℚ) (pieces : List RealPiece) :
    weightedIntegral pieces = centeredIntegral center pieces + (center : ℝ) * donorIntegral pieces := by
  induction pieces with
  | nil => simp [weightedIntegral, centeredIntegral, donorIntegral]
  | cons piece rest ih =>
    change (piece.coefficient : ℝ) * (piece.volume : ℝ) * piece.average + weightedIntegral rest =
      ((↑(piece.coefficient - center) : ℝ) * (piece.volume : ℝ) * piece.average + centeredIntegral center rest) +
        (center : ℝ) * ((piece.volume : ℝ) * piece.average + donorIntegral rest)
    rw [ih, Rat.cast_sub]
    ring

private theorem centered_abs_le (center : ℚ) (limit : ℝ) (pieces : List RealPiece)
    (positive : ∀ piece ∈ pieces, 0 ≤ piece.volume)
    (bounded : ∀ piece ∈ pieces, |piece.average| ≤ limit) :
    |centeredIntegral center pieces| ≤ (supportAt center (pairs pieces) : ℝ) * limit := by
  induction pieces with
  | nil => simp [centeredIntegral, supportAt, pairs]
  | cons piece rest ih =>
    let residual : ℝ := (↑(piece.coefficient - center) : ℝ)
    let volume : ℝ := piece.volume
    have nonnegative : 0 ≤ volume := Rat.cast_nonneg.mpr (positive piece (by simp))
    have head : |residual * volume * piece.average| ≤
        (↑(piece.volume * abs (piece.coefficient - center)) : ℝ) * limit := by
      rw [Rat.cast_mul, Rat.cast_abs, abs_mul, abs_mul, abs_of_nonneg nonnegative]
      change |residual| * volume * |piece.average| ≤ volume * |residual| * limit
      rw [mul_comm volume (abs residual)]
      exact mul_le_mul_of_nonneg_left (bounded piece (by simp)) (mul_nonneg (abs_nonneg _) nonnegative)
    have tail := ih (fun other member => positive other (by simp [member]))
      (fun other member => bounded other (by simp [member]))
    have both := (abs_add_le (residual * volume * piece.average) (centeredIntegral center rest)).trans
      (add_le_add head tail)
    simpa only [centeredIntegral, supportAt, pairs, List.map_cons, List.sum_cons, Rat.cast_add, add_mul] using both

/-- The computed weighted-median support bounds real, rather than only
rational, overlap averages with the original density limit. -/
theorem zeroIntegralSupport_real (volume radius : ℚ) (limit : ℝ) (pieces : List RealPiece)
    (computed : zeroIntegralSupport volume (pairs pieces) = some radius)
    (bounded : ∀ piece ∈ pieces, |piece.average| ≤ limit)
    (conserved : donorIntegral pieces = 0) :
    |weightedIntegral pieces| ≤ (radius : ℝ) * limit := by
  unfold zeroIntegralSupport at computed
  obtain ⟨center, chosen, exactSupport⟩ := Option.map_eq_some_iff.mp computed
  have admissible : admissiblePieceVolumes volume (pairs pieces) := by
    by_contra invalid
    simp [supportCenter?, invalid] at chosen
  have positive (piece : RealPiece) (used : piece ∈ pieces) : 0 ≤ piece.volume := by
    have pairUsed : (piece.coefficient, piece.volume) ∈ pairs pieces :=
      List.mem_map.mpr ⟨piece, used, rfl⟩
    have allPositive : (pairs pieces).all (fun p => decide (0 < p.2)) = true := admissible.2.1
    exact le_of_lt (of_decide_eq_true (List.all_eq_true.mp allPositive _ pairUsed))
  rw [subtractCenter center pieces, conserved, mul_zero, add_zero, ← exactSupport]
  exact centered_abs_le center limit pieces positive bounded

/-- A physical residual average is shared by every functional that uses the
same donor/receiver overlap. -/
abbrev OverlapDeviation := String → String → ℝ

private def realizedPieces (normalized : Coefficients) (rows : List Weight)
    (deviation : String → ℝ) : List RealPiece :=
  rows.map fun row => ⟨(normalized.lookup row.destination).getD 0, row.volume, deviation row.destination⟩

private theorem computedPieces_eq (normalized : Coefficients) (rows : List Weight) (deviation : String → ℝ)
    {computed : List (ℚ × ℚ)} (accepted : rows.mapM (overlapPiece? normalized) = some computed) :
    computed = pairs (realizedPieces normalized rows deviation) := by
  induction rows generalizing computed with
  | nil => simpa [pairs, realizedPieces] using accepted.symm
  | cons row rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨first, checked, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨other, restChecked, issued⟩ := Option.bind_eq_some_iff.mp tail
    have same : first :: other = computed := Option.some.inj issued
    unfold overlapPiece? at checked
    obtain ⟨coefficient, fromReceiver, shape⟩ := Option.bind_eq_some_iff.mp checked
    have exactPiece : (coefficient, row.volume) = first := Option.some.inj shape
    rw [← same, ← exactPiece, ih restChecked]
    simp [pairs, realizedPieces, fromReceiver]

/-- The hypotheses refer to the published overlap rows and original donor
limits. On each donor, area-time times the physical residual average sums to
zero. -/
def DonorAdmissible (geometry : Projection) (value : DonorValue) (deviation : OverlapDeviation) : Prop :=
  (∀ row ∈ donorOverlapRows geometry value.name, |deviation value.name row.destination| ≤ (value.deviation : ℝ)) ∧
  ((donorOverlapRows geometry value.name).map fun row =>
    (row.volume : ℝ) * deviation value.name row.destination).sum = 0

def AdmissibleSubcells (geometry : Projection) (values : List DonorValue) (deviation : OverlapDeviation) : Prop :=
  ∀ value ∈ values, DonorAdmissible geometry value deviation

private def donorShift (geometry : Projection) (normalized : Coefficients)
    (value : DonorValue) (deviation : OverlapDeviation) : ℝ :=
  weightedIntegral (realizedPieces normalized (donorOverlapRows geometry value.name) (deviation value.name))

def subcellShift (geometry : Projection) (intensive : Bool) (weights : Coefficients)
    (values : List DonorValue) (deviation : OverlapDeviation) : ℝ :=
  (values.map fun value => donorShift geometry (receiverCoefficients geometry intensive weights) value deviation).sum

theorem subcellShift_eq_overlap_sum (geometry : Projection) (intensive : Bool) (weights : Coefficients)
    (values : List DonorValue) (deviation : OverlapDeviation) :
    subcellShift geometry intensive weights values deviation =
      (values.map fun value => ((donorOverlapRows geometry value.name).map fun row =>
        (↑(((receiverCoefficients geometry intensive weights).lookup row.destination).getD 0) : ℝ) *
          (row.volume : ℝ) * deviation value.name row.destination).sum).sum := by
  simp only [subcellShift, donorShift, weightedIntegral, realizedPieces, List.map_map, Function.comp_def]

private theorem selected_mapM_input {A B : Type*} (f : A → Option B) (inputs : List A)
    {outputs : List B} (computed : inputs.mapM f = some outputs) {output : B} (used : output ∈ outputs) :
    ∃ input ∈ inputs, f input = some output := by
  induction inputs generalizing outputs with
  | nil =>
    have empty : outputs = [] := by simpa using computed.symm
    simp [empty] at used
  | cons first rest ih =>
    rw [List.mapM_cons] at computed
    obtain ⟨head, selected, tail⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨other, read, issued⟩ := Option.bind_eq_some_iff.mp tail
    have exactRows : head :: other = outputs := Option.some.inj issued
    rw [← exactRows] at used
    rcases List.mem_cons.mp used with equal | later
    · subst output
      exact ⟨first, by simp, selected⟩
    · obtain ⟨input, found, checked⟩ := ih read later
      exact ⟨input, by simp [found], checked⟩

private theorem contribution_subcell_bound (geometry : Projection) (intensive : Bool) (weights : Coefficients)
    (donors : List DonorResponse) (donorComputed : donorResponses? geometry intensive weights = some donors)
    (value : DonorValue) {contribution : ℚ × ℚ} (checked : modeContribution? donors value = some contribution)
    (deviation : OverlapDeviation) (admissible : DonorAdmissible geometry value deviation) :
    |donorShift geometry (receiverCoefficients geometry intensive weights) value deviation| ≤
      (contribution.2 : ℝ) := by
  unfold modeContribution? at checked
  obtain ⟨response, selected, issued⟩ := Option.bind_eq_some_iff.mp checked
  have responseName : response.name = value.name := by
    simpa only [beq_iff_eq] using List.find?_some selected
  have contributionValue : (response.mean * value.center, response.subcell * value.deviation) = contribution :=
    Option.some.inj issued
  unfold donorResponses? at donorComputed
  obtain ⟨support, _, checkedSupport⟩ := selected_mapM_input _ geometry.donors donorComputed
    (List.mem_of_find?_eq_some selected)
  unfold donorResponse? at checkedSupport
  obtain ⟨pieces, fromOverlay, next⟩ := Option.bind_eq_some_iff.mp checkedSupport
  obtain ⟨radius, assessed, result⟩ := Option.bind_eq_some_iff.mp next
  have emitted := Option.some.inj result
  have supportName : support.name = value.name := by
    rw [← emitted] at responseName
    exact responseName
  have supportRadius : radius = response.subcell := by rw [← emitted]
  rw [supportName] at fromOverlay
  let normalized := receiverCoefficients geometry intensive weights
  let rows := donorOverlapRows geometry value.name
  let actual := realizedPieces normalized rows (deviation value.name)
  have exactPieces : pieces = pairs actual := computedPieces_eq normalized rows (deviation value.name) fromOverlay
  have conserved : donorIntegral actual = 0 := by
    simpa [actual, realizedPieces, donorIntegral, List.map_map, Function.comp_def, rows] using admissible.2
  have bounded (piece : RealPiece) (used : piece ∈ actual) : |piece.average| ≤ (value.deviation : ℝ) := by
    unfold actual realizedPieces at used
    obtain ⟨row, onDonor, same⟩ := List.mem_map.mp used
    rw [← same]
    exact admissible.1 row onDonor
  rw [exactPieces] at assessed
  rw [← contributionValue]
  change |weightedIntegral actual| ≤ (↑(response.subcell * value.deviation) : ℝ)
  rw [← supportRadius, Rat.cast_mul]
  exact zeroIntegralSupport_real support.volume radius (value.deviation : ℝ) actual assessed bounded conserved

private theorem projectedSum_bound (geometry : Projection) (intensive : Bool) (weights : Coefficients)
    (donors : List DonorResponse) (computed : donorResponses? geometry intensive weights = some donors)
    (values : List DonorValue) {contributions : List (ℚ × ℚ)}
    (projected : values.mapM (modeContribution? donors) = some contributions)
    (deviation : OverlapDeviation) (admissible : AdmissibleSubcells geometry values deviation) :
    |subcellShift geometry intensive weights values deviation| ≤ ((contributions.map Prod.snd).sum : ℝ) := by
  induction values generalizing contributions with
  | nil =>
    have empty : contributions = [] := by simpa using projected.symm
    simp [subcellShift, empty]
  | cons value rest ih =>
    rw [List.mapM_cons] at projected
    obtain ⟨head, first, next⟩ := Option.bind_eq_some_iff.mp projected
    obtain ⟨tail, later, result⟩ := Option.bind_eq_some_iff.mp next
    have same : head :: tail = contributions := Option.some.inj result
    have headBound := contribution_subcell_bound geometry intensive weights donors computed value first deviation
      (admissible value (by simp))
    have tailBound := ih later (fun other used => admissible other (by simp [used]))
    rw [← same]
    have both := (abs_add_le (donorShift geometry (receiverCoefficients geometry intensive weights) value deviation)
      (subcellShift geometry intensive weights rest deviation)).trans (add_le_add headBound tailBound)
    simpa only [subcellShift, List.map_cons, List.sum_cons, Rat.cast_add] using both

/-- Acceptance of the actual per-mode projection calculation supplies the
aggregate subcell radius for every admissible real perturbation of its
published overlap averages. -/
theorem projectMode_subcell_abs_le (geometry : Projection) (intensive : Bool) (weights : Coefficients)
    (donors : List DonorResponse) (donorComputed : donorResponses? geometry intensive weights = some donors)
    (values : List DonorValue) {result : ModeArithmetic}
    (checked : projectMode? donors values = some result)
    (deviation : OverlapDeviation) (admissible : AdmissibleSubcells geometry values deviation) :
    |subcellShift geometry intensive weights values deviation| ≤ (result.subcell : ℝ) := by
  unfold projectMode? at checked
  obtain ⟨contributions, projected, finish⟩ := Option.bind_eq_some_iff.mp checked
  have same : ModeArithmetic.mk (contributions.map Prod.fst).sum (contributions.map Prod.snd).sum = result :=
    Option.some.inj finish
  rw [← same]
  exact projectedSum_bound geometry intensive weights donors donorComputed values projected deviation admissible

#print axioms zeroIntegralSupport_real
#print axioms projectMode_subcell_abs_le

end
end SciCert.FEM.SpacetimeSubcellSoundness
