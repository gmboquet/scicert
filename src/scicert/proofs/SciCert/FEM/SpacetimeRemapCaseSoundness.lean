import SciCert.FEM.SpacetimeFieldIntegral
import SciCert.FEM.SpacetimeOverlayRealization
import SciCert.FEM.SpacetimeRemapUncertaintySource
import SciCert.FEM.SpacetimeSurrogateSoundness

/-! Convert a successful original-input replay into a theorem for each
retained continuous mode and functional. Separate shared donor-mean noise
from the physical, donor-wise zero-integral overlap averages. -/
namespace SciCert.FEM.SpacetimeRemapCaseSoundness

open SciCert.FEM.SpacetimeRemapUncertainty (Band DonorValue ModeArithmetic Response errorBand projectMode?)
open SciCert.FEM.SpacetimeRemapUncertaintySource
  (CheckedContinuousCase CheckedPointMeanCase ContinuousRole FunctionalWitness enlargeReference sharedRadius)
open SciCert.FEM.SpacetimeBernsteinSoundness (OriginalInside)
open SciCert.FEM.SpacetimeSurrogateSoundness
  (Encloses checkedAssessment_range donorProjectionValue encloses_absolute)
open SciCert.FEM.SpacetimeSubcellSoundness
  (AdmissibleSubcells OverlapDeviation projectMode_subcell_abs_le subcellShift)
open SciCert.FEM.SpacetimeFieldIntegral
  (OverlapRealization AdmissibleResidualField overlapAverage overlapAverage_admissible
    physicalSubcellShift subcellShift_eq_physical)
open SciCert.FEM.SpacetimeOverlayGeometry (Position)
open SciCert.FEM.SpacetimeOverlaySource (CheckedPartitions geometry? checkedPartitions? checkedPartitions_decoded)
open SciCert.FEM.SpacetimeOverlayRealization
  (original_overlap_realization_of_accept realization_of_checked_partitions)
open MeasureTheory (Measure volume)

noncomputable section

abbrev Responses := List (String × Response)

def sharedShift (responses : Responses) (noise : String → ℝ) : ℝ :=
  (responses.map fun row => (row.2.signed : ℝ) * noise row.1).sum

def UnitNoise (responses : Responses) (noise : String → ℝ) : Prop :=
  ∀ row ∈ responses, |noise row.1| ≤ 1

theorem sharedShift_abs_le (responses : Responses) (noise : String → ℝ)
    (admissible : UnitNoise responses noise) :
    |sharedShift responses noise| ≤ (sharedRadius responses : ℝ) := by
  induction responses with
  | nil => simp [sharedShift, sharedRadius]
  | cons row rest ih =>
    have head : |(row.2.signed : ℝ) * noise row.1| ≤ ((abs row.2.signed : ℚ) : ℝ) := by
      have bound := admissible row (by simp)
      rw [abs_mul]
      simpa only [Rat.cast_abs, mul_one] using
        mul_le_mul_of_nonneg_left bound (abs_nonneg (row.2.signed : ℝ))
    have tail := ih (fun selected used => admissible selected (by simp [used]))
    have both := (abs_add_le ((row.2.signed : ℝ) * noise row.1) (sharedShift rest noise)).trans
      (add_le_add head tail)
    simpa only [sharedShift, sharedRadius, List.map_cons, List.sum_cons, Rat.cast_add] using both

/-- The requested shared response is one signed linear combination of a
single latent value per channel. Enlarge only after taking that response. -/
theorem enlargeReference_range (range : Band) (responses : Responses) (center residual : ℝ) (subcell : ℚ)
    (noise : String → ℝ) (within : Encloses range center) (admissible : UnitNoise responses noise)
    (subcellBound : |residual| ≤ (subcell : ℝ)) :
    Encloses (enlargeReference range responses subcell) (center + (sharedShift responses noise + residual)) := by
  have errors : |sharedShift responses noise + residual| ≤ (↑(sharedRadius responses + subcell) : ℝ) := by
    rw [Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (sharedShift_abs_le responses noise admissible) subcellBound)
  have both := abs_le.mp errors
  unfold enlargeReference Encloses
  exact ⟨by simpa only [Rat.cast_sub, sub_eq_add_neg, Rat.cast_add, Rat.cast_neg] using add_le_add within.1 both.1,
    by simpa only [Rat.cast_add] using add_le_add within.2 both.2⟩

/-- The mapped enclosure gives both endpoints of the original candidate's
absolute-error interval, including a lower bound when the candidate lies
outside the entire mapped mode. -/
theorem mappedError_range (mapped : Band) (candidate : ℚ) (value : ℝ)
    (within : Encloses mapped value) : Encloses (errorBand candidate mapped) |value - (candidate : ℝ)| := by
  have relative : Encloses (mapped.1 - candidate, mapped.2 - candidate) (value - (candidate : ℝ)) :=
    ⟨by simpa only [Rat.cast_sub] using sub_le_sub_right within.1 (candidate : ℝ),
      by simpa only [Rat.cast_sub] using sub_le_sub_right within.2 (candidate : ℝ)⟩
  have fromLeft : (mapped.1 : ℝ) - (candidate : ℝ) ≤ |value - (candidate : ℝ)| :=
    (sub_le_sub_right within.1 (candidate : ℝ)).trans (le_abs_self _)
  have fromRight : (candidate : ℝ) - (mapped.2 : ℝ) ≤ |value - (candidate : ℝ)| := by
    calc
      _ ≤ (candidate : ℝ) - value := sub_le_sub_left within.2 (candidate : ℝ)
      _ = -(value - (candidate : ℝ)) := by ring
      _ ≤ _ := neg_le_abs _
  exact ⟨by simpa only [errorBand, Rat.cast_max, Rat.cast_sub, Rat.cast_zero] using
      max_le (abs_nonneg (value - (candidate : ℝ))) (max_le fromLeft fromRight),
    by simpa only [errorBand] using encloses_absolute _ _ relative⟩

/-- Real meaning of one checked entry. Both model responses use the original
box and donor sensitivities, followed by the original shared error law. -/
def CaseRange (entry : CheckedContinuousCase) : Prop :=
  ∀ point : String → ℝ, OriginalInside entry.model.pair.box point →
    let ref := donorProjectionValue point entry.model.pair.reference entry.projection.donors
    let surrogate := donorProjectionValue point entry.model.pair.surrogate entry.projection.donors
    Encloses entry.ranges.reference ref ∧
    Encloses entry.ranges.surrogate surrogate ∧
    Encloses entry.ranges.discrepancy (ref - surrogate) ∧
    |ref - surrogate| ≤
      (↑(max (abs entry.ranges.discrepancy.1) (abs entry.ranges.discrepancy.2)) : ℝ) ∧
    ∀ noise : String → ℝ, UnitNoise entry.projection.responses noise →
      ∀ deviation : OverlapDeviation, AdmissibleSubcells entry.projection.geometry entry.model.values deviation →
        let residual := subcellShift entry.projection.geometry entry.projection.intensive entry.projection.weights
          entry.model.values deviation
        let value := ref + (sharedShift entry.projection.responses noise + residual)
        Encloses entry.mapped value ∧ Encloses (errorBand entry.candidate entry.mapped) |value - (entry.candidate : ℝ)|

theorem checkedCase_range (entry : CheckedContinuousCase) : CaseRange entry := by
  intro point inside
  dsimp only
  obtain ⟨reference, surrogate, discrepancy, magnitude⟩ := checkedAssessment_range
    entry.bits entry.model.pair entry.projection.donors entry.assessment point inside entry.checkedRanges
  refine ⟨reference, surrogate, discrepancy, magnitude, ?_⟩
  intro noise admissible deviation bounded
  let projection := entry.projection
  let residual := subcellShift projection.geometry projection.intensive projection.weights entry.model.values deviation
  have subcellBound : |residual| ≤ (entry.arithmetic.subcell : ℝ) :=
    projectMode_subcell_abs_le projection.geometry projection.intensive projection.weights projection.donors
      projection.computedDonors entry.model.values entry.computedArithmetic deviation bounded
  have mapped := enlargeReference_range entry.ranges.reference projection.responses _ residual entry.arithmetic.subcell
    noise reference admissible subcellBound
  exact ⟨mapped, mappedError_range entry.mapped entry.candidate _ mapped⟩

/-- The mapped bounds for a donor residual field on a given realization. -/
def RealizedPhysicalCaseRange (entry : CheckedContinuousCase) {α : Type} [MeasurableSpace α] {μ : Measure α}
    (realization : OverlapRealization μ entry.projection.geometry) : Prop :=
  ∀ residual : String → α → ℝ, AdmissibleResidualField realization entry.model.values residual →
    ∀ point : String → ℝ, OriginalInside entry.model.pair.box point →
    ∀ noise : String → ℝ, UnitNoise entry.projection.responses noise →
      let ref := donorProjectionValue point entry.model.pair.reference entry.projection.donors
      let shift := physicalSubcellShift realization entry.projection.intensive entry.projection.weights
        entry.model.values residual
      let value := ref + (sharedShift entry.projection.responses noise + shift)
      Encloses entry.mapped value ∧ Encloses (errorBand entry.candidate entry.mapped) |value - (entry.candidate : ℝ)|

def PhysicalCaseRange (entry : CheckedContinuousCase) : Prop :=
  ∀ {α : Type} [MeasurableSpace α] {μ : Measure α},
    ∀ realization : OverlapRealization μ entry.projection.geometry, RealizedPhysicalCaseRange entry realization

theorem checkedCase_physical_range (entry : CheckedContinuousCase) : PhysicalCaseRange entry := by
  intro α inst μ realization residual admissible point inside noise boundedNoise
  obtain ⟨_, _, _, _, mapped⟩ := checkedCase_range entry point inside
  have ranges := mapped noise boundedNoise (overlapAverage realization residual)
    (overlapAverage_admissible realization entry.model.values residual admissible)
  dsimp only at ranges ⊢
  rw [subcellShift_eq_physical realization entry.projection.intensive entry.projection.weights
    entry.model.values residual] at ranges
  exact ranges

private theorem physicalResidualBound {α : Type} [MeasurableSpace α] {μ : Measure α}
    (projection : FunctionalWitness) (values : List DonorValue) {arithmetic : ModeArithmetic}
    (computed : projectMode? projection.donors values = some arithmetic)
    (realization : OverlapRealization μ projection.geometry)
    (residual : String → α → ℝ) (admissible : AdmissibleResidualField realization values residual) :
    |physicalSubcellShift realization projection.intensive projection.weights values residual| ≤ (arithmetic.subcell : ℝ) := by
  have averages := overlapAverage_admissible realization values residual admissible
  have support := projectMode_subcell_abs_le projection.geometry projection.intensive projection.weights projection.donors
    projection.computedDonors values computed (overlapAverage realization residual) averages
  rwa [subcellShift_eq_physical realization projection.intensive projection.weights values residual] at support

/-- Isolate the reference and physical donor residual so a downstream
balance can replace the shared radius using the same signed channels. -/
theorem checkedCase_unshared_physical_range (entry : CheckedContinuousCase)
    {α : Type} [MeasurableSpace α] {μ : Measure α}
    (realization : OverlapRealization μ entry.projection.geometry)
    (residual : String → α → ℝ) (admissible : AdmissibleResidualField realization entry.model.values residual)
    (point : String → ℝ) (inside : OriginalInside entry.model.pair.box point) :
    let radius := sharedRadius entry.projection.responses
    Encloses (entry.mapped.1 + radius, entry.mapped.2 - radius)
      (donorProjectionValue point entry.model.pair.reference entry.projection.donors +
        physicalSubcellShift realization entry.projection.intensive entry.projection.weights entry.model.values residual) := by
  obtain ⟨reference, _, _, _, _⟩ := checkedCase_range entry point inside
  have support := physicalResidualBound entry.projection entry.model.values entry.computedArithmetic realization residual admissible
  obtain ⟨lower, upper⟩ := abs_le.mp support
  have sumLower := add_le_add reference.1 lower
  have sumUpper := add_le_add reference.2 upper
  simp only [Encloses, CheckedContinuousCase.mapped, enlargeReference, Rat.cast_add, Rat.cast_sub]
  exact ⟨by linarith only [sumLower], by linarith only [sumUpper]⟩

/-- The fixed donor means are read from the original field. Its physical
residual still varies within the registered zero-integral density envelope. -/
theorem checkedPointMean_unshared_physical_range (entry : CheckedPointMeanCase)
    {α : Type} [MeasurableSpace α] {μ : Measure α}
    (realization : OverlapRealization μ entry.projection.geometry)
    (residual : String → α → ℝ) (admissible : AdmissibleResidualField realization entry.field.values residual) :
    let radius := sharedRadius entry.projection.responses
    Encloses (entry.mapped.1 + radius, entry.mapped.2 - radius)
      ((entry.arithmetic.mapped : ℝ) +
        physicalSubcellShift realization entry.projection.intensive entry.projection.weights entry.field.values residual) := by
  have support := physicalResidualBound entry.projection entry.field.values entry.computedArithmetic realization residual admissible
  obtain ⟨lower, upper⟩ := abs_le.mp support
  simp only [Encloses, CheckedPointMeanCase.mapped, SciCert.FEM.SpacetimeRemapUncertainty.mappedBand,
    Prod.fst, Prod.snd, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

/-- For a case that uses the original accepted overlap projection, the
measurable realization follows from the original mesh checks. -/
theorem checkedCase_physical_range_on_original_mesh (entry : CheckedContinuousCase)
    {request domain source destination geometry : List UInt8} {limits : SciCert.Wire.Limits}
    {inputBits arithmeticBits : Nat} {requestPin domainPin sourcePin destinationPin : String}
    (accepted : SciCert.FEM.SpacetimeOverlaySource.evaluateOriginals request domain source destination geometry
      limits inputBits arithmeticBits requestPin domainPin sourcePin destinationPin = some ())
    (sameProjection : SciCert.Wire.Fields.decodeBytes (geometry? arithmeticBits requestPin) geometry limits =
      some entry.projection.geometry) :
    ∃ realization : OverlapRealization (volume : Measure Position) entry.projection.geometry,
      RealizedPhysicalCaseRange entry realization := by
  obtain ⟨checked, _, read, ⟨realization⟩⟩ := original_overlap_realization_of_accept accepted
  have same : checked.submitted = entry.projection.geometry := Option.some.inj (read.symm.trans sameProjection)
  let original : OverlapRealization (volume : Measure Position) entry.projection.geometry := same ▸ realization
  exact ⟨original, checkedCase_physical_range entry original⟩

/-- The retained cases are exact outputs of the selected original-byte
calculation, with one case for each required original role. -/
def OriginalCaseRanges (checked : Option (List CheckedContinuousCase))
    (registered : Option (List ContinuousRole)) : Prop :=
  ∃ cases, checked = some cases ∧ cases ≠ [] ∧
    registered = some (cases.map CheckedContinuousCase.role) ∧
      ∀ entry ∈ cases, CaseRange entry ∧ PhysicalCaseRange entry

end

/-- Perform one closed decision over the report checks and require the exact
nonempty original role inventory when selecting the continuous recipe. -/
def acceptContinuousCases (checked : Option (List CheckedContinuousCase))
    (registered : Option (List ContinuousRole)) : Option Unit :=
  match checked, registered with
  | some (first :: rest), some roles =>
    if (first :: rest).map CheckedContinuousCase.role = roles then some () else none
  | _, _ => none

theorem originalCaseRanges_of_accept {checked : Option (List CheckedContinuousCase)}
    {registered : Option (List ContinuousRole)}
    (accepted : acceptContinuousCases checked registered = some ()) : OriginalCaseRanges checked registered := by
  cases checked with
  | none => cases registered <;> simp [acceptContinuousCases] at accepted
  | some cases =>
    cases cases with
    | nil => cases registered <;> simp [acceptContinuousCases] at accepted
    | cons first rest =>
      cases registered with
      | none => simp [acceptContinuousCases] at accepted
      | some roles =>
        by_cases agrees : (first :: rest).map CheckedContinuousCase.role = roles
        · exact ⟨first :: rest, rfl, by simp, congrArg some agrees.symm,
            fun entry _ => ⟨checkedCase_range entry, checkedCase_physical_range entry⟩⟩
        · simp [acceptContinuousCases] at accepted
          exact False.elim (agrees accepted)

/-- Use the same checked original mesh realization for every registered
continuous case. The equality transports its type to the case projection. -/
def OriginalMeshCaseRanges (checked : Option (List CheckedContinuousCase))
    (registered : Option (List ContinuousRole)) (meshes : Option CheckedPartitions) : Prop :=
  ∃ mesh, meshes = some mesh ∧ ∃ meshAccepted : mesh.Accepted,
    ∃ cases, checked = some cases ∧ cases ≠ [] ∧
      registered = some (cases.map CheckedContinuousCase.role) ∧
      ∀ entry ∈ cases, CaseRange entry ∧
        ∃ same : mesh.submitted = entry.projection.geometry,
          RealizedPhysicalCaseRange entry (same ▸ realization_of_checked_partitions meshAccepted)

def acceptOriginalMeshCases (checked : Option (List CheckedContinuousCase))
    (registered : Option (List ContinuousRole)) (meshes : Option CheckedPartitions) : Option Unit :=
  match checked, meshes with
  | some cases, some mesh => do
    acceptContinuousCases (some cases) registered
    guard (cases.all fun entry => decide (mesh.submitted = entry.projection.geometry))
  | _, _ => none

private theorem original_mesh_case_checks {checked : Option (List CheckedContinuousCase)}
    {registered : Option (List ContinuousRole)} {meshes : Option CheckedPartitions}
    (accepted : acceptOriginalMeshCases checked registered meshes = some ()) :
    ∃ cases mesh, checked = some cases ∧ meshes = some mesh ∧
      acceptContinuousCases checked registered = some () ∧
      ∀ entry ∈ cases, mesh.submitted = entry.projection.geometry := by
  cases checked with
  | none => cases meshes <;> simp [acceptOriginalMeshCases] at accepted
  | some cases =>
    cases meshes with
    | none => simp [acceptOriginalMeshCases] at accepted
    | some mesh =>
      simp only [acceptOriginalMeshCases] at accepted
      obtain ⟨current, roles, matched⟩ := Option.bind_eq_some_iff.mp accepted
      cases current
      have allCases := (Option.guard_eq_some' ()).mp matched
      exact ⟨cases, mesh, rfl, rfl, roles,
        fun entry member => of_decide_eq_true (List.all_eq_true.mp allCases entry member)⟩

theorem continuousCases_of_originalMesh_accept {checked : Option (List CheckedContinuousCase)}
    {registered : Option (List ContinuousRole)} {meshes : Option CheckedPartitions}
    (accepted : acceptOriginalMeshCases checked registered meshes = some ()) : OriginalCaseRanges checked registered := by
  obtain ⟨_, _, _, _, roles, _⟩ := original_mesh_case_checks accepted
  exact originalCaseRanges_of_accept roles

theorem originalMeshCaseRanges_of_accept {checked : Option (List CheckedContinuousCase)}
    {registered : Option (List ContinuousRole)}
    {request domain source destination geometry : List UInt8} {limits : SciCert.Wire.Limits}
    {inputBits arithmeticBits : Nat} {requestPin domainPin sourcePin destinationPin : String}
    (accepted : acceptOriginalMeshCases checked registered
      (checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
        requestPin domainPin sourcePin destinationPin) = some ()) :
    OriginalMeshCaseRanges checked registered
      (checkedPartitions? request domain source destination geometry limits inputBits arithmeticBits
        requestPin domainPin sourcePin destinationPin) := by
  obtain ⟨cases, mesh, readCases, readMesh, roles, matched⟩ := original_mesh_case_checks accepted
  obtain ⟨reports, readReports, nonempty, registeredRoles, ranges⟩ := originalCaseRanges_of_accept roles
  have exactReports : cases = reports := Option.some.inj (readCases.symm.trans readReports)
  subst reports
  obtain ⟨_, _, _, _, meshAccepted⟩ := checkedPartitions_decoded readMesh
  refine ⟨mesh, readMesh, meshAccepted, cases, readCases, nonempty, registeredRoles, ?_⟩
  intro entry member
  obtain ⟨caseRange, physicalRange⟩ := ranges entry member
  let same := matched entry member
  let realization : OverlapRealization (volume : Measure Position) entry.projection.geometry :=
    same ▸ realization_of_checked_partitions meshAccepted
  exact ⟨caseRange, same, physicalRange realization⟩

#print axioms sharedShift_abs_le
#print axioms enlargeReference_range
#print axioms mappedError_range
#print axioms checkedCase_range
#print axioms checkedCase_physical_range
#print axioms checkedCase_unshared_physical_range
#print axioms checkedPointMean_unshared_physical_range
#print axioms checkedCase_physical_range_on_original_mesh
#print axioms originalCaseRanges_of_accept
#print axioms continuousCases_of_originalMesh_accept
#print axioms originalMeshCaseRanges_of_accept

end SciCert.FEM.SpacetimeRemapCaseSoundness
