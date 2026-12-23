import SciCert.Statistics.StagedContinuousPhysical

/-! A valid physical history maps into the affine cell image. When all
response radii are zero, an affine point also gives a compatible original
history at the same physical coordinates. -/
namespace SciCert.Statistics.StagedContinuousAttainment

open AffineFeasibility (entry)
open ContinuousForwardOriginals (target_remainder_exists)
open StagedContinuousOriginals (Trajectory)
open StagedContinuousStudy (NamedRow World)
open StagedContinuousPhases (FitsNamed Leaf satisfies_age_rows)
open StagedContinuousCandidate (Cell FittedReduction ProbeReduction noError noError_zero)
open StagedContinuousCoordinates (RowIndependent value_with_remainder satisfies_reading_rows
  fits_append fits_flatMap replace_remainder_rows)
open StagedContinuousPhysical (Acquires FitsReading Represents LinkedCell acquires_iff response_error sample)
open StagedContinuousProjection (Attains CellReport)
open StagedContinuousCell (target_objective_value)

private theorem physical_age {t : Trajectory} {r : FittedReduction} {x : Fin t.dimension → ℝ}
    (link : Represents r.response t r.original.probe) :
    r.original.probe.age.value (Fin.snoc x 0) = r.original.probe.age.value x := by
  obtain ⟨equal, _, _, _, _, free, _, _, _⟩ := link
  rw [← equal]
  exact value_with_remainder _ x 0 free

private theorem reading_in_rows {t : Trajectory} {r : FittedReduction} {rows : List NamedRow}
    {x : Fin t.dimension → ℝ} (link : Represents r.response t r.original.probe)
    (checked : r.response.Checked (t.dimension + 1) rows) (prior : FitsNamed rows (Fin.snoc x 0))
    (fits : FitsReading t r.original x) : FitsNamed (r.rows (t.dimension + 1)) (Fin.snoc x 0) := by
  unfold FittedReduction.rows
  rw [fits_append, satisfies_age_rows, satisfies_reading_rows, physical_age link]
  refine ⟨fits.1, ?_⟩
  obtain ⟨observed, lo, hi, actual⟩ := fits.2
  obtain ⟨residual, bounded, evaluated⟩ := (acquires_iff link checked prior observed).mp actual
  have error := response_error link checked prior bounded
  rw [evaluated] at error
  exact ⟨by linarith only [lo, (abs_le.mp error).2], by linarith only [hi, (abs_le.mp error).1]⟩

private theorem exact_sample {t : Trajectory} {probe : StagedContinuousOriginals.Probe}
    {r : ProbeReduction} {rows : List NamedRow} {x : Fin t.dimension → ℝ}
    (link : Represents r t probe) (checked : r.Checked (t.dimension + 1) rows)
    (prior : FitsNamed rows (Fin.snoc x 0))
    (zero : noError (r.enclosure (t.dimension + 1)) = true) :
    |(0 : ℝ)| ≤ (r.probe.structuralError : ℝ) ∧
      sample (t := t) r x 0 = (r.enclosure (t.dimension + 1)).nominal.value (Fin.snoc x 0) := by
  obtain ⟨radius, structural⟩ := noError_zero _ zero
  change r.probe.structuralError = 0 at structural
  have bounded : |(0 : ℝ)| ≤ (r.probe.structuralError : ℝ) := by simp [structural]
  have error := response_error link checked prior bounded
  simp only [radius, Rat.cast_zero] at error
  exact ⟨bounded, sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm error (abs_nonneg _)))⟩

private theorem exact_reading_of_rows {t : Trajectory} {r : FittedReduction} {rows : List NamedRow}
    {x : Fin t.dimension → ℝ} (link : Represents r.response t r.original.probe)
    (checked : r.response.Checked (t.dimension + 1) rows) (prior : FitsNamed rows (Fin.snoc x 0))
    (zero : noError (r.response.enclosure (t.dimension + 1)) = true)
    (fits : FitsNamed (r.rows (t.dimension + 1)) (Fin.snoc x 0)) : FitsReading t r.original x := by
  unfold FittedReduction.rows at fits
  rw [fits_append, satisfies_age_rows, satisfies_reading_rows, physical_age link] at fits
  have radius := (noError_zero _ zero).1
  have observed := fits.2
  simp only [radius, Rat.cast_zero, sub_zero, add_zero] at observed
  obtain ⟨residual, exactValue⟩ := exact_sample link checked prior zero
  exact ⟨fits.1, _, observed.1, observed.2,
    (acquires_iff link checked prior _).mpr ⟨0, residual, exactValue⟩⟩

def PhysicalAttains (world : World) (rows : List NamedRow) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ x : Fin world.trajectory.dimension → ℝ, FitsNamed rows (Fin.snoc x 0) ∧
    Acquires world.trajectory world.target x y ∧
    (conditioned = true → ∀ reading ∈ world.fitted, FitsReading world.trajectory reading.2 x)

private theorem linked_rows_free {world : World} {leaf : Leaf} (c : LinkedCell world leaf)
    (conditioned : Bool) :
    ∀ row ∈ c.verified.cell.report.rows conditioned, RowIndependent world.trajectory.dimension row.row := by
  cases conditioned
  · exact c.links.priorIndependent
  · exact c.links.conditionedIndependent

theorem fitted_coordinates {world : World} {leaf : Leaf} (c : LinkedCell world leaf)
    (x : Fin world.trajectory.dimension → ℝ) (available : FitsNamed leaf.rows (Fin.snoc x 0))
    (reading : ∀ item ∈ world.fitted, FitsReading world.trajectory item.2 x) :
    FitsNamed c.verified.cell.report.conditioned (Fin.snoc x 0) := by
  have prior : FitsNamed c.verified.cell.report.prior (Fin.snoc x 0) := by
    rw [c.links.prior]
    exact available
  rw [c.links.conditioned, fits_append, fits_flatMap]
  refine ⟨prior, fun r used => ?_⟩
  have member : (r.name, r.original) ∈ world.fitted := by
    rw [← c.links.roster]
    exact List.mem_map.mpr ⟨r, used, rfl⟩
  exact reading_in_rows (c.links.channels r used) (c.verified.checked.2.1 r used) prior
    (reading _ member)

theorem cell_encloses {world : World} {leaf : Leaf} (c : LinkedCell world leaf)
    (conditioned : Bool) (y : ℝ) :
    PhysicalAttains world leaf.rows conditioned y →
      Attains (d := world.trajectory.dimension + 1) (c.verified.cell.report.rows conditioned)
        c.verified.cell.report.objective y := by
  rintro ⟨x, physicalPrior, physicalTarget, physicalReadings⟩
  let n := world.trajectory.dimension
  let cell := c.verified.cell
  have prior : FitsNamed cell.report.prior (Fin.snoc x 0) := by
    rw [c.links.prior]
    exact physicalPrior
  obtain ⟨residual, bounded, evaluated⟩ :=
    (acquires_iff c.links.target c.verified.checked.1 prior y).mp physicalTarget
  have error := response_error c.links.target c.verified.checked.1 prior bounded
  rw [evaluated] at error
  obtain ⟨u, lo, hi, value⟩ := target_remainder_exists _ _ _ error
  have fitted : FitsNamed (cell.report.rows conditioned) (Fin.snoc x 0) := by
    cases conditioned
    · exact prior
    · exact fitted_coordinates c x physicalPrior (physicalReadings rfl)
  refine ⟨Fin.snoc x u, replace_remainder_rows _ (linked_rows_free c conditioned) fitted (abs_le.mpr ⟨lo, hi⟩), ?_⟩
  rw [c.links.objective, target_objective_value]
  exact value

theorem cell_attains_exactly {world : World} {leaf : Leaf} (c : LinkedCell world leaf)
    (conditioned : Bool) (y : ℝ)
    (exactCell : c.verified.cell.exact (world.trajectory.dimension + 1) = true) :
    Attains (d := world.trajectory.dimension + 1) (c.verified.cell.report.rows conditioned)
      c.verified.cell.report.objective y ↔ PhysicalAttains world leaf.rows conditioned y := by
  refine ⟨?_, cell_encloses c conditioned y⟩
  rintro ⟨z, fitted, objective⟩
  let n := world.trajectory.dimension
  let cell := c.verified.cell
  let x : Fin n → ℝ := Fin.init z
  let u := z (Fin.last n)
  have split : Fin.snoc x u = z := Fin.snoc_init_self z
  have projected : FitsNamed (cell.report.rows conditioned) (Fin.snoc x 0) := by
    apply replace_remainder_rows _ (linked_rows_free c conditioned) (old := u)
    · rw [split]
      exact fitted
    · simp
  have prior : FitsNamed cell.report.prior (Fin.snoc x 0) := by
    cases conditioned
    · exact projected
    · change FitsNamed cell.report.conditioned (Fin.snoc x 0) at projected
      rw [c.links.conditioned, fits_append] at projected
      exact projected.1
  obtain ⟨targetZero, readingsZero⟩ := Bool.and_eq_true.mp exactCell
  obtain ⟨targetResidual, targetEquals⟩ :=
    exact_sample c.links.target c.verified.checked.1 prior targetZero
  have radius := (noError_zero _ targetZero).1
  have targetValue : sample (t := world.trajectory) cell.target x 0 = y := by
    rw [← split, c.links.objective, target_objective_value, radius, Rat.cast_zero, zero_mul, add_zero] at objective
    exact targetEquals.trans objective
  refine ⟨x, ?_, (acquires_iff c.links.target c.verified.checked.1 prior y).mpr
    ⟨0, targetResidual, targetValue⟩, ?_⟩
  · rw [← c.links.prior]
    exact prior
  · intro enabled reading used
    subst conditioned
    rw [← c.links.roster] at used
    obtain ⟨r, member, rfl⟩ := List.mem_map.mp used
    change FitsNamed cell.report.conditioned (Fin.snoc x 0) at projected
    rw [c.links.conditioned, fits_append, fits_flatMap] at projected
    exact exact_reading_of_rows (c.links.channels r member) (c.verified.checked.2.1 r member) prior
      (List.all_eq_true.mp readingsZero r member) (projected.2 r member)

#print axioms cell_encloses
#print axioms cell_attains_exactly
end SciCert.Statistics.StagedContinuousAttainment
