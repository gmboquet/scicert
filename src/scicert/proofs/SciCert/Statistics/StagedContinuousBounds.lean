import SciCert.Statistics.ContinuousForwardOriginals

/-!
Arithmetic and coverage lemmas for a continuous, piecewise quadratic state.
Each stage carries forward its predecessor's final state. A probe uses the
same nuisance coordinates for its age, rate and calibration. The projected
enclosure must retain the mixed forcing-age and quadratic remainder bounds.
-/
namespace SciCert.Statistics.StagedContinuousBounds

open ContinuousForwardOriginals (reference_channel_enclosed exact_channel_iff target_remainder_exists)

noncomputable def stageState (initial rate curvature start time : ℝ) : ℝ :=
  initial + rate * (time - start) + curvature * (time - start)^2

theorem stage_join (initial rate curvature start boundary nextRate nextCurvature : ℝ) :
    stageState (stageState initial rate curvature start boundary) nextRate nextCurvature boundary boundary =
      stageState initial rate curvature start boundary := by
  simp [stageState]

def Contiguous (start finish : ℝ) : List (ℝ × ℝ) → Prop
  | [] => start = finish
  | stage :: rest => start = stage.1 ∧ stage.1 ≤ stage.2 ∧ Contiguous stage.2 finish rest

/-- A contiguous nonempty roster covers both ends and every intervening age. -/
theorem closed_stage_cover {start finish age : ℝ} {stages : List (ℝ × ℝ)}
    (h : Contiguous start finish stages) (nonempty : stages ≠ [])
    (left : start ≤ age) (right : age ≤ finish) :
    ∃ range ∈ stages, range.1 ≤ age ∧ age ≤ range.2 := by
  induction stages generalizing start with
  | nil => exact False.elim (nonempty rfl)
  | cons stage rest ih =>
    change start = stage.1 ∧ stage.1 ≤ stage.2 ∧ Contiguous stage.2 finish rest at h
    by_cases inside : age ≤ stage.2
    · exact ⟨stage, List.mem_cons_self, h.1 ▸ left, inside⟩
    · have before : stage.2 < age := lt_of_not_ge inside
      have more : rest ≠ [] := by
        intro empty
        subst rest
        have endEq : stage.2 = finish := h.2.2
        have right' : age ≤ stage.2 := by simpa only [endEq] using right
        exact (not_lt_of_ge right') before
      obtain ⟨range, member, lo, hi⟩ := ih h.2.2 more before.le
      exact ⟨range, List.mem_cons_of_mem stage member, lo, hi⟩

/-- Select the closed cell for each registered probe while keeping its
shared nuisance assignment fixed throughout the roster. -/
theorem shared_stage_choices {Probe Stage Coordinates : Type} (point : Coordinates)
    (probes : List Probe) (stages : List Stage) (fits : Coordinates → Probe → Stage → Prop)
    (cover : ∀ probe ∈ probes, ∃ stage ∈ stages, fits point probe stage) :
    ∃ choices, List.Forall₂ (fun probe stage => stage ∈ stages ∧ fits point probe stage) probes choices := by
  induction probes with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons probe rest ih =>
    obtain ⟨stage, member, matched⟩ := cover probe List.mem_cons_self
    obtain ⟨choices, tail⟩ := ih (fun p member => cover p (List.mem_cons_of_mem probe member))
    exact ⟨stage :: choices, List.Forall₂.cons ⟨member, matched⟩ tail⟩

/-- The cross term of the affine-forcing and elapsed-age product is
bounded on the same point, without a probabilistic assumption. -/
theorem forcing_age_product_bound (rate elapsed rateCenter timeCenter rateRadius timeRadius : ℝ)
    (hRate : |rate - rateCenter| ≤ rateRadius) (hTime : |elapsed - timeCenter| ≤ timeRadius) :
    |rate * elapsed - (rateCenter * elapsed + timeCenter * (rate - rateCenter))| ≤ rateRadius * timeRadius := by
  rw [show rate * elapsed - (rateCenter * elapsed + timeCenter * (rate - rateCenter)) =
        (rate - rateCenter) * (elapsed - timeCenter) by ring, abs_mul]
  exact mul_le_mul hRate hTime (abs_nonneg _) ((abs_nonneg _).trans hRate)

/-- Centering the affine approximation makes the quadratic residual lie
in a symmetric interval. At a fixed age the radius is zero. -/
theorem centered_quadratic_bound (curvature elapsed center radius : ℝ)
    (time : |elapsed - center| ≤ radius) :
    |curvature * elapsed^2 -
      (curvature * (radius^2 / 2 - center^2) + 2 * curvature * center * elapsed)|
        ≤ |curvature| * (radius^2 / 2) := by
  have squares : (elapsed - center)^2 ≤ radius^2 := by
    have absolute := pow_le_pow_left₀ (abs_nonneg (elapsed - center)) time 2
    simpa only [sq_abs] using absolute
  have remainder : |(elapsed - center)^2 - radius^2 / 2| ≤ radius^2 / 2 := by
    apply abs_le.mpr
    exact ⟨by linarith [sq_nonneg (elapsed - center)], by linarith⟩
  rw [show curvature * elapsed^2 -
      (curvature * (radius^2 / 2 - center^2) + 2 * curvature * center * elapsed) =
      curvature * ((elapsed - center)^2 - radius^2 / 2) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left remainder (abs_nonneg _)

theorem staged_error_bound (rate curvature elapsed rateCenter timeCenter rateRadius timeRadius structural residual : ℝ)
    (hRate : |rate - rateCenter| ≤ rateRadius) (hTime : |elapsed - timeCenter| ≤ timeRadius)
    (hStructural : |residual| ≤ structural) :
    let nominal := rateCenter * elapsed + timeCenter * (rate - rateCenter) +
      (curvature * (timeRadius^2 / 2 - timeCenter^2) + 2 * curvature * timeCenter * elapsed)
    |rate * elapsed + curvature * elapsed^2 + residual - nominal| ≤
      rateRadius * timeRadius + |curvature| * (timeRadius^2 / 2) + structural := by
  dsimp
  let linear := rate * elapsed - (rateCenter * elapsed + timeCenter * (rate - rateCenter))
  let quadratic := curvature * elapsed^2 -
      (curvature * (timeRadius^2 / 2 - timeCenter^2) + 2 * curvature * timeCenter * elapsed)
  have combined :=
    add_le_add (add_le_add (forcing_age_product_bound _ _ _ _ _ _ hRate hTime)
      (centered_quadratic_bound curvature elapsed timeCenter timeRadius hTime)) hStructural
  change |linear| + |quadratic| + |residual| ≤ _ at combined
  rw [show rate * elapsed + curvature * elapsed^2 + residual -
      (rateCenter * elapsed + timeCenter * (rate - rateCenter) +
        (curvature * (timeRadius^2 / 2 - timeCenter^2) + 2 * curvature * timeCenter * elapsed)) =
      linear + quadratic + residual by dsimp [linear, quadratic]; ring]
  exact (abs_add_le _ _).trans ((add_le_add_right (abs_add_le linear quadratic) _).trans combined)

/-- One target remainder is enough for projection. Every reading uses the
same point as the target, while its deterministic error bound widens its row. -/
theorem common_point_enclosure {Coordinate Reading : Type} (point : Coordinate)
    (readings : List Reading)
    (nominalTarget actualTarget : Coordinate → ℝ) (targetRadius : ℝ)
    (base lo hi radius : Reading → ℝ) (shift observed : Reading → Coordinate → ℝ)
    (targetError : |actualTarget point - nominalTarget point| ≤ targetRadius)
    (readingError : ∀ r ∈ readings, |observed r point - (base r + shift r point)| ≤ radius r)
    (boundedReading : ∀ r ∈ readings, lo r ≤ observed r point ∧ observed r point ≤ hi r) :
    ∃ remainder : ℝ, (-1 : ℝ) ≤ remainder ∧ remainder ≤ 1 ∧
      nominalTarget point + targetRadius * remainder = actualTarget point ∧
      (∀ r ∈ readings, shift r point ≤ hi r + radius r - base r ∧
        -shift r point ≤ base r - lo r + radius r) := by
  obtain ⟨remainder, lower, upper, value⟩ := target_remainder_exists _ _ _ targetError
  exact ⟨remainder, lower, upper, value, fun r member =>
    reference_channel_enclosed _ _ _ _ _ _ (readingError r member) (boundedReading r member)⟩

/-- At zero radius the same rows are also sufficient for the original readings. -/
theorem common_point_exact_readings {Coordinate Reading : Type} (point : Coordinate)
    (readings : List Reading) (base lo hi : Reading → ℝ) (shift observed : Reading → Coordinate → ℝ)
    (exactReading : ∀ r ∈ readings, |observed r point - (base r + shift r point)| ≤ 0) :
    (∀ r ∈ readings, shift r point ≤ hi r - base r ∧ -shift r point ≤ base r - lo r) ↔
      (∀ r ∈ readings, lo r ≤ observed r point ∧ observed r point ≤ hi r) := by
  exact ⟨fun h r member => (exact_channel_iff _ _ _ _ _ (exactReading r member)).mp (h r member),
         fun h r member => (exact_channel_iff _ _ _ _ _ (exactReading r member)).mpr (h r member)⟩

end SciCert.Statistics.StagedContinuousBounds
