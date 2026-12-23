import SciCert.UQ.CalibratedPosteriorMeasure
import SciCert.UQ.CalibratedPosteriorBounds

/-! Geometric order probabilities for a calibrated likelihood on a shared uniform prior.
A single cut separates the positive and nonpositive lag on all calibration cells.
The zero form retains all tie mass, while every other affine zero set is null. -/
namespace SciCert.UQ.CalibratedOrderMeasure

open AffinePolygonMoments (Form Band)
open AffineRegionBounds (domain realValue_continuous)
open AffineTriangleFan (Region)
open AffineEventIntegral (BandReplay)
open CalibratedPolygonPosterior
open CalibratedPosteriorBounds (Direction)
open CalibratedPosteriorMeasure (registeredLikelihood FittedReadings uniformPrior targetEvent
  datedSupport regionalIntegral regionalIntegral_support datedSupport_subset uniformPrior_integral)
open SciCert.FEM.SimplexIntegration (Coordinates)
open MeasureTheory Set

private inductive Part where | all | empty | nonpos | pos

private def Part.complement : Part → Part
  | .all => .empty
  | .empty => .all
  | .nonpos => .pos
  | .pos => .nonpos

private def part (d : Direction) (lag : Form) : Part :=
  match d with
  | .before => .pos
  | .after => if lag = ⟨0,0,0⟩ then .empty else .nonpos
  | .tie => if lag = ⟨0,0,0⟩ then .all else .empty

private def nonpositiveBand (base : Region) (lag : Form) : Band := (min 0 (base.extent lag).1, 0)

private def normalized (b : Band) (area : ℚ) : Band := (b.1 / area, b.2 / area)

private structure Split where
  evidence : Band
  nonpos : Band
  pos : Band

private def Split.get (s : Split) : Part → Band
  | .all => s.evidence
  | .empty => (0,0)
  | .nonpos => s.nonpos
  | .pos => s.pos

private def splitBands (cells : List CalibrationCellReplay) : Split :=
  ⟨replayTotals cells BandReplay.evidence, replayTotals cells BandReplay.event,
    replayTotals cells BandReplay.complement⟩

private def emptySplit : Split := ⟨(0,0),(0,0),(0,0)⟩

private def Split.add (a b : Split) : Split :=
  ⟨addBand a.evidence b.evidence, addBand a.nonpos b.nonpos, addBand a.pos b.pos⟩

private def Split.normalize (s : Split) (area : ℚ) : Split :=
  ⟨normalized s.evidence area, normalized s.nonpos area, normalized s.pos area⟩

private def replaySplit (base : Region) (registered : List Sensor) (lag : Form) : Option Split :=
  if 0 < base.integral [] then do
    let prepared ← registered.mapM (prepareSensor base)
    let plan := partitionCalibration prepared base
    let cells := plan.components.map (replayCalibrationCell ⟨lag,0,0⟩ (nonpositiveBand base lag))
    if plan.regions.all Region.verified &&
        cells.all (fun c => (c.lower.2 ++ c.upper.2).all Region.verified) then
      some (splitBands cells)
    else none
  else some emptySplit

private def regionalSplits (registered : List Sensor) (lag : Form) : List Region → Option Split
  | [] => some emptySplit
  | base :: rest => do
    let a ← replaySplit base registered lag
    let b ← regionalSplits registered lag rest
    return a.add b

private def agrees (m : Masses) (s : Split) (lag : Form) : Bool :=
  decide (m.evidence = s.evidence) && [Direction.before,.after,.tie].all fun d =>
    decide (d.part m = s.get (part d lag) ∧ d.other m = s.get (part d lag).complement)

/-- Check the sign split over the original dated regions, scaled once by the
unchanged physical prior area. A checked zero-area region contributes zero. -/
def checkRegions (domains : List Region) (area : ℚ) (registered : List Sensor) (lag : Form) (m : Masses) : Bool :=
  match regionalSplits registered lag domains with
  | none => false
  | some split => agrees m (split.normalize area) lag

def check (base : Region) (registered : List Sensor) (lag : Form) (m : Masses) : Bool :=
  checkRegions [base] (base.integral []) registered lag m

noncomputable section

private abbrev Lebesgue := (volume : Measure (Coordinates 2))

/-- The registration orients the lag so that a positive value means the first event is earlier. -/
def selection (d : Direction) (lag : Form) : Set (Coordinates 2) :=
  match d with
  | .before => {x | 0 < lag.realValue x}
  | .after => {x | lag.realValue x < 0}
  | .tie => {x | lag.realValue x = 0}

theorem selection_measurable (d : Direction) (lag : Form) : MeasurableSet (selection d lag) := by
  cases d with
  | before => exact (isOpen_lt continuous_const (realValue_continuous lag)).measurableSet
  | after => exact (isOpen_lt (realValue_continuous lag) continuous_const).measurableSet
  | tie => exact (isClosed_eq (realValue_continuous lag) continuous_const).measurableSet

private def Part.region (p : Part) (lag : Form) : Set (Coordinates 2) :=
  match p with
  | .all => univ
  | .empty => ∅
  | .nonpos => {x | lag.realValue x ≤ 0}
  | .pos => {x | 0 < lag.realValue x}

private theorem complement_region (p : Part) (lag : Form) :
    p.complement.region lag = (p.region lag)ᶜ := by
  cases p <;> ext x <;> simp [Part.region, Part.complement]

private theorem nonzero_ae (lag : Form) (nz : lag ≠ ⟨0,0,0⟩) :
    ∀ᵐ x ∂Lebesgue, lag.realValue x ≠ 0 := by
  by_cases varies : AffineRegionBounds.nonconstant lag = true
  · simpa only [Rat.cast_zero] using AffineRegionBounds.avoids_level lag 0 varies
  · have a : lag.first = 0 := by
      by_contra h
      exact varies (by simp [AffineRegionBounds.nonconstant,h])
    have b : lag.second = 0 := by
      by_contra h
      exact varies (by simp [AffineRegionBounds.nonconstant,h])
    have c : lag.base ≠ 0 := by
      intro eq
      apply nz
      cases lag
      simp_all
    have realNe : (lag.base : ℝ) ≠ 0 := by exact_mod_cast c
    exact Filter.Eventually.of_forall (fun x => by simp [Form.realValue,a,b,realNe])

private theorem selection_region (d : Direction) (lag : Form) :
    ∀ᵐ x ∂Lebesgue, x ∈ selection d lag ↔ x ∈ (part d lag).region lag := by
  by_cases zero : lag = ⟨0,0,0⟩
  · subst lag
    filter_upwards [] with x
    cases d <;> simp [selection,part,Part.region,Form.realValue]
  · filter_upwards [nonzero_ae lag zero] with x away
    cases d with
    | before => rfl
    | after =>
      simp only [selection,part,if_neg zero,Part.region,Set.mem_setOf_eq]
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h away⟩
    | tie => simp [selection,part,Part.region,zero,away]

private theorem indicator_integral_congr {μ : Measure (Coordinates 2)} {a b : Set (Coordinates 2)}
    (agree : ∀ᵐ x ∂μ, x ∈ a ↔ x ∈ b) (f : Coordinates 2 → ℝ) :
    (∫ x, a.indicator f x ∂μ) = ∫ x, b.indicator f x ∂μ := by
  apply integral_congr_ae
  filter_upwards [agree] with x same
  by_cases hx : x ∈ a
  · simp [hx,same.mp hx]
  · have outside : x ∉ b := fun h => hx (same.mpr h)
    simp [hx, outside]

private theorem normalized_inside {b : Band} {q : ℝ} {area : ℚ} (positive : 0 < area)
    (bound : ProxyCalibration.inside b q) :
    ProxyCalibration.inside (normalized b area) (q / (area : ℝ)) := by
  have nonneg : (0 : ℝ) ≤ (area : ℝ) := by exact_mod_cast positive.le
  simpa only [normalized,ProxyCalibration.inside,Rat.cast_div] using
    And.intro (div_le_div_of_nonneg_right bound.1 nonneg) (div_le_div_of_nonneg_right bound.2 nonneg)

private theorem split_sound (base : Region) (verified : base.verified = true)
    (registered : List Sensor) (lag : Form) (prepared : List (PreparedSensor base))
    (roster : registered.mapM (prepareSensor base) = some prepared)
    (widths : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (reading : String → Coordinates 2 → ℝ) (adopted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain base.rows)))
    (geometry : (partitionCalibration prepared base).regions.all Region.verified = true)
    (cellsOK : ((partitionCalibration prepared base).components.map
      (replayCalibrationCell ⟨lag,0,0⟩ (nonpositiveBand base lag))).all
        (fun c => (c.lower.2 ++ c.upper.2).all Region.verified) = true) :
    let cells := (partitionCalibration prepared base).components.map
      (replayCalibrationCell ⟨lag,0,0⟩ (nonpositiveBand base lag))
    ∀ p : Part, ProxyCalibration.inside ((splitBands cells).get p)
      (∫ x in domain base.rows, (p.region lag).indicator (registeredLikelihood registered reading) x) := by
  let response : Response := ⟨lag,0,0⟩
  let event := nonpositiveBand base lag
  let eventSet := targetEvent lag.realValue event
  let likelihood := registeredLikelihood registered reading
  let plan := partitionCalibration prepared base
  let cells := plan.components.map (replayCalibrationCell response event)
  have eventMeasurable : MeasurableSet eventSet :=
    ((isClosed_le continuous_const (realValue_continuous lag)).inter
      (isClosed_le (realValue_continuous lag) continuous_const)).measurableSet
  have source := preparedSensors_source base registered roster
  have truth := CalibratedPosteriorMeasure.replayCalibration_enclosed base prepared response event
    lag.realValue likelihood eventMeasurable
    (CalibratedPosteriorMeasure.registeredLikelihood_integrable base verified registered reading measured)
    (by intro x _; simp [response,Response.radius]) (List.all_eq_true.mp geometry)
    (fun cell member => List.all_eq_true.mp (List.all_eq_true.mp cellsOK _
      (List.mem_map.mpr ⟨cell,member,rfl⟩)))
    (fun cell member => by
      have model := CalibratedPosteriorMeasure.partitionCalibration_likelihood base prepared reading
        (by simpa only [source] using widths) (by simpa only [source] using adopted) cell member
      simpa only [source] using model)
  have same : ∀ᵐ x ∂(Lebesgue.restrict (domain base.rows)), x ∈ eventSet ↔ x ∈ Part.nonpos.region lag := by
    filter_upwards [Region.extent_ae verified lag] with x bounds
    change ((min 0 (base.extent lag).1 : ℚ) : ℝ) ≤ lag.realValue x ∧ lag.realValue x ≤ (0 : ℚ) ↔ _
    have cut : ((min 0 (base.extent lag).1 : ℚ) : ℝ) ≤ ((base.extent lag).1 : ℝ) := by
      exact_mod_cast (min_le_right 0 (base.extent lag).1)
    have lo := cut.trans bounds.1
    simp only [Rat.cast_zero,lo,true_and,Part.region,Set.mem_setOf_eq]
  have other : ∀ᵐ x ∂(Lebesgue.restrict (domain base.rows)), x ∈ eventSetᶜ ↔ x ∈ Part.pos.region lag := by
    filter_upwards [same] with x h
    change (x ∉ eventSet) ↔ 0 < lag.realValue x
    change x ∈ eventSet ↔ lag.realValue x ≤ 0 at h
    exact h.not.trans not_le
  have left := indicator_integral_congr same likelihood
  have right := indicator_integral_congr other likelihood
  dsimp only at truth
  change ProxyCalibration.inside (replayTotals cells BandReplay.evidence) _ ∧
    ProxyCalibration.inside (replayTotals cells BandReplay.event)
      (∫ x in domain base.rows, eventSet.indicator likelihood x) ∧
    ProxyCalibration.inside (replayTotals cells BandReplay.complement)
      (∫ x in domain base.rows, eventSetᶜ.indicator likelihood x) at truth
  rw [left,right] at truth
  dsimp only
  intro p
  cases p with
  | all =>
    simpa only [Part.region,Set.indicator_univ] using truth.1
  | empty => simp [Split.get,Part.region,ProxyCalibration.inside]
  | nonpos => exact truth.2.1
  | pos => exact truth.2.2

private theorem replaySplit_sound (base : Region) (verified : base.verified = true)
    (registered : List Sensor) (lag : Form) {s : Split} (run : replaySplit base registered lag = some s)
    (widths : ∀ sensor ∈ registered, sensor.fitted = true → sensor.reading.1 < sensor.reading.2)
    (reading : String → Coordinates 2 → ℝ) (adopted : FittedReadings base registered reading)
    (measured : ∀ sensor ∈ registered, sensor.fitted = true →
      AEMeasurable (reading sensor.name) (Lebesgue.restrict (domain base.rows))) (p : Part) :
    ProxyCalibration.inside (s.get p)
      (∫ x in domain base.rows, (p.region lag).indicator (registeredLikelihood registered reading) x) := by
  by_cases active : 0 < base.integral []
  · unfold replaySplit at run
    rw [if_pos active] at run
    obtain ⟨sensors, prepared, accepted⟩ := Option.bind_eq_some_iff.mp run
    let plan := partitionCalibration sensors base
    let cells := plan.components.map (replayCalibrationCell ⟨lag,0,0⟩ (nonpositiveBand base lag))
    let geometry := plan.regions.all Region.verified &&
      cells.all (fun c => (c.lower.2 ++ c.upper.2).all Region.verified)
    change (if geometry then some (splitBands cells) else none) = some s at accepted
    by_cases valid : geometry = true
    · rw [if_pos valid] at accepted
      have trace := Bool.and_eq_true_iff.mp valid
      rw [← Option.some.inj accepted]
      exact split_sound base verified registered lag sensors prepared widths reading adopted measured trace.1 trace.2 p
    · simp [valid] at accepted
  · have zero : s = emptySplit := by simpa [replaySplit, active] using run.symm
    have null := Region.null_of_nonpositive_area verified (le_of_not_gt active)
    rw [zero, setIntegral_measure_zero _ null]
    cases p <;> simp [emptySplit, Split.get, ProxyCalibration.inside]

private theorem regionalSplits_sound (registered : List Sensor) (lag : Form)
    (widths : ∀ sensor ∈ registered, sensor.fitted = true → sensor.reading.1 < sensor.reading.2)
    (reading : String → Coordinates 2 → ℝ) (domains : List Region) {s : Split}
    (run : regionalSplits registered lag domains = some s)
    (verified : ∀ base ∈ domains, base.verified = true)
    (adopted : ∀ base ∈ domains, FittedReadings base registered reading)
    (measured : ∀ base ∈ domains, ∀ sensor ∈ registered, sensor.fitted = true →
      AEMeasurable (reading sensor.name) (Lebesgue.restrict (domain base.rows))) (p : Part) :
    ProxyCalibration.inside (s.get p)
      (regionalIntegral domains ((p.region lag).indicator (registeredLikelihood registered reading))) := by
  induction domains generalizing s with
  | nil =>
    have same : emptySplit = s := Option.some.inj run
    cases p <;> simp [← same, emptySplit, Split.get, regionalIntegral, ProxyCalibration.inside]
  | cons base rest ih =>
    rw [regionalSplits] at run
    obtain ⟨a, head, continuation⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b, tail, appended⟩ := Option.bind_eq_some_iff.mp continuation
    have here := replaySplit_sound base (verified base (by simp)) registered lag head widths reading
      (adopted base (by simp)) (measured base (by simp)) p
    have later (r : Region) (used : r ∈ rest) : r ∈ base :: rest := List.mem_cons_of_mem _ used
    have there := ih tail (fun r h => verified r (later r h)) (fun r h => adopted r (later r h))
      (fun r h => measured r (later r h))
    have addition : (a.add b).get p = addBand (a.get p) (b.get p) := by
      cases p <;> simp [Split.add, Split.get, addBand]
    have joined : a.add b = s := Option.some.inj appended
    rw [← joined, addition]
    exact ⟨by simpa [ProxyCalibration.inside, addBand, regionalIntegral] using add_le_add here.1 there.1,
      by simpa [ProxyCalibration.inside, addBand, regionalIntegral] using add_le_add here.2 there.2⟩

/-- Each order band and its complement enclose the true likelihood integrals
on the same dated union, including a clock pair that coincides identically. -/
theorem integrate_uniform_order_regions (prior : Region) (priorChecked : prior.verified = true)
    (domains : List Region) (target : Response) (event : Band) (registered : List Sensor)
    (lag : Form) {out : Integrated}
    (accepted : integrate domains (prior.integral []) target event registered (some lag) = some out)
    (geometry : out.geometry = true)
    (checked : checkRegions domains (prior.integral []) registered lag out.masses = true)
    (contained : ∀ r ∈ domains, domain r.rows ⊆ domain prior.rows)
    (disjoint : domains.Pairwise (fun r s => AEDisjoint Lebesgue (domain r.rows) (domain s.rows)))
    (reading : String → Coordinates 2 → ℝ)
    (adopted : ∀ r ∈ domains, FittedReadings r registered reading)
    (measured : ∀ r ∈ domains, ∀ sensor ∈ registered, sensor.fitted = true →
      AEMeasurable (reading sensor.name) (Lebesgue.restrict (domain r.rows))) (d : Direction) :
    let f := registeredLikelihood registered reading
    ProxyCalibration.inside out.masses.evidence (∫ x in datedSupport domains, f x ∂(uniformPrior prior)) ∧
    ProxyCalibration.inside (d.part out.masses)
      (∫ x in datedSupport domains, (selection d lag).indicator f x ∂(uniformPrior prior)) ∧
    ProxyCalibration.inside (d.other out.masses)
      (∫ x in datedSupport domains, (selection d lag)ᶜ.indicator f x ∂(uniformPrior prior)) := by
  obtain ⟨positive,widths,_⟩ := integrate_valid accepted
  have verified (r : Region) (used : r ∈ domains) : r.verified = true :=
    List.all_eq_true.mp geometry r (integrate_records accepted used)
  cases built : regionalSplits registered lag domains with
  | none => simp [checkRegions, built] at checked
  | some s =>
    have fields := Bool.and_eq_true_iff.mp (show agrees out.masses (s.normalize (prior.integral [])) lag = true from
      by simpa only [checkRegions, built] using checked)
    have evidence := of_decide_eq_true fields.1
    have present : d ∈ [Direction.before,.after,.tie] := by cases d <;> simp
    have sides := of_decide_eq_true (List.all_eq_true.mp fields.2 d present)
    let f := registeredLikelihood registered reading
    have localInt (r : Region) (used : r ∈ domains) : IntegrableOn f (domain r.rows) :=
      CalibratedPosteriorMeasure.registeredLikelihood_integrable r (verified r used) registered reading (measured r used)
    have enclose (p : Part) (t : Set (Coordinates 2)) (ht : MeasurableSet t)
        (agree : ∀ᵐ x ∂Lebesgue, x ∈ t ↔ x ∈ p.region lag) :
        ProxyCalibration.inside ((s.normalize (prior.integral [])).get p)
          (∫ x in datedSupport domains, t.indicator f x ∂(uniformPrior prior)) := by
      have same : regionalIntegral domains (t.indicator f) = regionalIntegral domains ((p.region lag).indicator f) := by
        unfold regionalIntegral
        apply congrArg List.sum
        apply List.map_congr_left
        intro r _
        exact indicator_integral_congr (ae_restrict_of_ae agree) f
      have endpoint : (s.normalize (prior.integral [])).get p = normalized (s.get p) (prior.integral []) := by
        cases p <;> simp [Split.normalize, Split.get, normalized]
      rw [endpoint, uniformPrior_integral prior priorChecked _ (datedSupport_subset domains contained),
        ← (regionalIntegral_support domains (t.indicator f) disjoint (fun r h => (localInt r h).indicator ht)).2, same]
      exact normalized_inside positive (regionalSplits_sound registered lag widths reading domains built verified adopted measured p)
    have actual := selection_region d lag
    have omitted : ∀ᵐ x ∂Lebesgue, x ∈ (selection d lag)ᶜ ↔ x ∈ (part d lag).complement.region lag := by
      rw [complement_region]
      exact actual.mono fun _ h => h.not
    dsimp only
    rw [evidence,sides.1,sides.2]
    refine ⟨?_, enclose _ _ (selection_measurable d lag) actual,
      enclose _ _ (selection_measurable d lag).compl omitted⟩
    simpa only [Set.indicator_univ] using
      (enclose .all univ MeasurableSet.univ (Filter.Eventually.of_forall (fun _ => Iff.rfl)))

theorem integrate_uniform_order (base : Region) (target : Response) (event : Band) (registered : List Sensor)
    (lag : Form) {out : Integrated}
    (accepted : integrate [base] (base.integral []) target event registered (some lag) = some out)
    (geometry : out.geometry = true) (checked : check base registered lag out.masses = true)
    (reading : String → Coordinates 2 → ℝ) (adopted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain base.rows))) (d : Direction) :
    let f := registeredLikelihood registered reading
    ProxyCalibration.inside out.masses.evidence (∫ x in domain base.rows, f x ∂(uniformPrior base)) ∧
    ProxyCalibration.inside (d.part out.masses)
      (∫ x in domain base.rows, (selection d lag).indicator f x ∂(uniformPrior base)) ∧
    ProxyCalibration.inside (d.other out.masses)
      (∫ x in domain base.rows, (selection d lag)ᶜ.indicator f x ∂(uniformPrior base)) := by
  have verified := List.all_eq_true.mp geometry base (integrate_records accepted (by simp))
  simpa [datedSupport] using integrate_uniform_order_regions base verified [base] target event registered lag
    accepted geometry checked (by
      intro r used
      have same := List.mem_singleton.mp used
      subst r
      exact Subset.rfl)
    (by simp) reading (by simpa using adopted) (by simpa using measured) d

theorem support_partition (prior : Region) (verified : prior.verified = true)
    (support s : Set (Coordinates 2)) (included : support ⊆ domain prior.rows) (h : MeasurableSet s)
    (f : Coordinates 2 → ℝ) (fi : IntegrableOn f support) :
    (∫ x in support, f x ∂(uniformPrior prior)) =
      (∫ x in support, s.indicator f x ∂(uniformPrior prior)) +
      ∫ x in support, sᶜ.indicator f x ∂(uniformPrior prior) := by
  have sum : (∫ x in support, s.indicator f x + sᶜ.indicator f x) =
      ∫ x in support, f x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases side : x ∈ s <;> simp [side]
  rw [integral_add (fi.indicator h) (fi.indicator h.compl)] at sum
  simp only [uniformPrior_integral prior verified support included]
  rw [← add_div,sum]

theorem order_partition (base : Region) (verified : base.verified = true) (registered : List Sensor)
    (reading : String → Coordinates 2 → ℝ)
    (measured : ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (Lebesgue.restrict (domain base.rows))) (d : Direction) (lag : Form) :
    let f := registeredLikelihood registered reading
    (∫ x in domain base.rows, f x ∂(uniformPrior base)) =
      (∫ x in domain base.rows, (selection d lag).indicator f x ∂(uniformPrior base)) +
      ∫ x in domain base.rows, (selection d lag)ᶜ.indicator f x ∂(uniformPrior base) :=
  support_partition base verified _ _ Subset.rfl (selection_measurable d lag) _
    (CalibratedPosteriorMeasure.registeredLikelihood_integrable base verified registered reading measured)

#print axioms integrate_uniform_order_regions
#print axioms integrate_uniform_order
#print axioms order_partition

end
end SciCert.UQ.CalibratedOrderMeasure
