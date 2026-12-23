import SciCert.UQ.CalibratedPosteriorMeasure
import SciCert.UQ.CalibratedMomentBounds

/-! A signed-moment certificate for a calibrated polygon likelihood. Each
positive or negative affine part is integrated against the appropriate
triangular envelope on the original clipped polygons. -/
namespace SciCert.UQ.CalibratedMomentMeasure

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineRegionBounds (domain domain_closed realValue_continuous shift_value)
open AffineTriangleFan (Region factorValue)
open AffineLikelihoodIntegral (Component Observation density triangular jointEnvelope)
open AffineEventIntegral (signedValue strictPlan oriented)
open CalibratedPolygonPosterior
open CalibratedPosteriorMeasure (CellLikelihood FittedReadings registeredLikelihood uniformPrior
  datedSupport regionalIntegral regionalIntegral_support datedSupport_subset uniformPrior_integral)

private abbrev X := Fin 2 → ℝ

private def partValue (c : Component) (f : Form) (positive : Bool) : ℚ :=
  (strictPlan c.1 (oriented f positive)).evaluate c.1 (f :: c.2) none

private def partOK (c : Component) (f : Form) (positive : Bool) : Bool :=
  c.1.verified && (strictPlan c.1 (oriented f positive)).valid

private def side (r : Region) (obs : List Observation) (upper positive : Bool) (f : Form) : Option ℚ := do
  let expansion := triangular r obs upper
  guard (expansion.regions.all Region.verified && expansion.components.all (fun c => partOK c f positive))
  return (expansion.components.map fun c => partValue c f positive).sum

private def cellBound (r : Region) (obs : List Observation) (f : Form) (radius shift : ℚ)
    (upper : Bool) : Option ℚ := do
  let g := f.shift (shift + if upper then radius else -radius)
  let pos ← side r obs upper true g
  let neg ← side r obs (!upper) false g
  return pos + neg

def localForm (target : Response) (key : Option String) (locals : List LocalSensor) : Option (Form × ℚ) :=
  match key with
  | none => some (target.nominal,target.radius)
  | some name => do
    let s ← locals.find? (fun s => !s.fitted && s.name == name)
    return (s.nominal,s.radius)

private def cellValue (target : Response) (key : Option String) (shift : ℚ) (upper : Bool)
    (cell : Region × List LocalSensor) : Option ℚ := do
  let (f,radius) ← localForm target key cell.2
  cellBound cell.1 ((cell.2.filter LocalSensor.fitted).map likelihoodObservation) f radius shift upper

private def total : List (Option ℚ) → Option ℚ
  | [] => some 0
  | v :: rest => do return (← v) + (← total rest)

private def preparedRegion (registered : List Sensor) (base : Region) : Option (Option CalibrationPartition) :=
  if 0 < base.integral [] then do
    let ps ← registered.mapM (prepareSensor base)
    let plan := partitionCalibration ps base
    guard (plan.regions.all Region.verified)
    return some plan
  else some none

private def regionMoment (target : Response) (key : Option String) (shift : ℚ) (upper : Bool) :
    Option CalibrationPartition → Option ℚ
  | none => some 0
  | some plan => total (plan.components.map (cellValue target key shift upper))

private def bound (prior : Region) (plans : List (Option CalibrationPartition)) (target : Response)
    (key : Option String) (shift : ℚ) (upper : Bool) : Option ℚ := do
  let numerator ← total (plans.map (regionMoment target key shift upper))
  return numerator / prior.integral []

private def supportOK (run : ℚ → Bool → Option ℚ) (published : FirstMoment) (lo hi : ℚ) : Bool :=
  match published.support with
  | some band =>
    match run (-band.1) false, run (-band.2) true with
    | some left, some right => decide (0 ≤ left ∧ right ≤ 0)
    | _, _ => false
  | none =>
    match run 1 true with
    | some hiOne => decide (0 ≤ lo ∧ hi ≤ 0 ∧ hiOne ≤ 0)
    | none => false

private def reportOK (run : ℚ → Bool → Option ℚ) (published : FirstMoment) : Bool :=
  match run 0 false, run 0 true with
  | some lo, some hi => decide (published.bounds.1 ≤ lo ∧ hi ≤ published.bounds.2) && supportOK run published lo hi
  | _, _ => false

/-- Each comparison uses an independent integral of a shifted observable.
For a reported support [a,b] we check that its first moment minus a times
evidence is nonnegative, and its first moment minus b times evidence is
nonpositive. Empty support additionally forces evidence to vanish. -/
def verifyRegions (prior : Region) (domains : List Region) (registered : List Sensor)
    (target : Response) (key : Option String)
    (published : FirstMoment) : Bool :=
  ((prior.verified && decide (0 < prior.integral [])) && domains.all Region.verified) &&
    match domains.mapM (preparedRegion registered) with
    | none => false
    | some plans => reportOK (bound prior plans target key) published

def verify (base : Region) (registered : List Sensor) (target : Response) (key : Option String)
    (published : FirstMoment) : Bool :=
  verifyRegions base [base] registered target key published

noncomputable section

def RepresentsAt (registered : List Sensor) (target : Response) (key : Option String)
    (observable : X → ℝ) (x : X) : Prop :=
  match key with
  | none => |observable x - target.nominal.realValue x| ≤ (target.radius : ℝ)
  | some name => ∀ s ∈ registered, s.name = name → s.fitted = false → s.Realizes x (observable x)

def Represents (base : Region) (registered : List Sensor) (target : Response) (key : Option String)
    (observable : X → ℝ) : Prop :=
  ∀ x ∈ domain base.rows, RepresentsAt registered target key observable x

def RepresentsAE (base : Region) (registered : List Sensor) (target : Response) (key : Option String)
    (observable : X → ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict (domain base.rows)), RepresentsAt registered target key observable x

theorem Represents.ae {base registered target key observable}
    (h : Represents base registered target key observable) : RepresentsAE base registered target key observable := by
  exact (ae_restrict_mem (domain_closed base.rows).measurableSet).mono (fun x hx => h x hx)

private theorem part_integral (c : Component) (f : Form) (positive : Bool) (ok : partOK c f positive = true) :
    let weight := fun x => signedValue positive (f.realValue x) * factorValue c.2 x
    IntegrableOn weight (domain c.1.rows) ∧ (partValue c f positive : ℝ) = ∫ x in domain c.1.rows, weight x := by
  obtain ⟨region,clip⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_, AffineEventIntegral.signed_integral c.1 f c.2 positive region clip⟩
  have poly := (Region.integrable region (f :: c.2)).norm
  have cont : Continuous (fun x => signedValue positive (f.realValue x)) := by
    cases positive
    · exact continuous_const.min (realValue_continuous f)
    · exact continuous_const.max (realValue_continuous f)
  have factors (fs : List Form) : Continuous (factorValue fs) := by
    induction fs with
    | nil => exact continuous_const
    | cons g rest ih =>
      simpa only [factorValue,List.map_cons,List.prod_cons] using (realValue_continuous g).mul ih
  apply poly.mono' ((cont.mul (factors c.2)).aestronglyMeasurable)
  filter_upwards [] with x
  change ‖signedValue positive (f.realValue x) * factorValue c.2 x‖ ≤ ‖f.realValue x * factorValue c.2 x‖
  rw [norm_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases h : 0 ≤ f.realValue x
  · cases positive <;> simp [signedValue,min_eq_left h,max_eq_right h]
  · have neg := le_of_not_ge h
    cases positive <;> simp [signedValue,min_eq_right neg,max_eq_left neg]

private theorem parts_integral (cs : List Component) (f : Form) (positive : Bool)
    (ok : ∀ c ∈ cs, partOK c f positive = true) :
    let g := fun x => signedValue positive (f.realValue x)
    Integrable (fun x => g x * density cs x) ∧
      (((cs.map fun c => partValue c f positive).sum : ℚ) : ℝ) = ∫ x, g x * density cs x := by
  let g := fun x => signedValue positive (f.realValue x)
  induction cs with
  | nil => simp [density, integrable_zero]
  | cons c cs ih =>
    obtain ⟨hi,hv⟩ := part_integral c f positive (ok c (by simp))
    obtain ⟨ti,tv⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    let head := (domain c.1.rows).indicator (fun x => g x * factorValue c.2 x)
    have hm := (domain_closed c.1.rows).measurableSet
    have full : Integrable head := hi.integrable_indicator hm
    have add : (fun x => g x * density (c :: cs) x) = fun x => head x + g x * density cs x := by
      funext x
      change g x * ((domain c.1.rows).indicator (factorValue c.2) x + density cs x) = _
      by_cases hx : x ∈ domain c.1.rows <;> simp [head, hx, mul_add]
    change Integrable (fun x => g x * density (c :: cs) x) ∧ _ = ∫ x, g x * density (c :: cs) x
    rw [add, integral_add full ti]
    refine ⟨full.add ti, ?_⟩
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    rw [hv,tv,integral_indicator hm]

private theorem side_sound (r : Region) (obs : List Observation) (upper positive : Bool) (f : Form) {q : ℚ}
    (valid : ∀ o ∈ obs, 0 < o.width ∧ 0 ≤ o.radius) (pass : side r obs upper positive f = some q) :
    let weight := fun x => signedValue positive (f.realValue x) * jointEnvelope obs upper x
    IntegrableOn weight (domain r.rows) ∧ (q : ℝ) = ∫ x in domain r.rows, weight x := by
  let e := triangular r obs upper
  change (do
    guard (e.regions.all Region.verified && e.components.all (fun c => partOK c f positive))
    return (e.components.map fun c => partValue c f positive).sum) = some q at pass
  have ready : (e.regions.all Region.verified && e.components.all (fun c => partOK c f positive)) = true := by
    cases hb : e.regions.all Region.verified && e.components.all (fun c => partOK c f positive) with
    | false => simp [hb] at pass
    | true => rfl
  have ok := Bool.and_eq_true_iff.mp ready
  have val : (e.components.map fun c => partValue c f positive).sum = q := by
    simpa [ready] using pass
  obtain ⟨hi,hv⟩ := parts_integral e.components f positive (List.all_eq_true.mp ok.2)
  let weight := fun x => signedValue positive (f.realValue x) * jointEnvelope obs upper x
  have eq : (fun x => signedValue positive (f.realValue x) * density e.components x) =ᵐ[volume]
      (domain r.rows).indicator weight := by
    filter_upwards [AffineLikelihoodIntegral.triangular_density r obs upper valid (List.all_eq_true.mp ok.1)]
      with x hx
    change signedValue positive (f.realValue x) * density (triangular r obs upper).components x = _
    rw [hx]
    by_cases inside : x ∈ domain r.rows <;> simp [weight, inside]
  have hm := (domain_closed r.rows).measurableSet
  exact ⟨(integrable_indicator_iff hm).mp (hi.congr eq),
    by rw [← val,hv,integral_congr_ae eq,integral_indicator hm]⟩

private def Inequality (upper : Bool) (estimate actual : ℝ) : Prop :=
  if upper then actual ≤ estimate else estimate ≤ actual

private theorem signed_lower {g a l t u : ℝ} (ha : g ≤ a) (hl : l ≤ t) (hu : t ≤ u) (ht : 0 ≤ t) :
    signedValue true g * l + signedValue false g * u ≤ a * t := by
  by_cases hp : 0 ≤ g
  · simpa [signedValue,max_eq_right hp,min_eq_left hp] using
      (mul_le_mul_of_nonneg_left hl hp).trans (mul_le_mul_of_nonneg_right ha ht)
  · have hn := le_of_not_ge hp
    simpa [signedValue,max_eq_left hn,min_eq_right hn] using
      (mul_le_mul_of_nonpos_left hu hn).trans (mul_le_mul_of_nonneg_right ha ht)

private theorem signed_upper {g a l t u : ℝ} (ha : a ≤ g) (hl : l ≤ t) (hu : t ≤ u) (ht : 0 ≤ t) :
    a * t ≤ signedValue true g * u + signedValue false g * l := by
  by_cases hp : 0 ≤ g
  · simpa [signedValue,max_eq_right hp,min_eq_left hp] using
      (mul_le_mul_of_nonneg_right ha ht).trans (mul_le_mul_of_nonneg_left hu hp)
  · have hn := le_of_not_ge hp
    simpa [signedValue,max_eq_left hn,min_eq_right hn] using
      (mul_le_mul_of_nonneg_right ha ht).trans (mul_le_mul_of_nonpos_left hl hn)

private theorem cell_sound (cell : Region × List LocalSensor) (f : Form) (radius shift : ℚ) (upper : Bool)
    (observable likelihood : X → ℝ) (law : CellLikelihood cell likelihood)
    (error : ∀ᵐ x ∂(volume.restrict (domain cell.1.rows)), |observable x - f.realValue x| ≤ (radius : ℝ))
    (hi : IntegrableOn (fun x => (observable x + (shift : ℝ)) * likelihood x) (domain cell.1.rows)) {q : ℚ}
    (pass : cellBound cell.1 ((cell.2.filter LocalSensor.fitted).map likelihoodObservation) f radius shift upper =
      some q) : Inequality upper q (∫ x in domain cell.1.rows, (observable x + (shift : ℝ)) * likelihood x) := by
  obtain ⟨readings,roster,valid,errors,agree⟩ := law
  let obs := readings.map AffineLikelihoodIntegral.Realization.observation
  let g := f.shift (shift + if upper then radius else -radius)
  have good (o : Observation) (mem : o ∈ obs) : 0 < o.width ∧ 0 ≤ o.radius := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact valid s hs
  rw [← roster] at pass
  unfold cellBound at pass
  obtain ⟨pos,hp,next⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨neg,hn,finish⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨ipos,epos⟩ := side_sound cell.1 obs upper true g good hp
  obtain ⟨ineg,eneg⟩ := side_sound cell.1 obs (!upper) false g good hn
  have same : pos + neg = q := Option.some.inj finish
  have sandwich : ∀ᵐ x ∂(volume.restrict (domain cell.1.rows)),
      jointEnvelope obs false x ≤ likelihood x ∧ likelihood x ≤ jointEnvelope obs true x ∧ 0 ≤ likelihood x := by
    filter_upwards [errors,agree] with x hx matchValue
    have bounds := AffineLikelihoodIntegral.realizedLikelihood_enclosed readings x (fun s hs => (valid s hs).1) hx
    rw [← matchValue]
    exact ⟨bounds.1,bounds.2,AffineLikelihoodIntegral.realizedLikelihood_nonnegative readings x⟩
  rw [← same,Rat.cast_add,epos,eneg,← integral_add ipos ineg]
  cases upper with
  | false =>
    apply integral_mono_ae (ipos.add ineg) hi
    filter_upwards [sandwich,error] with x hb hx
    apply signed_lower _ hb.1 hb.2.1 hb.2.2
    have h := (abs_le.mp hx).1
    simp only [g,Bool.false_eq_true,if_false,shift_value,Rat.cast_add,Rat.cast_neg]
    linarith
  | true =>
    apply integral_mono_ae hi (ipos.add ineg)
    filter_upwards [sandwich,error] with x hb hx
    apply signed_upper _ hb.1 hb.2.1 hb.2.2
    have h := (abs_le.mp hx).2
    simp only [g,if_true,shift_value,Rat.cast_add]
    linarith

private theorem roster_member {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (paired : List.Forall₂ R as bs) {b : β} (used : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction paired with
  | nil => simp at used
  | @cons a b' as bs head tail ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨a,by simp,head⟩
    · obtain ⟨a,ha,linked⟩ := ih later
      exact ⟨a,List.mem_cons_of_mem _ ha,linked⟩

private theorem form_error_at (base : Region) (ps : List (PreparedSensor base)) (target : Response)
    (key : Option String) (actual : X → ℝ)
    (cell : Region × List LocalSensor) (used : cell ∈ (partitionCalibration ps base).components)
    {fr : Form × ℚ} (selected : localForm target key cell.2 = some fr)
    (x : X) (hx : x ∈ domain cell.1.rows)
    (represents : RepresentsAt (ps.map PreparedSensor.sensor) target key actual x) :
    |actual x - fr.1.realValue x| ≤ (fr.2 : ℝ) := by
  obtain ⟨included,pairing⟩ := partitionCalibration_roster ps base used
  cases key with
  | none =>
    have val : (target.nominal,target.radius) = fr := Option.some.inj selected
    cases val
    exact represents
  | some name =>
    unfold localForm at selected
    obtain ⟨s,found,eq⟩ := Option.bind_eq_some_iff.mp selected
    have val : (s.nominal,s.radius) = fr := Option.some.inj eq
    cases val
    have matchName : s.fitted = false ∧ s.name = name := by simpa using List.find?_some found
    obtain ⟨p,member,segment,chosen,same,covers⟩ := roster_member pairing (List.mem_of_find?_eq_some found)
    subst s
    exact p.curve.realized_error x (included hx) segment chosen (covers x hx) (actual x)
      (represents p.sensor (List.mem_map.mpr ⟨p,member,rfl⟩) matchName.2 matchName.1)

theorem form_error (base : Region) (ps : List (PreparedSensor base)) (target : Response)
    (key : Option String) (actual : X → ℝ) (rep : Represents base (ps.map PreparedSensor.sensor) target key actual)
    (cell : Region × List LocalSensor) (used : cell ∈ (partitionCalibration ps base).components)
    {fr : Form × ℚ} (selected : localForm target key cell.2 = some fr) :
    ∀ x ∈ domain cell.1.rows, |actual x - fr.1.realValue x| ≤ (fr.2 : ℝ) :=
  fun x hx => form_error_at base ps target key actual cell used selected x hx
    (rep x ((partitionCalibration_roster ps base used).1 hx))

theorem form_error_ae (base : Region) (ps : List (PreparedSensor base)) (target : Response)
    (key : Option String) (actual : X → ℝ) (rep : RepresentsAE base (ps.map PreparedSensor.sensor) target key actual)
    (cell : Region × List LocalSensor) (used : cell ∈ (partitionCalibration ps base).components)
    {fr : Form × ℚ} (selected : localForm target key cell.2 = some fr) :
    ∀ᵐ x ∂(volume.restrict (domain cell.1.rows)), |actual x - fr.1.realValue x| ≤ (fr.2 : ℝ) := by
  have contained := (partitionCalibration_roster ps base used).1
  have retained := ae_restrict_of_ae_restrict_of_subset contained rep
  filter_upwards [retained,ae_restrict_mem (domain_closed cell.1.rows).measurableSet] with x represented hx
  exact form_error_at base ps target key actual cell used selected x hx represented

private theorem total_sound {α : Type*} (upper : Bool) (xs : List α) (compute : α → Option ℚ) (actual : α → ℝ)
    {q : ℚ} (pass : total (xs.map compute) = some q)
    (sound : ∀ x ∈ xs, ∀ {a}, compute x = some a → Inequality upper a (actual x)) :
    Inequality upper q (xs.map actual).sum := by
  induction xs generalizing q with
  | nil =>
    have eq : 0 = q := Option.some.inj pass
    cases upper <;> simp [Inequality,← eq]
  | cons a xs ih =>
    obtain ⟨first,hfirst,next⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨tail,htail,finish⟩ := Option.bind_eq_some_iff.mp next
    have eq : first + tail = q := Option.some.inj finish
    have h := sound a (by simp) hfirst
    have t := ih htail (fun x hx => sound x (List.mem_cons_of_mem _ hx))
    cases upper <;> simpa [Inequality,← eq] using add_le_add h t

private theorem region_moment_sound (base : Region) (ps : List (PreparedSensor base)) (target : Response)
    (key : Option String) (shift : ℚ) (upper : Bool) (actual likelihood : X → ℝ)
    (parts : (partitionCalibration ps base).regions.all Region.verified = true)
    (rep : RepresentsAE base (ps.map PreparedSensor.sensor) target key actual)
    (law : ∀ c ∈ (partitionCalibration ps base).components, CellLikelihood c likelihood)
    (hi : IntegrableOn (fun x => (actual x + (shift : ℝ)) * likelihood x) (domain base.rows))
    {q : ℚ} (pass : regionMoment target key shift upper (some (partitionCalibration ps base)) = some q) :
    Inequality upper q (∫ x in domain base.rows, (actual x + (shift : ℝ)) * likelihood x) := by
  let cs := (partitionCalibration ps base).components
  let weight := fun x => (actual x + (shift : ℝ)) * likelihood x
  let cellMass (c : Region × List LocalSensor) := ∫ x in domain c.1.rows, weight x
  change total (cs.map (cellValue target key shift upper)) = some q at pass
  have perCell (c : Region × List LocalSensor) (used : c ∈ cs) {v : ℚ}
      (hv : cellValue target key shift upper c = some v) : Inequality upper v (cellMass c) := by
    let observations := (c.2.filter LocalSensor.fitted).map likelihoodObservation
    change (localForm target key c.2).bind
      (fun fr => cellBound c.1 observations fr.1 fr.2 shift upper) = some v at hv
    obtain ⟨⟨f,radius⟩,selected,hb⟩ := Option.bind_eq_some_iff.mp hv
    have included : domain c.1.rows ⊆ domain base.rows := (partitionCalibration_roster ps base used).1
    have integrable : IntegrableOn weight (domain c.1.rows) := hi.mono_set included
    have error := form_error_ae base ps target key actual rep c used selected
    exact cell_sound c f radius shift upper actual likelihood (law c used) error integrable (q := v) hb
  have subtotal := total_sound upper cs (cellValue target key shift upper) cellMass pass perCell
  have split : (∫ x in domain base.rows, weight x) = (cs.map cellMass).sum := by
    dsimp only [cs, cellMass]
    have geometry : ∀ r ∈ (partitionCalibration ps base).regions, r.verified = true := List.all_eq_true.mp parts
    exact partitionCalibration_setIntegral (root := base) ps base (fun _ h => h) geometry weight hi
  rw [split]
  exact subtotal

private theorem prepared_moment_sound (base : Region) (checked : base.verified = true)
    (registered : List Sensor) (target : Response) (key : Option String) (shift : ℚ) (upper : Bool)
    (reading : String → X → ℝ) (observable : X → ℝ) {plan : Option CalibrationPartition}
    (prepared : preparedRegion registered base = some plan)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (represented : RepresentsAE base registered target key observable)
    (integrable : IntegrableOn (fun x => (observable x + (shift : ℝ)) * registeredLikelihood registered reading x)
      (domain base.rows)) {q : ℚ} (run : regionMoment target key shift upper plan = some q) :
    Inequality upper q (∫ x in domain base.rows, (observable x + (shift : ℝ)) * registeredLikelihood registered reading x) := by
  by_cases active : 0 < base.integral []
  · unfold preparedRegion at prepared
    rw [if_pos active] at prepared
    obtain ⟨ps, source, rest⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨unit, guardOK, finish⟩ := Option.bind_eq_some_iff.mp rest
    let partition := partitionCalibration ps base
    change (guard (partition.regions.all Region.verified = true) : Option Unit) = some unit at guardOK
    have trace : partition.regions.all Region.verified = true := by
      by_contra unsuccessful
      simp [guard, unsuccessful] at guardOK
    have eq : some partition = plan := Option.some.inj finish
    subst plan
    have roster := preparedSensors_source base registered source
    exact region_moment_sound base ps target key shift upper observable (registeredLikelihood registered reading)
      trace (by simpa only [roster] using represented)
      (fun c used => by
        have actual := CalibratedPosteriorMeasure.partitionCalibration_likelihood base ps reading
          (by simpa only [roster] using positive) (by simpa only [roster] using fitted) c used
        simpa only [roster] using actual)
      integrable run
  · have same : plan = none := by simpa [preparedRegion,active] using prepared.symm
    subst plan
    have eq : (0 : ℚ) = q := Option.some.inj run
    have null := Region.null_of_nonpositive_area checked (le_of_not_gt active)
    rw [← eq,setIntegral_measure_zero _ null]
    cases upper <;> simp [Inequality]

private theorem regional_moment_sound (registered : List Sensor) (target : Response) (key : Option String)
    (shift : ℚ) (upper : Bool) (reading : String → X → ℝ) (observable : X → ℝ) (domains : List Region)
    {plans : List (Option CalibrationPartition)} (prepared : domains.mapM (preparedRegion registered) = some plans)
    (checked : ∀ r ∈ domains, r.verified = true)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : ∀ r ∈ domains, FittedReadings r registered reading)
    (represented : ∀ r ∈ domains, RepresentsAE r registered target key observable)
    (integrable : ∀ r ∈ domains, IntegrableOn (fun x => (observable x + (shift : ℝ)) *
      registeredLikelihood registered reading x) (domain r.rows))
    {q : ℚ} (run : total (plans.map (regionMoment target key shift upper)) = some q) :
    Inequality upper q (regionalIntegral domains (fun x => (observable x + (shift : ℝ)) *
      registeredLikelihood registered reading x)) := by
  induction domains generalizing plans q with
  | nil =>
    have empty : plans = [] := by simpa using prepared.symm
    subst plans
    have eq : (0 : ℚ) = q := Option.some.inj run
    cases upper <;> simp [← eq,Inequality,regionalIntegral]
  | cons base rest ih =>
    rw [List.mapM_cons] at prepared
    obtain ⟨plan, head, next⟩ := Option.bind_eq_some_iff.mp prepared
    obtain ⟨later, tail, finished⟩ := Option.bind_eq_some_iff.mp next
    have eq : plan :: later = plans := Option.some.inj finished
    subst plans
    change total (regionMoment target key shift upper plan :: later.map (regionMoment target key shift upper)) =
      some q at run
    obtain ⟨a,calcHead,remaining⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b,calcTail,summed⟩ := Option.bind_eq_some_iff.mp remaining
    have value : a + b = q := Option.some.inj summed
    have current := prepared_moment_sound base (checked base (by simp)) registered target key shift
      upper reading observable head positive (fitted base (by simp)) (represented base (by simp))
      (integrable base (by simp)) calcHead
    have entered (d : Region) (hd : d ∈ rest) : d ∈ base :: rest := List.mem_cons_of_mem _ hd
    have other := ih tail (fun d hd => checked d (entered d hd)) (fun d hd => fitted d (entered d hd))
      (fun d hd => represented d (entered d hd)) (fun d hd => integrable d (entered d hd)) calcTail
    cases upper <;> simpa [Inequality,regionalIntegral,← value] using add_le_add current other

private theorem report_sound (run : ℚ → Bool → Option ℚ) (published : FirstMoment)
    (e v : ℝ) (he : 0 ≤ e) (ok : reportOK run published = true)
    (sound : ∀ t b q, run t b = some q → Inequality b q (v + (t : ℝ) * e)) :
    CalibratedMomentBounds.ValidMoment published e v := by
  cases hlo : run 0 false with
  | none => simp [reportOK,hlo] at ok
  | some lo =>
    cases hhi : run 0 true with
    | none => simp [reportOK,hlo,hhi] at ok
    | some hi =>
      have both : (published.bounds.1 ≤ lo ∧ hi ≤ published.bounds.2) ∧ supportOK run published lo hi = true := by
        simpa [reportOK,hlo,hhi] using ok
      have low : (lo : ℝ) ≤ v := by simpa [Inequality] using sound 0 false lo hlo
      have high : v ≤ (hi : ℝ) := by simpa [Inequality] using sound 0 true hi hhi
      refine ⟨⟨le_trans (by exact_mod_cast both.1.1) low,le_trans high (by exact_mod_cast both.1.2)⟩,?_⟩
      have support := both.2
      cases hs : published.support with
      | none =>
        cases one : run 1 true with
        | none => simp [supportOK,hs,one] at support
        | some q =>
          have limits : 0 ≤ lo ∧ hi ≤ 0 ∧ q ≤ 0 := by simpa [supportOK,hs,one] using support
          have vl : (0:ℝ) ≤ lo := by exact_mod_cast limits.1
          have vh : (hi:ℝ) ≤ 0 := by exact_mod_cast limits.2.1
          have z : v = 0 := le_antisymm (high.trans vh) (vl.trans low)
          have oneBound : v + e ≤ q := by simpa [Inequality] using sound 1 true q one
          have qh : (q:ℝ) ≤ 0 := by exact_mod_cast limits.2.2
          simpa [hs] using And.intro (le_antisymm (by linarith : e ≤ 0) he) z
      | some b =>
        cases left : run (-b.1) false with
        | none => simp [supportOK,hs,left] at support
        | some l =>
          cases right : run (-b.2) true with
          | none => simp [supportOK,hs,left,right] at support
          | some u =>
            have limits : 0 ≤ l ∧ u ≤ 0 := by simpa [supportOK,hs,left,right] using support
            have hl : (0:ℝ) ≤ l := by exact_mod_cast limits.1
            have hu : (u:ℝ) ≤ 0 := by exact_mod_cast limits.2
            have lower : (l : ℝ) ≤ v + -(b.1 : ℝ) * e := by
              simpa [Inequality] using sound (-b.1) false l left
            have upper : v + -(b.2 : ℝ) * e ≤ (u : ℝ) := by
              simpa [Inequality] using sound (-b.2) true u right
            simpa [hs] using (show (b.1 : ℝ) * e ≤ v ∧ v ≤ (b.2 : ℝ) * e from ⟨by linarith,by linarith⟩)

theorem bounded_product_integrable (r : Region) (observable likelihood : X → ℝ) (C : ℝ)
    (hm : Measurable observable)
    (hb : ∀ᵐ x ∂(volume.restrict (domain r.rows)), |observable x| ≤ C)
    (hi : IntegrableOn likelihood (domain r.rows)) :
    IntegrableOn (fun x => observable x * likelihood x) (domain r.rows) := by
  apply (hi.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [hb] with x hx
  change ‖observable x * likelihood x‖ ≤ C * ‖likelihood x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def ObservableRegistered (registered : List Sensor) (key : Option String) : Prop :=
  match key with
  | none => True
  | some label => ∃ s ∈ registered, s.name = label ∧ s.fitted = false

private theorem curve_bounded (segments : List ProxyCalibration.Segment) :
    ∃ b : ℝ, ∀ s ∈ segments, ∀ u, ProxyCalibration.inside (s.x0,s.x1) u → |s.value u| ≤ b := by
  induction segments with
  | nil => exact ⟨0,by simp⟩
  | cons s ss ih =>
    obtain ⟨b,rest⟩ := ih
    let cap := |(s.y0 : ℝ)| + |(s.slope : ℝ)| * ((s.x1 : ℝ) - s.x0)
    refine ⟨max cap b,?_⟩
    intro t member u point
    rcases List.mem_cons.mp member with rfl | later
    · apply le_trans _ (le_max_left _ _)
      unfold ProxyCalibration.Segment.value
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr point.1)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_right point.2 _) (abs_nonneg _)) _
    · exact (rest t later u point).trans (le_max_right _ _)

/-- The original response envelope and the bounded registered calibration
curve supply integrability for every measurable target or withheld reading. -/
theorem represents_integrable_ae (r : Region) (checked : r.verified = true)
    (registered : List Sensor) (target : Response) (key : Option String)
    (available : ObservableRegistered registered key) (observable likelihood : X → ℝ)
    (measurable : Measurable observable) (represented : RepresentsAE r registered target key observable)
    (fitted : IntegrableOn likelihood (domain r.rows)) :
    IntegrableOn (fun x => observable x * likelihood x) (domain r.rows) := by
  let μ := (volume : Measure X).restrict (domain r.rows)
  have bounded : ∃ b : ℝ, ∀ᵐ x ∂μ, |observable x| ≤ b := by
    cases key with
    | none =>
      let f := target.nominal
      let b := r.extent f
      refine ⟨max (-(b.1 : ℝ)) b.2 + target.radius,?_⟩
      filter_upwards [Region.extent_ae checked f,represented] with x span envelope
      have offset := abs_le.mp envelope
      change (b.1 : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ b.2 at span
      apply abs_le.mpr
      exact ⟨by linarith only [offset.1,span.1,le_max_left (-(b.1 : ℝ)) (b.2 : ℝ)],
        by linarith only [offset.2,span.2,le_max_right (-(b.1 : ℝ)) (b.2 : ℝ)]⟩
    | some label =>
      obtain ⟨s,hs,same,withheld⟩ := available
      obtain ⟨b,cap⟩ := curve_bounded (ProxyCalibrationOriginals.segmentsOf s.knots)
      refine ⟨b+s.discrepancy,?_⟩
      filter_upwards [represented] with x represents
      obtain ⟨t,ht,u,point,_,distance⟩ := represents s hs same withheld
      calc
        |observable x| = |observable x - t.value u + t.value u| := by rw [sub_add_cancel]
        _ ≤ |observable x - t.value u| + |t.value u| := abs_add_le _ _
        _ ≤ b+s.discrepancy := by linarith only [distance,cap t ht u point]
  obtain ⟨b,proof⟩ := bounded
  exact bounded_product_integrable r observable likelihood b measurable proof fitted

theorem represents_integrable (r : Region) (checked : r.verified = true)
    (registered : List Sensor) (target : Response) (key : Option String)
    (available : ObservableRegistered registered key) (observable likelihood : X → ℝ)
    (measurable : Measurable observable) (represented : Represents r registered target key observable)
    (fitted : IntegrableOn likelihood (domain r.rows)) :
    IntegrableOn (fun x => observable x * likelihood x) (domain r.rows) :=
  represents_integrable_ae r checked registered target key available observable likelihood measurable represented.ae fitted

/-- Each bound uses the same fitted likelihood over the original disjoint
dated regions. Their integral is scaled once by the original prior area. -/
theorem verify_regions_sound_ae (prior : Region) (domains : List Region) (registered : List Sensor)
    (target : Response) (key : Option String) (published : FirstMoment)
    (pass : verifyRegions prior domains registered target key published = true)
    (included : ∀ d ∈ domains, domain d.rows ⊆ domain prior.rows)
    (disjoint : domains.Pairwise (fun a b => AEDisjoint (volume : Measure X) (domain a.rows) (domain b.rows)))
    (reading : String → X → ℝ) (observable : X → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : ∀ d ∈ domains, FittedReadings d registered reading)
    (measured : ∀ d ∈ domains, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (volume.restrict (domain d.rows)))
    (represented : ∀ d ∈ domains, RepresentsAE d registered target key observable)
    (integrable : ∀ d ∈ domains, IntegrableOn (fun x => observable x * registeredLikelihood registered reading x)
      (domain d.rows)) :
    let likelihood := registeredLikelihood registered reading
    CalibratedMomentBounds.ValidMoment published
      (∫ x in datedSupport domains, likelihood x ∂(uniformPrior prior))
      (∫ x in datedSupport domains, observable x * likelihood x ∂(uniformPrior prior)) := by
  let likelihood := registeredLikelihood registered reading
  let support := datedSupport domains
  let e := ∫ x in support, likelihood x ∂(uniformPrior prior)
  let v := ∫ x in support, observable x * likelihood x ∂(uniformPrior prior)
  change CalibratedMomentBounds.ValidMoment published e v
  cases prepared : domains.mapM (preparedRegion registered) with
  | none => simp [verifyRegions,prepared] at pass
  | some plans =>
    have verified : ((prior.verified = true ∧ 0 < prior.integral []) ∧ domains.all Region.verified = true) ∧
        reportOK (bound prior plans target key) published = true := by
      simpa only [verifyRegions,prepared,Bool.and_eq_true,decide_eq_true_eq] using pass
    have checked (d : Region) (used : d ∈ domains) : d.verified = true := List.all_eq_true.mp verified.1.2 d used
    have withinPrior : support ⊆ domain prior.rows := datedSupport_subset domains included
    have norm (f : X → ℝ) := uniformPrior_integral prior verified.1.1.1 support withinPrior f
    have area : (0 : ℝ) ≤ (prior.integral [] : ℝ) := by exact_mod_cast verified.1.1.2.le
    have localInt (d : Region) (used : d ∈ domains) : IntegrableOn likelihood (domain d.rows) :=
      CalibratedPosteriorMeasure.registeredLikelihood_integrable d (checked d used) registered reading (measured d used)
    have eInt := (regionalIntegral_support domains likelihood disjoint localInt).1
    have vInt := (regionalIntegral_support domains (fun x => observable x * likelihood x) disjoint integrable).1
    have nonnegative : 0 ≤ e := integral_nonneg fun x =>
      CalibratedPosteriorMeasure.registeredLikelihood_nonnegative registered reading x
    apply report_sound (bound prior plans target key) published e v nonnegative verified.2
    intro shift upper q accepted
    obtain ⟨num, terms, output⟩ := Option.bind_eq_some_iff.mp accepted
    have scaled : num / prior.integral [] = q := Option.some.inj output
    let f := fun x => (observable x + (shift : ℝ)) * likelihood x
    have shifted : f = fun x => observable x * likelihood x + (shift : ℝ) * likelihood x := by
      funext x
      exact add_mul _ _ _
    have weighted (d : Region) (used : d ∈ domains) : IntegrableOn f (domain d.rows) := by
      rw [shifted]
      exact (integrable d used).add ((localInt d used).const_mul _)
    have summed := regional_moment_sound registered target key shift upper reading observable domains
      prepared checked positive fitted represented weighted terms
    have sumEncloses : Inequality upper q (∫ x in support, f x ∂(uniformPrior prior)) := by
      rw [norm f, ← (regionalIntegral_support domains f disjoint weighted).2, ← scaled, Rat.cast_div]
      cases upper <;> exact div_le_div_of_nonneg_right summed area
    have shiftMass : (∫ x in support, f x ∂(uniformPrior prior)) = v + (shift : ℝ) * e := by
      rw [norm f, shifted, integral_add vInt (eInt.const_mul _), integral_const_mul]
      dsimp only [v,e]
      rw [norm, norm]
      ring
    rwa [shiftMass] at sumEncloses

theorem verify_regions_sound (prior : Region) (domains : List Region) (registered : List Sensor)
    (target : Response) (key : Option String) (published : FirstMoment)
    (pass : verifyRegions prior domains registered target key published = true)
    (included : ∀ d ∈ domains, domain d.rows ⊆ domain prior.rows)
    (disjoint : domains.Pairwise (fun a b => AEDisjoint (volume : Measure X) (domain a.rows) (domain b.rows)))
    (reading : String → X → ℝ) (observable : X → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : ∀ d ∈ domains, FittedReadings d registered reading)
    (measured : ∀ d ∈ domains, ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (volume.restrict (domain d.rows)))
    (represented : ∀ d ∈ domains, Represents d registered target key observable)
    (integrable : ∀ d ∈ domains, IntegrableOn (fun x => observable x * registeredLikelihood registered reading x)
      (domain d.rows)) :
    let likelihood := registeredLikelihood registered reading
    CalibratedMomentBounds.ValidMoment published
      (∫ x in datedSupport domains, likelihood x ∂(uniformPrior prior))
      (∫ x in datedSupport domains, observable x * likelihood x ∂(uniformPrior prior)) :=
  verify_regions_sound_ae prior domains registered target key published pass included disjoint reading observable
    positive fitted measured (fun d hd => (represented d hd).ae) integrable

theorem verify_sound (base : Region) (registered : List Sensor) (target : Response) (key : Option String)
    (published : FirstMoment) (pass : verify base registered target key published = true)
    (reading : String → X → ℝ) (observable : X → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true →
      AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (represented : Represents base registered target key observable)
    (integrable : IntegrableOn (fun x => observable x * registeredLikelihood registered reading x) (domain base.rows)) :
    let likelihood := registeredLikelihood registered reading
    CalibratedMomentBounds.ValidMoment published (∫ x in domain base.rows, likelihood x ∂(uniformPrior base))
      (∫ x in domain base.rows, observable x * likelihood x ∂(uniformPrior base)) := by
  simpa [datedSupport] using verify_regions_sound base [base] registered target key published pass
    (by
      intro r h
      have same := List.mem_singleton.mp h
      subst r
      exact Subset.rfl)
    (by simp)
    reading observable positive (by simpa using fitted) (by simpa using measured)
    (by simpa using represented) (by simpa using integrable)

#print axioms verify_regions_sound
#print axioms verify_sound

end
end SciCert.UQ.CalibratedMomentMeasure
