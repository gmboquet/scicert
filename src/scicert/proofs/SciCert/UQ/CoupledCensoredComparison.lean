import SciCert.UQ.CoupledCensoredPosterior
import SciCert.UQ.CoupledJointPredictionEvent

/-! Compare how likely the same reported intervals were under two nominated
physical worlds after fitting the original point readings in each world. -/
namespace SciCert.UQ.CoupledCensoredComparison

open Set MeasureTheory
open SciCert.Wire (Value)
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedForecastInstruments (Instrument)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction reconstruct)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct OriginalRoster)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorPredictive (Registration)
open CoupledJointPrediction (instruments jointMass)
open CoupledJointPredictionLaw (Coupling Sample)
open CoupledJointPredictionEvent (jointMeasure readingEvent)
open CoupledCensoredReports (Rows rowMasses)

abbrev registration := CoupledPosteriorOriginals.comparisonRegistration

structure View where
  firstProbability : Option Band
  secondProbability : Option Band
  status : String
  deriving DecidableEq

def probability (selected fitted : Band) : Option Band :=
  if 0 < fitted.1 then some (selected.1/fitted.2,min 1 (selected.2/fitted.1)) else none

private def liveVerdict (a b : Option Band) : String :=
  match a,b with
  | some x,some y =>
    if x = (0,0) ∧ y = (0,0) then "both-zero-predictive-probability"
    else if y.2 < x.1 then "first-favored"
    else if x.2 < y.1 then "second-favored"
    else if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 = y.1 then "equal-predictive-probability"
    else "inconclusive"
  | _,_ => "unresolved-fit"

def verdict (zero : Bool) (a b : Option Band) : String :=
  if zero then "zero-fit-evidence" else liveVerdict a b

private theorem live_ne_zero (a b : Option Band) : liveVerdict a b ≠ "zero-fit-evidence" := by
  cases a <;> cases b <;> simp only [liveVerdict] <;> (try split_ifs) <;> decide

private def fitted (r : WorldIntegrals) : Band := r.integral.masses.evidence

def result (rows : Rows) (a b : WorldIntegrals) : View :=
  let x := probability (rowMasses rows a).evidence (fitted a)
  let y := probability (rowMasses rows b).evidence (fitted b)
  ⟨x,y,verdict (decide ((fitted a).2 = 0 ∨ (fitted b).2 = 0)) x y⟩

def selectedWorlds (s : Reconstruction) (pair : String × String) : Option (WorldIntegrals × WorldIntegrals) := do
  guard (pair.1 ≠ pair.2)
  let a ← s.worlds.find? (fun r => r.name == pair.1)
  let b ← s.worlds.find? (fun r => r.name == pair.2)
  return (a,b)

def compare (s : Reconstruction) (rows : Rows) (pair : String × String) : Option View :=
  (selectedWorlds s pair).map fun (a,b) => result rows a b

private def publishedKind (full : Band) : Option Band → String
  | none => if full.2 = 0 then "zero-evidence" else "unresolved"
  | some b => if b.1 = b.2 then "exact-posterior-quantities" else "outer-enclosure"

def publishedKinds (s : Reconstruction) (rows : Rows) (pair : String × String) : Option (String × String) :=
  (selectedWorlds s pair).map fun (a,b) =>
    let v := result rows a b
    (publishedKind (fitted a) v.firstProbability,publishedKind (fitted b) v.secondProbability)

noncomputable section

variable {n : Nat} {w : World n} {held : List String} {is : List Instrument}

/-- Normalize the fitted original history and future noise measure within this world. -/
def fittedLaw (m : ForecastModel w held) (c : Coupling is m.calibrated) : Measure ((Fin n → ℝ) × Sample) :=
  ((jointMeasure m c) univ)⁻¹ • jointMeasure m c

theorem fitted_event_probability (m : ForecastModel w held) (c : Coupling is m.calibrated)
    (integrable : Integrable (CoupledPosteriorMeasure.physicalLikelihood m.toWorldModel)
      (CoupledPosteriorPrior.originalPrior w)) (selected : ∀ i ∈ is, i.name ∈ held)
    (pos : 0 < m.originalEvidence) :
    IsProbabilityMeasure (fittedLaw m c) ∧
      (fittedLaw m c).real (readingEvent m is true) = jointMass m c true / m.originalEvidence ∧
      0 ≤ jointMass m c true / m.originalEvidence ∧ jointMass m c true / m.originalEvidence ≤ 1 := by
  have allMass := CoupledJointPredictionEvent.total_measure m c integrable
  have hit := CoupledJointPredictionEvent.event_measure m c integrable selected true
  have normalized : IsProbabilityMeasure (fittedLaw m c) := by
    constructor
    rw [fittedLaw,Measure.smul_apply,smul_eq_mul,allMass]
    exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr pos)) ENNReal.ofReal_ne_top
  letI := normalized
  have nonnegative : 0 ≤ jointMass m c true := integral_nonneg fun z =>
    mul_nonneg (c.unit z).1 (CalibratedPosteriorMeasure.registeredLikelihood_nonnegative
      (CoupledPosteriorMeasure.registeredSensors w held) m.calibrated z)
  have actual : (fittedLaw m c).real (readingEvent m is true) = jointMass m c true / m.originalEvidence := by
    rw [Measure.real,fittedLaw,Measure.smul_apply,smul_eq_mul,allMass,hit,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal nonnegative,div_eq_mul_inv,mul_comm]
  refine ⟨normalized,actual,?_⟩
  rw [← actual]
  exact ⟨measureReal_nonneg,(measureReal_mono (μ := fittedLaw m c) (subset_univ _)).trans (by simp)⟩

theorem relative_weight_increases {a b x y u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (favored : b/y < a/x) :
    (u*x)*(v*b) < (u*a)*(v*y) := by
  have ratio := (div_lt_div_iff₀ hy hx).mp favored
  calc (u*x)*(v*b) = (u*v)*(b*x) := by ring
       _ < (u*v)*(a*y) := mul_lt_mul_of_pos_left ratio (mul_pos hu hv)
       _ = (u*a)*(v*y) := by ring

private theorem portion {s f : Band} {x z : ℝ}
    (part : MassBound s x) (full : MassBound f z) (unit : 0 < z → x/z ≤ 1)
    {b : Band} (ok : probability s f = some b) : 0 < z ∧ Contains b (x/z) := by
  by_cases pos : 0 < f.1
  · have same : (s.1/f.2,min 1 (s.2/f.1)) = b := by simpa [probability,pos] using ok
    have hz := full.positive_of_lower pos
    have high := hz.trans_le full.upper
    have low : (0:ℝ) < (f.1:ℝ) := by exact_mod_cast pos
    have sx : (0:ℝ) ≤ (s.1:ℝ) := by exact_mod_cast part.nonnegative
    rw [← same]
    refine ⟨hz,?_⟩
    simp only [Contains,Rat.cast_div,Rat.cast_min,Rat.cast_one]
    refine ⟨(div_le_div_iff₀ high hz).mpr ?_,le_min (unit hz) ((div_le_div_iff₀ hz low).mpr ?_)⟩
    · exact (mul_le_mul_of_nonneg_right part.lower hz.le).trans
        (mul_le_mul_of_nonneg_left full.upper (sx.trans part.lower))
    · exact (mul_le_mul_of_nonneg_right part.upper low.le).trans
        (mul_le_mul_of_nonneg_left full.lower ((sx.trans part.lower).trans part.upper))
  · simp [probability,pos] at ok

structure WorldSound (m : ForecastModel w held) (c : Coupling is m.calibrated) (base selected : Band)
    (b : Option Band) : Prop where
  fittedEvidence : MassBound base m.originalEvidence
  selectedEvidence : MassBound selected (jointMass m c true)
  physical : 0 < m.originalEvidence → IsProbabilityMeasure (fittedLaw m c) ∧
    (fittedLaw m c).real (readingEvent m is true) = jointMass m c true / m.originalEvidence ∧
    0 ≤ jointMass m c true / m.originalEvidence ∧ jointMass m c true / m.originalEvidence ≤ 1
  published : ∀ I, b = some I → 0 < m.originalEvidence ∧ Contains I (jointMass m c true / m.originalEvidence)

structure OrderSound (v : View) (a x b y : ℝ) : Prop where
  first : v.status = "first-favored" → 0 < x ∧ 0 < y ∧ b/y < a/x
  second : v.status = "second-favored" → 0 < x ∧ 0 < y ∧ a/x < b/y
  equal : v.status = "equal-predictive-probability" → 0 < x ∧ 0 < y ∧ 0 < a/x ∧ a/x = b/y
  bothZero : v.status = "both-zero-predictive-probability" → 0 < x ∧ 0 < y ∧ a = 0 ∧ b = 0
  zero : v.status = "zero-fit-evidence" → x = 0 ∨ y = 0
  firstWeights : v.status = "first-favored" → ∀ u v : ℝ, 0 < u → 0 < v → (u*x)*(v*b) < (u*a)*(v*y)
  secondWeights : v.status = "second-favored" → ∀ u v : ℝ, 0 < u → 0 < v → (v*y)*(u*a) < (v*b)*(u*x)
  equalWeights : v.status = "equal-predictive-probability" → ∀ u v : ℝ, (u*x)*(v*b) = (u*a)*(v*y)

/-- Conditional likelihood ordering and relative weights from two bounded outcome masses. -/
theorem order_sound {base other : Band} {a x b y : ℝ} {pa pb : Option Band}
    (hx : MassBound base x) (hy : MassBound other y) (nonneg : 0 ≤ a)
    (ha : ∀ A, pa = some A → 0 < x ∧ Contains A (a/x))
    (hb : ∀ B, pb = some B → 0 < y ∧ Contains B (b/y)) :
    OrderSound ⟨pa,pb,verdict (decide (base.2 = 0 ∨ other.2 = 0)) pa pb⟩ a x b y := by
  let v : View := ⟨pa,pb,verdict (decide (base.2 = 0 ∨ other.2 = 0)) pa pb⟩
  have compared (vFirst : v.status = "first-favored" ∨ v.status = "second-favored" ∨
      v.status = "equal-predictive-probability" ∨ v.status = "both-zero-predictive-probability") :
      ∃ A B, pa = some A ∧ pb = some B ∧
        (v.status = "first-favored" → B.2 < A.1) ∧
        (v.status = "second-favored" → A.2 < B.1) ∧
        (v.status = "equal-predictive-probability" → A.1 = A.2 ∧ B.1 = B.2 ∧ A.1 = B.1 ∧ ¬ (A = (0,0) ∧ B = (0,0))) ∧
        (v.status = "both-zero-predictive-probability" → A = (0,0) ∧ B = (0,0)) := by
    by_cases dead : base.2 = 0 ∨ other.2 = 0
    · simp [v,verdict,dead] at vFirst
    · cases aa : pa with
      | none => simp [v,verdict,dead,aa,liveVerdict] at vFirst
      | some A =>
        cases bb : pb with
        | none => simp [v,verdict,dead,aa,bb,liveVerdict] at vFirst
        | some B =>
          refine ⟨A,B,rfl,rfl,?_⟩
          simp [v,verdict,dead,aa,bb,liveVerdict] <;> (try split_ifs) <;> simp_all <;> exact le_antisymm (by assumption) (by assumption)
  have first (h : v.status = "first-favored") : 0 < x ∧ 0 < y ∧ b/y < a/x := by
    obtain ⟨A,B,aa,bb,sep,_⟩ := compared (Or.inl h)
    obtain ⟨xp,al,_⟩ := ha A aa
    obtain ⟨yp,_,bu⟩ := hb B bb
    exact ⟨xp,yp,bu.trans_lt ((show (B.2:ℝ) < A.1 by exact_mod_cast sep h).trans_le al)⟩
  have second (h : v.status = "second-favored") : 0 < x ∧ 0 < y ∧ a/x < b/y := by
    obtain ⟨A,B,aa,bb,_,sep,_⟩ := compared (Or.inr (Or.inl h))
    obtain ⟨xp,_,au⟩ := ha A aa
    obtain ⟨yp,bl,_⟩ := hb B bb
    exact ⟨xp,yp,au.trans_lt ((show (A.2:ℝ) < B.1 by exact_mod_cast sep h).trans_le bl)⟩
  have equal (h : v.status = "equal-predictive-probability") : 0 < x ∧ 0 < y ∧ 0 < a/x ∧ a/x = b/y := by
    obtain ⟨A,B,aa,bb,_,_,eq,_⟩ := compared (Or.inr (Or.inr (Or.inl h)))
    obtain ⟨aPt,bPt,same,live⟩ := eq h
    obtain ⟨xp,al,au⟩ := ha A aa
    obtain ⟨yp,bl,bu⟩ := hb B bb
    have av : (A.1:ℝ) = a/x := le_antisymm al (by simpa only [← aPt] using au)
    have bv : (B.1:ℝ) = b/y := le_antisymm bl (by simpa only [← bPt] using bu)
    have positive : 0 < a/x := by
      apply lt_of_le_of_ne (div_nonneg nonneg xp.le)
      intro zero
      have aq : A.1 = 0 := by exact_mod_cast (av.trans zero.symm)
      have bq : B.1 = 0 := same.symm.trans aq
      exact live ⟨Prod.ext aq (aPt.symm.trans aq),Prod.ext bq (bPt.symm.trans bq)⟩
    exact ⟨xp,yp,positive,av.symm.trans ((show (A.1:ℝ) = (B.1:ℝ) by exact_mod_cast same).trans bv)⟩
  refine ⟨first,second,equal,?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨A,B,aa,bb,_,_,_,zero⟩ := compared (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨rfl,rfl⟩ := zero h
    obtain ⟨xp,al,au⟩ := ha _ aa
    obtain ⟨yp,bl,bu⟩ := hb _ bb
    have rz : a/x = 0 := le_antisymm (by simpa using au) (by simpa using al)
    have sz : b/y = 0 := le_antisymm (by simpa using bu) (by simpa using bl)
    exact ⟨xp,yp,by simpa using (div_eq_iff xp.ne').mp rz,by simpa using (div_eq_iff yp.ne').mp sz⟩
  · intro h
    have dead : base.2 = 0 ∨ other.2 = 0 := by
      by_contra alive
      exact live_ne_zero pa pb (by simpa [v,verdict,alive] using h)
    exact dead.imp hx.zero_of_upper hy.zero_of_upper
  · intro h u v hu hv
    obtain ⟨xp,yp,lt⟩ := first h
    exact relative_weight_increases hu hv xp yp lt
  · intro h u v hu hv
    obtain ⟨xp,yp,lt⟩ := second h
    exact relative_weight_increases hv hu yp xp lt
  · intro h u v
    obtain ⟨xp,yp,_,eq⟩ := equal h
    have balance := (div_eq_div_iff xp.ne' yp.ne').mp eq
    calc (u*x)*(v*b) = (u*v)*(b*x) := by ring
         _ = (u*v)*(a*y) := congrArg ((u*v)*·) balance.symm
         _ = (u*a)*(v*y) := by ring

variable {s : Reconstruction} {lookup : String → String → Option (World n)}
  {regs : List Registration} {widths : List ℚ} {rows : Rows}

private theorem physical_world (dim : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup)
    (geometry : s.geometry = true) (lowers : s.worldMassLowersOK = true)
    (posterior : CoupledCensoredPosterior.Sound s lookup regs widths rows)
    (r : WorldIntegrals) (member : r ∈ s.worlds) (w : World n) (found : lookup r.name r.lawPin = some w)
    (m : ForecastModel w s.withheld) (c : Coupling (instruments regs widths) m.calibrated) :
    WorldSound m c (fitted r) (rowMasses rows r).evidence (probability (rowMasses rows r).evidence (fitted r)) := by
  obtain ⟨source,original,run⟩ := roster r member
  have same : w = source := Option.some.inj (found.symm.trans original)
  subst source
  obtain ⟨built,_,integrated⟩ := CoupledPosteriorMeasure.replay_inputs r.name r.lawPin s.eventBand s.order run
  obtain ⟨verified,geom⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry r member)
  have nonneg : 0 ≤ r.integral.masses.evidence.1 ∧ 0 ≤ r.integral.masses.event.1 ∧
    0 ≤ r.integral.masses.complement.1 := of_decide_eq_true (List.all_eq_true.mp lowers r member)
  have enclosed := (CoupledPosteriorMeasure.original_world_masses w dim r.name r.lawPin s.eventBand
    s.withheld s.order m.toWorldModel run geom).1
  rw [(CoupledPosteriorPhysicalMoments.original_integrals m dim built none (by simp)).1] at enclosed
  have fit : MassBound (fitted r) m.originalEvidence := ⟨nonneg.1,enclosed.1,enclosed.2⟩
  have updated := (posterior.worldBounds r member w found m c).1
  have integrable := CoupledPosteriorReadingLaw.physical_likelihood_integrable m.toWorldModel dim built verified
    (CalibratedPolygonPosterior.integrate_valid integrated).1
  obtain ⟨_,_,_,_,valid⟩ := posterior.selected
  have physical := fitted_event_probability m c integrable (fun i hi => (valid i hi).2.2)
  exact ⟨fit,updated,physical,fun _ chosen => portion updated fit (fun hp => (physical hp).2.2.2) chosen⟩

def Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (regs : List Registration) (widths : List ℚ) (rows : Rows) (pair : String × String) (v : View) : Prop :=
  pair.1 ≠ pair.2 ∧ ∃ a ∈ s.worlds, ∃ b ∈ s.worlds, a.name = pair.1 ∧ b.name = pair.2 ∧
    (∀ r ∈ [a,b], ∃ w, lookup r.name r.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
      Nonempty (Coupling (instruments regs widths) m.calibrated)) ∧
    ∀ w₁, lookup a.name a.lawPin = some w₁ → ∀ (m₁ : ForecastModel w₁ s.withheld)
      (c₁ : Coupling (instruments regs widths) m₁.calibrated),
    ∀ w₂, lookup b.name b.lawPin = some w₂ → ∀ (m₂ : ForecastModel w₂ s.withheld)
      (c₂ : Coupling (instruments regs widths) m₂.calibrated),
      WorldSound m₁ c₁ (fitted a) (rowMasses rows a).evidence v.firstProbability ∧
      WorldSound m₂ c₂ (fitted b) (rowMasses rows b).evidence v.secondProbability ∧
      OrderSound v (jointMass m₁ c₁ true) m₁.originalEvidence (jointMass m₂ c₂ true) m₂.originalEvidence

theorem reconstructed_comparison {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {pair : String × String} {v : View}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (_weights : s.registeredWeightsOK = true)
    (lowers : s.worldMassLowersOK = true)
    (posterior : CoupledCensoredPosterior.Sound s (requestWorld request recover) regs widths rows)
    (selected : compare s rows pair = some v) :
    Sound s (requestWorld request recover) regs widths rows pair v := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have checked := physical_world dim (original_roster_of_reconstruct parsed) geometry lowers posterior
  obtain ⟨worlds,chosen,finalView⟩ := Option.map_eq_some_iff.mp selected
  unfold selectedWorlds at chosen
  obtain ⟨_,guarded,next⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨a,aa,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨b,bb,finish⟩ := Option.bind_eq_some_iff.mp next
  have distinct : pair.1 ≠ pair.2 := by
    intro same
    simp [guard,same] at guarded
  cases Option.some.inj finish
  cases finalView
  have ma := List.mem_of_find?_eq_some aa
  have mb := List.mem_of_find?_eq_some bb
  have foundA := List.find?_some aa
  have foundB := List.find?_some bb
  refine ⟨distinct,a,ma,b,mb,beq_iff_eq.mp foundA,beq_iff_eq.mp foundB,?_,?_⟩
  · intro r member
    have source : r ∈ s.worlds := by
      rcases List.mem_cons.mp member with eq | rest
      · simpa [eq] using ma
      · have eq : r = b := by simpa only [List.mem_singleton] using rest
        simpa [eq] using mb
    obtain ⟨w,found,m,_,actual⟩ := posterior.canonical r source
    exact ⟨w,found,m,actual⟩
  · intro w₁ hw₁ m₁ c₁ w₂ hw₂ m₂ c₂
    have first := checked a ma w₁ hw₁ m₁ c₁
    have second := checked b mb w₂ hw₂ m₂ c₂
    have nonneg : 0 ≤ jointMass m₁ c₁ true :=
      le_trans (by exact_mod_cast first.selectedEvidence.nonnegative) first.selectedEvidence.lower
    exact ⟨first,second,order_sound first.fittedEvidence second.fittedEvidence nonneg first.published second.published⟩

#print axioms relative_weight_increases
#print axioms fitted_event_probability
#print axioms reconstructed_comparison
end
end SciCert.UQ.CoupledCensoredComparison
