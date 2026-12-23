import SciCert.UQ.CoupledChronologyPredictiveOriginals
import SciCert.UQ.CoupledChronologyPredictiveMeasure

/-! Forecast the reading of a withheld original instrument under registered
world-specific chronology mixtures. Every labelled chronology component uses its
own conditional prior. Its evidence and its fresh-reading probability use the
same original trajectory, calibrated instrument centers and fitted likelihood. -/
namespace SciCert.UQ.CoupledChronologyPredictivePosterior

open MeasureTheory Set
open scoped BigOperators ENNReal
open AffinePolygonMoments (Band)
open CalibratedPredictiveMeasure (Masses)
open CalibratedPosteriorMixture (Prior probability)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass)
open CoupledChronologyComponentMeasure (Item componentWeight selectedMass)
open CoupledChronologyPrior (conditionalPrior)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Entry Rows weight rowsOK)
open CoupledChronologyPosteriorLaw (Family canonicalChecks unnormalized)
open CoupledHistoryOriginals (World)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorMeasure (physicalLikelihood)
open CoupledChronologyPredictiveMeasure
  (world? WorldSound world_sound readingMass eventMass reported component_fitted_mass)

abbrev Query := CoupledPosteriorPredictive.Registration

structure Row where
  components : List (String × Option Masses)
  event : Band
  complement : Band
  deriving DecidableEq

abbrev ForecastRows := List (String × Row)
abbrev Reports := List (String × Option Band)

def forecast (fs : ForecastRows) (r : Entry) : Row :=
  (fs.lookup r.1).getD ⟨[],(0,0),(0,0)⟩

private def instrumentsOK {n} (w : World n) (q : Registration) (query : Query) (width : ℚ) : Bool :=
  let chosen := w.channels.filter fun c => c.name == query.channel
  q.withheld.all (fun k => (w.channels.map (·.name)).contains k) &&
    decide (chosen.map (fun c => c.calibration.instrumentWidth) = [width])

def predictionsOK {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (query : Query) (width : ℚ) (fs : ForecastRows) : Bool :=
  decide (query.channel ∈ q.withheld ∧ 0 < width ∧ query.interval.1 ≤ query.interval.2 ∧
    fs.map Prod.fst = rows.map Prod.fst ∧ (fs.map Prod.fst).Nodup) &&
    rows.all fun r => match (q.roster.lookup r.1).bind (lookup r.1), fs.lookup r.1 with
      | some w, some v => instrumentsOK w q query width &&
          decide (world? w q r v.components query.channel width query.interval = some (v.event,v.complement))
      | _, _ => false

def evidence (r : Entry) := r.2.evidence

def scenario (rows : Rows) (fs : ForecastRows) (p : Prior) : Option Band :=
  if 0 < (weightedBand rows (weight p) evidence).1 then
    some (probability (weightedBand rows (weight p) (fun r => (forecast fs r).event))
      (weightedBand rows (weight p) (fun r => (forecast fs r).complement)))
  else none

def report (q : Registration) (rows : Rows) (fs : ForecastRows) : Reports :=
  q.priors.map fun (name,p) => (name,scenario rows fs p)

def hull (rs : Reports) : Option Band := do
  let bounds ← rs.mapM Prod.snd
  CalibratedPosteriorStudy.hull? bounds

def kind (fitted : String) (rs : Reports) : String :=
  if fitted == "exact-posterior-quantities" && rs.any (fun r =>
      match r.2 with | some b => b.1 != b.2 | none => false) then "outer-enclosure" else fitted

theorem kind_exact {fitted : String} {rs : Reports}
    (issued : kind fitted rs = "exact-posterior-quantities") :
    fitted = "exact-posterior-quantities" ∧ ∀ name b, (name,some b) ∈ rs → b.1 = b.2 := by
  unfold kind at issued
  split at issued
  · exact False.elim ((by decide : ("outer-enclosure" : String) ≠ "exact-posterior-quantities") issued)
  · rename_i noOuter
    subst fitted
    refine ⟨rfl,?_⟩
    intro name b member
    by_contra different
    have anyWide : rs.any (fun r => match r.2 with | some v => v.1 != v.2 | none => false) = true :=
      List.any_eq_true.mpr ⟨(name,some b),member,by simp [different]⟩
    simp [anyWide] at noOuter

theorem scenario_defined (rows : Rows) (fs : ForecastRows) (p : Prior) :
    (scenario rows fs p).isSome = (CoupledChronologyMixture.scenario rows p).probability.isSome := by
  let total := weightedBand rows (weight p) evidence
  change (if 0 < total.1 then some _ else none).isSome =
    (if 0 < total.1 then (_ : CoupledChronologyMixture.View) else if total.2 = 0 then _ else _).probability.isSome
  by_cases positive : 0 < total.1 <;> by_cases zero : total.2 = 0 <;> simp [positive,zero]

private def modeWeight (q : Registration) (r : Entry) (key : String) (v : Item) : ℚ :=
  if v.1 == key then componentWeight q r v else 0

private def modeBand (q : Registration) (rows : Rows) (fs : ForecastRows) (p : Prior)
    (key : String) (field : Masses → Band) : Band :=
  weightedBand rows (weight p) (fun r => weightedBand r.2.components (modeWeight q r key)
    (fun v => field (reported (forecast fs r).components v.1)))

def modeScenario (q : Registration) (rows : Rows) (fs : ForecastRows) (p : Prior) (key : String) : Option Band :=
  if 0 < (modeBand q rows fs p key Masses.evidence).1 then
    some (probability (modeBand q rows fs p key Masses.event) (modeBand q rows fs p key Masses.complement))
  else none

def modeReport (q : Registration) (rows : Rows) (fs : ForecastRows) (key : String) : Reports :=
  q.priors.map fun (name,p) => (name,modeScenario q rows fs p key)

def modeKind (q : Registration) (rows : Rows) (fs : ForecastRows) : String :=
  let probabilities := q.windows.flatMap fun (key,_) => (modeReport q rows fs key).map Prod.snd
  if probabilities.all Option.isSome then
    if probabilities.all (fun x => x.any fun b => b.1 == b.2) then "exact-posterior-quantities" else "outer-enclosure"
  else if q.priors.all (fun (_,p) => (CoupledChronologyMixture.scenario rows p).status == "ZERO_EVIDENCE") then "zero-evidence"
  else if probabilities.any Option.isSome then "partially-defined-posterior" else "unresolved"

noncomputable section

variable {n : Nat} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}

abbrev Extensions (f : Family q lookup rows) :=
  (i : Fin rows.length) → {m : ForecastModel (f i).world q.withheld // m.toWorldModel = (f i).model}

private theorem admitted {query width fs} (ok : predictionsOK q lookup rows query width fs = true)
    (f : Family q lookup rows) (i : Fin rows.length) :
    let r := rows.get i
    let v := forecast fs r
    fs.lookup r.1 = some v ∧ (∀ k ∈ q.withheld, k ∈ (f i).world.channels.map (·.name)) ∧
      world? (f i).world q r v.components query.channel width query.interval = some (v.event,v.complement) := by
  have passed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ (List.get_mem rows i)
  simp only [← List.get_eq_getElem] at passed
  cases found : fs.lookup (rows.get i).1 with
  | none => simp only [(f i).registered, Option.bind_some, (f i).recovered, found, Bool.false_eq_true] at passed
  | some v =>
    have good : instrumentsOK (f i).world q query width = true ∧
        world? (f i).world q (rows.get i) v.components query.channel width query.interval = some (v.event,v.complement) := by
      simpa only [(f i).registered, Option.bind_some, (f i).recovered, found,
        Bool.and_eq_true, decide_eq_true_eq] using passed
    simp only [forecast,found,Option.getD_some]
    refine ⟨trivial,?_,good.2⟩
    intro k member
    simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp good.1).1 k member

theorem extend_model (f : Family q lookup rows) (hn : n = 1 ∨ n = 2)
    (canonical : canonicalChecks q lookup rows = true)
    (withheld : ∀ i k, k ∈ q.withheld → k ∈ (f i).world.channels.map (·.name))
    (coherent : ∀ i, CoupledPosteriorCanonical.IsCanonical (f i).world q.withheld (f i).model) :
    Nonempty (Extensions f) := by
  refine ⟨fun i => ⟨{ toWorldModel := (f i).model, withheldMeasurable := ?_, withheldPhysical := ?_ },rfl⟩⟩
  · intro k member
    obtain ⟨c,original,eq⟩ := List.mem_map.mp (withheld i k member)
    rw [← eq,(coherent i).2 c original]
    exact CoupledPosteriorCanonical.calibratedInput_measurable _ c
  · intro c original _ z fits
    have ready := List.all_eq_true.mp canonical _ (List.get_mem rows i)
    simp only [← List.get_eq_getElem] at ready
    have valid : CoupledPosteriorCanonical.ready (f i).world = true := by
      simpa only [(f i).registered, Option.bind_some, (f i).recovered] using ready
    rw [(coherent i).2 c original]
    exact CoupledPosteriorCanonical.calibratedInput_physical _ hn valid c original z fits

def futureMass (f : Family q lookup rows) (g : Extensions f) (p : Prior) (query : Query) (width : ℚ)
    (event : Bool) : ℝ :=
  ∑ i, (weight p (rows.get i) : ℝ) * readingMass (g i).val query.channel width query.interval event (f i).prior

/-- Original independent-error event mass, mixed at the original evidence scale. -/
def freshEvent (f : Family q lookup rows) (g : Extensions f) (p : Prior) (query : Query) (width : ℚ) : ℝ :=
  ∑ i, (weight p (rows.get i) : ℝ) * (eventMass (g i).val query.channel width query.interval (f i).prior).toReal

theorem sourceWeight (p : Prior) (name : String) (hp : (name,p) ∈ q.priors)
    (ok : rowsOK q lookup rows = true) (r : Entry) (hr : r ∈ rows) : 0 ≤ weight p r := by
  have prior := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 (name,p) hp
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp prior).2 r hr)).2

theorem aggregate {p : Prior} (b : Entry → Band) (x : Fin rows.length → ℝ)
    (weightOK : ∀ r ∈ rows, 0 ≤ weight p r) (inside : ∀ i, MassBound (b (rows.get i)) (x i)) :
    MassBound (weightedBand rows (weight p) b) (∑ i, (weight p (rows.get i) : ℝ) * x i) := by
  have sum_get (g : Entry → ℚ) :
      (rows.map g).sum = ∑ i : Fin rows.length, g (rows.get i) :=
    ((congrArg List.sum (List.ofFn_getElem_eq_map rows g)).symm).trans (Fin.sum_ofFn _)
  change MassBound (((rows.map _).sum), ((rows.map _).sum)) _
  rw [sum_get (fun r => weight p r * (b r).1), sum_get (fun r => weight p r * (b r).2)]
  have scaled (i : Fin rows.length) := (inside i).scale (weightOK _ (List.get_mem rows i))
  constructor
  · exact Finset.sum_nonneg (fun i _ => (scaled i).nonnegative)
  · push_cast
    exact Finset.sum_le_sum (fun i _ => by simpa [CalibratedPosteriorBounds.scaleBand] using (scaled i).lower)
  · push_cast
    exact Finset.sum_le_sum (fun i _ => by simpa [CalibratedPosteriorBounds.scaleBand] using (scaled i).upper)

theorem fitted_evidence {r : Entry} (x : CoupledChronologyPosteriorLaw.Realization q lookup r)
    (bound : CoupledChronologyMixture.WorldSound q lookup r) :
    IsProbabilityMeasure x.prior ∧ MassBound r.2.evidence (∫ z, physicalLikelihood x.model z ∂x.prior) := by
  obtain ⟨pin,w,pinFound,worldFound,a,b,registered,m⟩ := x
  obtain ⟨_,otherPin,v,pin',world',_,a',b',clock,normalized,_,bounds⟩ := bound
  cases Option.some.inj (pinFound.symm.trans pin')
  cases Option.some.inj (worldFound.symm.trans world')
  obtain ⟨c,d,hc,hd,_,_,rfl,rfl⟩ := registered
  obtain ⟨c',d',hc',hd',_,_,rfl,rfl⟩ := clock
  cases Option.some.inj (hc.symm.trans hc')
  cases Option.some.inj (hd.symm.trans hd')
  exact ⟨normalized,(bounds m).1⟩

def WorldReport (f : Family q lookup rows) (g : Extensions f) (query : Query) (width : ℚ)
    (fs : ForecastRows) (i : Fin rows.length) : Prop :=
  let r := rows.get i
  let v := forecast fs r
  fs.lookup r.1 = some v ∧ WorldSound q r v.components query.channel width query.interval
    (g i).val (f i).first (f i).second (v.event,v.complement)

def Reported (issued : Option Band) (part total : ℝ) : Prop :=
  ∀ b, issued = some b → 0 < total ∧ Contains b (part/total)

structure ScenarioSound (f : Family q lookup rows) (g : Extensions f) (p : Prior)
    (query : Query) (width : ℚ) (fs : ForecastRows) : Prop where
  evidence : MassBound (weightedBand rows (weight p) evidence) ((unnormalized f p).real univ)
  event : MassBound (weightedBand rows (weight p) (fun r => (forecast fs r).event)) (futureMass f g p query width true)
  complement : MassBound (weightedBand rows (weight p) (fun r => (forecast fs r).complement)) (futureMass f g p query width false)
  partition : (unnormalized f p).real univ = futureMass f g p query width true + futureMass f g p query width false
  independent : freshEvent f g p query width = futureMass f g p query width true
  probability : Reported (scenario rows fs p) (freshEvent f g p query width) ((unnormalized f p).real univ)
  across : Reported (hull (report q rows fs)) (freshEvent f g p query width) ((unnormalized f p).real univ)

def Sound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (query : Query) (width : ℚ) (fs : ForecastRows) : Prop :=
  (∃ (f : Family q lookup rows) (_ : Extensions f),
    ∀ i, CoupledPosteriorCanonical.IsCanonical (f i).world q.withheld (f i).model) ∧
  ∀ (f : Family q lookup rows) (g : Extensions f), (∀ i, WorldReport f g query width fs i) ∧
    ∀ name p, (name,p) ∈ q.priors →
      (name,scenario rows fs p) ∈ report q rows fs ∧ ScenarioSound f g p query width fs

theorem reconstructed_prediction (q : Registration) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (rows : Rows) (checked : rowsOK q lookup rows = true)
    (canonical : canonicalChecks q lookup rows = true) (query : Query) (width : ℚ) (fs : ForecastRows)
    (accepted : predictionsOK q lookup rows query width fs = true) : Sound q lookup rows query width fs := by
  have fitted := CoupledChronologyMixture.reconstructed_mixture q lookup hn rows checked
  obtain ⟨_,⟨family,coherent⟩,_⟩ := CoupledChronologyPosteriorLaw.reconstructed_posterior q lookup hn rows checked canonical
  obtain ⟨forecasts⟩ := extend_model family hn canonical
    (fun i => (admitted accepted family i).2.1) coherent
  refine ⟨⟨family,forecasts,coherent⟩,?_⟩
  intro f g
  have projected (i : Fin rows.length) : WorldReport f g query width fs i := by
    let v := forecast fs (rows.get i)
    have valid := admitted accepted f i
    exact ⟨valid.1,world_sound (f i).world hn q (rows.get i) v.components query.channel width query.interval
      (g i).val (f i).first (f i).second (f i).clocks valid.2.2⟩
  refine ⟨projected,?_⟩
  intro name p hp
  have weightOK := sourceWeight p name hp checked
  let c := CoupledChronologyPosteriorLaw.component f p
  have positiveWeight (i : Fin rows.length) : 0 ≤ (c i).weight := by
    change (0 : ℝ) ≤ (weight p (rows.get i) : ℝ)
    exact_mod_cast weightOK _ (List.get_mem rows i)
  have evidenceI (i : Fin rows.length) := fitted_evidence (f i) (fitted.1 _ (List.get_mem rows i))
  have regular (i : Fin rows.length) : Integrable (c i).likelihood (c i).prior := by
    letI := (evidenceI i).1
    exact CoupledChronologyPrior.likelihood_integrable (f i).model (f i).prior
  have normalizer := LikelihoodMixtureMeasure.joint_mass c positiveWeight
    (fun i z => CoupledChronologyPrior.likelihood_nonnegative (f i).model z) regular
  change (unnormalized f p).real univ = ∑ i, (weight p (rows.get i) : ℝ) *
      ∫ z, physicalLikelihood (f i).model z ∂(f i).prior at normalizer
  have z := aggregate evidence _ weightOK (fun i => (evidenceI i).2)
  rw [← normalizer] at z
  have a : MassBound _ (futureMass f g p query width true) :=
    aggregate (fun r => (forecast fs r).event) _ weightOK (fun i => (projected i).2.event)
  have b : MassBound _ (futureMass f g p query width false) :=
    aggregate (fun r => (forecast fs r).complement) _ weightOK (fun i => (projected i).2.complement)
  have partition : (unnormalized f p).real univ = futureMass f g p query width true + futureMass f g p query width false := by
    rw [normalizer]
    unfold futureMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add]
    apply congrArg ((weight p (rows.get i) : ℝ) * ·)
    conv_lhs => rw [← (g i).property]
    exact (projected i).2.partition
  have independent : freshEvent f g p query width = futureMass f g p query width true := by
    unfold freshEvent futureMass
    apply Finset.sum_congr rfl
    intro i _
    have ea := (projected i).2.event
    have pos : 0 ≤ readingMass (g i).val query.channel width query.interval true (f i).prior :=
      (show (0 : ℝ) ≤ ((forecast fs (rows.get i)).event.1 : ℝ) by exact_mod_cast ea.nonnegative).trans ea.lower
    have eventEq := (projected i).2.independent
    change eventMass (g i).val query.channel width query.interval (f i).prior =
      ENNReal.ofReal (readingMass (g i).val query.channel width query.interval true (f i).prior) at eventEq
    rw [eventEq, ENNReal.toReal_ofReal pos]
  have conditional : Reported (scenario rows fs p) (freshEvent f g p query width) ((unnormalized f p).real univ) := by
    intro band issued
    unfold scenario at issued
    split at issued
    · rename_i positive
      cases Option.some.inj issued
      have denom := z.positive_of_lower positive
      refine ⟨denom,?_⟩
      rw [independent,partition]
      exact CalibratedPosteriorBounds.probability_encloses a b (partition ▸ denom)
    · contradiction
  have member : (name,scenario rows fs p) ∈ report q rows fs := List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  refine ⟨member,z,a,b,partition,independent,conditional,?_⟩
  intro band issued
  obtain ⟨bands,complete,built⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨localBand,used,found⟩ := CalibratedPosteriorStudy.map_some_member
    (Prod.snd : String × Option Band → Option Band) (report q rows fs) complete member
  obtain ⟨pos,inside⟩ := conditional localBand found
  exact ⟨pos,CalibratedPosteriorStudy.hull_contains built used _ inside⟩

private def modeMass (f : Family q lookup rows) (p : Prior) (key : String)
    (integrate : Fin rows.length → Measure (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i, (weight p (rows.get i) : ℝ) *
    weightedMass (rows.get i).2.components (modeWeight q (rows.get i) key)
      (fun v => integrate i (conditionalPrior (f i).world (f i).first (f i).second v.2.band))

/-- The same labelled draw, with an independent noise sample for its withheld instrument. -/
def freshModeEvent (f : Family q lookup rows) (g : Extensions f) (p : Prior)
    (query : Query) (width : ℚ) (key : String) : ℝ :=
  modeMass f p key (fun i μ => (eventMass (g i).val query.channel width query.interval μ).toReal)

def ModesSound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (query : Query) (width : ℚ) (fs : ForecastRows) : Prop :=
  ∀ (f : Family q lookup rows) (g : Extensions f) name p, (name,p) ∈ q.priors → ∀ key,
    Reported (modeScenario q rows fs p key) (freshModeEvent f g p query width key) (selectedMass f p key) ∧
    Reported (hull (modeReport q rows fs key)) (freshModeEvent f g p query width key) (selectedMass f p key)

theorem reconstructed_mode_prediction (q : Registration) (lookup : String → String → Option (World n))
    (rows : Rows) (checked : rowsOK q lookup rows = true) (query : Query) (width : ℚ) (fs : ForecastRows)
    (sound : Sound q lookup rows query width fs) : ModesSound q lookup rows query width fs := by
  intro f g name p hp key
  let μ (i : Fin rows.length) (v : Item) := conditionalPrior (f i).world (f i).first (f i).second v.2.band
  let fitted (i : Fin rows.length) (prior : Measure (Fin n → ℝ)) :=
    ∫ z, physicalLikelihood (g i).val.toWorldModel z ∂prior
  let read (yes : Bool) (i : Fin rows.length) (prior : Measure (Fin n → ℝ)) :=
    readingMass (g i).val query.channel width query.interval yes prior
  have componentBound (i : Fin rows.length) (v : Item) (member : v ∈ (rows.get i).2.components) :=
    ((sound.2 f g).1 i).2.components v member
  have bounds (field : Masses → Band) (integrate : Fin rows.length → Measure (Fin n → ℝ) → ℝ)
      (inside : ∀ i v, v ∈ (rows.get i).2.components →
        MassBound (field (reported (forecast fs (rows.get i)).components v.1)) (integrate i (μ i v))) :
      MassBound (modeBand q rows fs p key field) (modeMass f p key integrate) := by
    apply aggregate _ _ (sourceWeight p name hp checked)
    intro i
    apply CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ ?_ (inside i)
    intro v member
    obtain ⟨_,_,valid⟩ := componentBound i v member
    unfold modeWeight
    split
    · exact valid.admitted.1
    · exact le_rfl
  have z := bounds Masses.evidence fitted (fun i v member => by
    obtain ⟨out,found,valid⟩ := componentBound i v member
    simpa only [reported, found, Option.join_some, fitted, μ] using valid.evidence)
  have a := bounds Masses.event (read true) (fun i v member => by
    obtain ⟨out,found,valid⟩ := componentBound i v member
    simpa only [reported, found, Option.join_some, read, μ] using valid.event)
  have b := bounds Masses.complement (read false) (fun i v member => by
    obtain ⟨out,found,valid⟩ := componentBound i v member
    simpa only [reported, found, Option.join_some, read, μ] using valid.complement)
  have evidence : modeMass f p key fitted = selectedMass f p key := by
    unfold modeMass selectedMass CoupledChronologyComponentMeasure.mass
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg ((weight p (rows.get i) : ℝ) * ·)
    unfold CoupledChronologyComponentMeasure.worldMass weightedMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro v member
    obtain ⟨_,_,valid⟩ := componentBound i v member
    by_cases selected : v.1 == key
    · simpa only [modeWeight,selected,if_true,inter_univ,fitted,μ,
        (g i).property,CoupledChronologyComponentMeasure.factor] using component_fitted_mass valid
    · simp [modeWeight,selected]
  have partition : modeMass f p key fitted = modeMass f p key (read true) + modeMass f p key (read false) := by
    unfold modeMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add,← CalibratedPosteriorBounds.weightedMass_add]
    apply congrArg ((weight p (rows.get i) : ℝ) * ·)
    unfold weightedMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro v member
    obtain ⟨_,_,valid⟩ := componentBound i v member
    exact congrArg ((modeWeight q (rows.get i) key v : ℝ) * ·) valid.partition
  have independent : freshModeEvent f g p query width key = modeMass f p key (read true) := by
    unfold freshModeEvent modeMass
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg ((weight p (rows.get i) : ℝ) * ·)
    unfold weightedMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro v member
    obtain ⟨out,_,valid⟩ := componentBound i v member
    have pos : 0 ≤ read true i (μ i v) :=
      (show (0 : ℝ) ≤ ((out.getD CoupledChronologyPredictiveMeasure.zero).event.1 : ℝ) by
        exact_mod_cast valid.event.nonnegative).trans valid.event.lower
    change _ * (eventMass (g i).val query.channel width query.interval (μ i v)).toReal = _ * read true i (μ i v)
    rw [valid.independent,ENNReal.toReal_ofReal pos]
  have conditional : Reported (modeScenario q rows fs p key) (freshModeEvent f g p query width key)
      (selectedMass f p key) := by
    intro band issued
    unfold modeScenario at issued
    split at issued
    · rename_i positive
      cases Option.some.inj issued
      have denom := z.positive_of_lower positive
      rw [← evidence,independent]
      refine ⟨denom,?_⟩
      rw [partition]
      exact CalibratedPosteriorBounds.probability_encloses a b (partition ▸ denom)
    · contradiction
  refine ⟨conditional,?_⟩
  intro band issued
  have member : (name,modeScenario q rows fs p key) ∈ modeReport q rows fs key :=
    List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  obtain ⟨bands,complete,built⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨localBand,used,found⟩ := CalibratedPosteriorStudy.map_some_member
    (Prod.snd : String × Option Band → Option Band) (modeReport q rows fs key) complete member
  obtain ⟨pos,inside⟩ := conditional localBand found
  exact ⟨pos,CalibratedPosteriorStudy.hull_contains built used _ inside⟩

#print axioms scenario_defined
#print axioms kind_exact
#print axioms reconstructed_prediction
#print axioms reconstructed_mode_prediction
end
end SciCert.UQ.CoupledChronologyPredictivePosterior
