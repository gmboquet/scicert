import SciCert.UQ.CoupledPosteriorPhysicalOrder

/-! Likelihood mass of a closed window on the difference of two original
reading clocks. Clipping selects the integration region. Its normalization
remains the area of the complete original prior in every alternative. -/
namespace SciCert.UQ.CoupledLagWindowMeasure

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open AffineEventIntegral (clipBand clipBand_domain)
open CalibratedPolygonPosterior (Integrated integrate)
open CalibratedPosteriorBounds (Contains Direction MassBound)
open CalibratedPosteriorMeasure (uniformPrior targetEvent EvidenceEnclosed datedSupport datedSupport_subset)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (ageLag clocks orderLag?)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorMeasure (WorldModel registeredSensors physicalLikelihood likelihood_measurable)

structure Bands where
  evidence : Band
  event : Band
  complement : Band
  deriving DecidableEq

private def bandsOf (out : Integrated) : Bands :=
  ⟨out.masses.evidence,out.masses.event,out.masses.complement⟩

private def replay {n} (w : World n) (base : Region) (lag : Form) (withheld : List String)
    (event lagBand : Band) :=
  integrate [clipBand base lag lagBand] (base.integral []) (CalibratedPosteriorSensors.response w.target)
    event (registeredSensors w withheld) none

/-- Each eligible clipped polygon uses the original sensors and a local bound
on calibration error. A polygon of zero area contributes zero to all masses;
a constant lag in the closed window retains the whole prior. -/
def worldMasses {n} (w : World n) (withheld : List String) (event : Band)
    (first second : String) (lagBand : Band) : Option Bands := do
  let base ← CalibratedPosteriorStudy.physicalDomain w.box w.restrictions
  let lag ← (orderLag? w (some (first,second))).bind id
  let names := w.channels.map (·.name)
  if base.verified = true ∧ lagBand.1 ≤ lagBand.2 ∧ event.1 ≤ event.2 ∧
      withheld.Nodup ∧ ∀ name ∈ withheld, name ∈ names then
    let out ← replay w base lag withheld event lagBand
    if out.geometry then return bandsOf out else none
  else none

theorem inputs {n} {w : World n} {withheld event first second lagBand result}
    (run : worldMasses w withheld event first second lagBand = some result) :
    ∃ base lag out, CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base ∧
      base.verified = true ∧ orderLag? w (some (first,second)) = some (some lag) ∧
      replay w base lag withheld event lagBand = some out ∧ out.geometry = true ∧ bandsOf out = result := by
  unfold worldMasses at run
  obtain ⟨base,built,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨lag,selected,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨s,found,same⟩ := Option.bind_eq_some_iff.mp selected
  have hs : s = some lag := same
  rw [hs] at found
  dsimp only at run
  split at run
  · rename_i valid
    obtain ⟨out,integrated,finish⟩ := Option.bind_eq_some_iff.mp run
    by_cases geom : out.geometry = true
    · exact ⟨base,lag,out,built,valid.1,found,integrated,geom,by simpa [geom] using finish⟩
    · simp [geom] at finish
  · cases run

/-- Reuse the fitted calibration partition on the original-prior portion of a
registered window. The unchanged reference area normalizes every order mass. -/
def orderMasses {n} (w : World n) (withheld : List String) (event : Band)
    (first second : String) (lagBand : Band) : Option CalibratedPolygonPosterior.Masses := do
  let base ← CalibratedPosteriorStudy.physicalDomain w.box w.restrictions
  let lag ← (orderLag? w (some (first,second))).bind id
  let cuts := [clipBand base lag lagBand]
  let out ← integrate cuts (base.integral []) (CalibratedPosteriorSensors.response w.target)
    event (registeredSensors w withheld) (some lag)
  if base.verified = true ∧ out.geometry = true ∧
      CalibratedOrderMeasure.checkRegions cuts (base.integral []) (registeredSensors w withheld) lag out.masses = true
    then some out.masses else none

structure OrderBands where
  before : Band × Band
  after : Band × Band
  ties : Band × Band
  deriving DecidableEq

def OrderBands.byDirection (m : OrderBands) : Direction → Band × Band
  | .before => m.before
  | .after => m.after
  | .tie => m.ties

private def OrderBands.ofMasses (m : CalibratedPolygonPosterior.Masses) : OrderBands :=
  let pair (d : Direction) := (d.part m,d.other m)
  ⟨pair .before,pair .after,pair .tie⟩

def readOrderBands {n} (w : World n) (held : List String) (event : Band)
    (first second : String) (window : Band) : Option OrderBands :=
  (orderMasses w held event first second window).map OrderBands.ofMasses

abbrev OrderTable := List (Band × OrderBands)

def orderPair (table : OrderTable) (band : Band) (d : Direction) : Band × Band :=
  ((table.lookup band).map fun m => m.byDirection d).getD ((0,0),(0,0))

/-- Replay each distinct window once. Later arithmetic uses the verified
bands, while the labelled mixture retains every original component. -/
def orderTableOK {n} (w : World n) (withheld : List String) (event : Band)
    (first second : String) (windows : List Band) (table : OrderTable) : Bool :=
  (windows.all (fun band => (table.lookup band).isSome) && decide ((table.map Prod.fst).Nodup)) &&
  table.all (fun (band,view) =>
    decide ((orderMasses w withheld event first second band).map OrderBands.ofMasses = some view) &&
    [Direction.before,.after,.tie].all fun d =>
      decide (0 ≤ (view.byDirection d).1.1 ∧ 0 ≤ (view.byDirection d).2.1))

noncomputable section

abbrev physicalMass {n} {w : World n} {withheld} (m : WorldModel w withheld) (s : Set (Fin n → ℝ)) :=
  CoupledPosteriorPhysicalOrder.physicalMass m s

def lagSet {n : Nat} (a b : Clock) (lagBand : Band) : Set (Fin n → ℝ) :=
  {z | ProxyCalibration.inside lagBand (b.value z - a.value z)}

def targetSet {n} {w : World n} {withheld} (m : WorldModel w withheld) (event : Band) :
    Set (Fin n → ℝ) :=
  {z | ProxyCalibration.inside event
    (CoupledHistoryOriginals.signal w.targetProbe z (w.law.trajectory z) (m.targetOffset z))}

theorem lagSet_measurable (n : Nat) (a b : Clock) (q : Band) : MeasurableSet (lagSet (n := n) a b q) :=
  ((CoupledHistoryFlow.form_value_continuous n b).sub (CoupledHistoryFlow.form_value_continuous n a)).measurable
    measurableSet_Icc

theorem targetSet_measurable {n} {w : World n} {withheld} (m : WorldModel w withheld) (event : Band) :
    MeasurableSet (targetSet m event) :=
  CoupledHistoryOriginals.canonical_event_measurable w.targetProbe m.targetOffset m.targetMeasurable event

def MassesOn {n} {w : World n} {withheld} (m : WorldModel w withheld) (event : Band)
    (s : Set (Fin n → ℝ)) (result : Bands) : Prop :=
  ProxyCalibration.inside result.evidence (physicalMass m s) ∧
    ProxyCalibration.inside result.event (physicalMass m (s ∩ targetSet m event)) ∧
    ProxyCalibration.inside result.complement (physicalMass m (s ∩ (targetSet m event)ᶜ))

abbrev PhysicalMasses {n} {w : World n} {withheld} (m : WorldModel w withheld) (event : Band)
    (a b : Clock) (lagBand : Band) (result : Bands) : Prop :=
  MassesOn m event (lagSet a b lagBand) result

private theorem transport {n} {w : World n} {withheld base} (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2)
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    (∫ x in domain base.rows ∩ ((clocks (n := n)) ⁻¹' s), m.likelihood x ∂uniformPrior base) = physicalMass m s := by
  have pulled : (clocks ⁻¹' s).indicator m.likelihood = fun x => s.indicator (physicalLikelihood m) (clocks x) := by
    funext x
    by_cases h : clocks x ∈ s
    · simp only [indicator_of_mem (show x ∈ clocks ⁻¹' s from h),indicator_of_mem h] <;> rfl
    · rw [indicator_of_notMem (show x ∉ clocks ⁻¹' s from h),indicator_of_notMem h]
  rw [← setIntegral_indicator ((CoupledPosteriorDomain.clocks_continuous n).measurable hs),pulled]
  exact CoupledPosteriorPrior.original_prior_integral w hn built _ ((likelihood_measurable m).indicator hs)

theorem full_evidence {n} {w : World n} {withheld base} (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2)
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base) :
    m.evidence base = physicalMass m univ := by
  simpa [WorldModel.evidence] using transport m hn built univ MeasurableSet.univ

theorem full_event_masses {n} {w : World n} {withheld base} (m : WorldModel w withheld)
    (hn : n = 1 ∨ n = 2)
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base) (event : Band) :
    m.eventMass base event = physicalMass m (targetSet m event) ∧
      m.complementMass base event = physicalMass m (targetSet m event)ᶜ := by
  have ht := targetSet_measurable m event
  have selected : targetEvent m.target event = clocks ⁻¹' targetSet m event := rfl
  have measured : MeasurableSet (targetEvent m.target event) :=
    selected.symm ▸ (CoupledPosteriorDomain.clocks_continuous n).measurable ht
  constructor
  · rw [WorldModel.eventMass,setIntegral_indicator measured,selected,transport m hn built _ ht]
  · rw [WorldModel.complementMass,setIntegral_indicator measured.compl,selected,← preimage_compl,
      transport m hn built _ ht.compl]

/-- A collection of original-prior cells may represent a physical event up
to a Lebesgue null set, as happens for a clipped strict affine inequality. -/
theorem regional_masses {n} {w : World n} {withheld base cuts out}
    (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) (event : Band) (s : Set (Fin n → ℝ))
    (hs : MeasurableSet s)
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (verified : base.verified = true)
    (run : integrate cuts (base.integral []) (CalibratedPosteriorSensors.response w.target)
      event (registeredSensors w withheld) none = some out)
    (geometry : out.geometry = true)
    (sub : ∀ d ∈ cuts, domain d.rows ⊆ domain base.rows)
    (disjoint : cuts.Pairwise (fun a b => AEDisjoint volume (domain a.rows) (domain b.rows)))
    (source : datedSupport cuts =ᵐ[volume] (domain base.rows ∩ (clocks (n := n) ⁻¹' s) : Set (Fin 2 → ℝ))) :
    MassesOn m event s ⟨out.masses.evidence,out.masses.event,out.masses.complement⟩ := by
  let t := targetSet m event
  have ht : MeasurableSet t := targetSet_measurable m event
  have selected : targetEvent m.target event = clocks ⁻¹' t := rfl
  have measured : MeasurableSet (targetEvent m.target event) :=
    selected.symm ▸ (CoupledPosteriorDomain.clocks_continuous n).measurable ht
  have fitted (d : Region) (used : d ∈ cuts) :
      CalibratedPosteriorMeasure.FittedReadings d (registeredSensors w withheld) m.reading :=
    (ae_mono (Measure.restrict_mono (sub d used) le_rfl)) (m.fittedReadings hn built)
  have bounds := CalibratedPosteriorMeasure.integrate_uniform_enclosed base verified cuts
    (CalibratedPosteriorSensors.response w.target) event (registeredSensors w withheld) none run geometry
    sub disjoint m.reading m.target measured fitted
    (fun _ _ sensor used flag => (m.reading_measurable sensor used flag).aemeasurable)
    (fun d used x inside => m.target_enclosed hn built x (sub d used inside))
  have restrict_eq (u : Set (Fin 2 → ℝ)) :
      (datedSupport cuts ∩ u : Set (Fin 2 → ℝ)) =ᵐ[volume]
        (domain base.rows ∩ (clocks (n := n) ⁻¹' s) ∩ u : Set (Fin 2 → ℝ)) := by
    rw [Filter.eventuallyEq_set] at source ⊢
    filter_upwards [source] with x same
    exact and_congr same Iff.rfl
  have transport_eq (l r : Set (Fin 2 → ℝ)) (hl : l ⊆ domain base.rows) (hr : r ⊆ domain base.rows)
      (eq : l =ᵐ[volume] r) :
      (∫ x in l, m.likelihood x ∂uniformPrior base) = ∫ x in r, m.likelihood x ∂uniformPrior base := by
    rw [CalibratedPosteriorMeasure.uniformPrior_integral base verified l hl,
      CalibratedPosteriorMeasure.uniformPrior_integral base verified r hr,setIntegral_congr_set eq]
  have uniform_source := transport_eq _ _ (datedSupport_subset cuts sub) inter_subset_left source
  have yes := transport_eq _ _ (inter_subset_left.trans (datedSupport_subset cuts sub))
    (inter_subset_left.trans inter_subset_left) (restrict_eq (targetEvent m.target event))
  have no := transport_eq _ _ (inter_subset_left.trans (datedSupport_subset cuts sub))
    (inter_subset_left.trans inter_subset_left) (restrict_eq (targetEvent m.target event)ᶜ)
  have event_source : (domain base.rows ∩ ((clocks (n := n)) ⁻¹' s)) ∩ targetEvent m.target event =
      domain base.rows ∩ clocks ⁻¹' (s ∩ t) := by
    simp only [selected,preimage_inter,inter_assoc]
  have other_source : (domain base.rows ∩ ((clocks (n := n)) ⁻¹' s)) ∩ (targetEvent m.target event)ᶜ =
      domain base.rows ∩ clocks ⁻¹' (s ∩ tᶜ) := by
    simp only [selected,preimage_inter,preimage_compl,inter_assoc]
  change EvidenceEnclosed out.masses
      (∫ x in datedSupport cuts, m.likelihood x ∂uniformPrior base)
      (∫ x in datedSupport cuts, (targetEvent m.target event).indicator m.likelihood x ∂uniformPrior base)
      (∫ x in datedSupport cuts, (targetEvent m.target event)ᶜ.indicator m.likelihood x ∂uniformPrior base) at bounds
  rw [setIntegral_indicator measured,setIntegral_indicator measured.compl,yes,no,uniform_source,event_source,other_source,
    transport m hn built s hs,transport m hn built (s ∩ t) (hs.inter ht),
    transport m hn built (s ∩ tᶜ) (hs.inter ht.compl)] at bounds
  exact bounds

theorem window_order_masses {n} (w : World n) (hn : n = 1 ∨ n = 2)
    (withheld : List String) (event : Band) (first second : String) (lagBand : Band)
    (m : WorldModel w withheld) (a b : Clock) (named : NamedClocks w first second a b)
    {out : CalibratedPolygonPosterior.Masses}
    (run : orderMasses w withheld event first second lagBand = some out) (d : Direction) :
    Contains (d.part out) (physicalMass m (lagSet a b lagBand ∩ CoupledPosteriorPhysicalOrder.clockEvent d a b)) ∧
    Contains (d.other out) (physicalMass m (lagSet a b lagBand ∩ (CoupledPosteriorPhysicalOrder.clockEvent d a b)ᶜ)) := by
  unfold orderMasses at run
  obtain ⟨base,built,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨lag,found,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨someLag,ordered,foundLag⟩ := Option.bind_eq_some_iff.mp found
  have recovered : someLag = some lag := foundLag
  rw [recovered] at ordered
  obtain ⟨different,_,_,_⟩ := CoupledPosteriorPhysicalOrder.clock_pair ordered
  have same : lag = ageLag n a b := by
    obtain ⟨_,_,hfirst,hsecond,dfa,dsa,rfl,rfl⟩ := named
    simpa [orderLag?,different,hfirst,hsecond,dfa,dsa] using ordered.symm
  subst lag
  dsimp only at run
  obtain ⟨replayed,accepted,run⟩ := Option.bind_eq_some_iff.mp run
  split at run
  next ok =>
    cases Option.some.inj run
    let cut := clipBand base (ageLag n a b) lagBand
    have source : domain cut.rows = domain base.rows ∩ ((clocks (n := n)) ⁻¹' lagSet a b lagBand) := by
      rw [show cut = clipBand base (ageLag n a b) lagBand from rfl,clipBand_domain]
      ext x
      change (x ∈ domain base.rows ∧ ProxyCalibration.inside lagBand ((ageLag n a b).realValue x)) ↔
        (x ∈ domain base.rows ∧ ProxyCalibration.inside lagBand
          (b.value (clocks x : Fin n → ℝ) - a.value (clocks (n := n) x)))
      rw [CoupledPosteriorOriginals.original_lag_value hn]
    have sub : ∀ r ∈ [cut], domain r.rows ⊆ domain base.rows := by
      intro r mem
      obtain rfl : r = cut := by simpa using mem
      exact source.symm ▸ inter_subset_left
    have measured (r : Region) (_ : r ∈ [cut]) (s : CalibratedPolygonPosterior.Sensor)
        (used : s ∈ registeredSensors w withheld) (fit : s.fitted = true) :
        AEMeasurable (m.reading s.name) (volume.restrict (domain r.rows)) :=
      (m.reading_measurable s used fit).aemeasurable
    have bounds := CalibratedOrderMeasure.integrate_uniform_order_regions base ok.1 [cut]
      (CalibratedPosteriorSensors.response w.target) event (registeredSensors w withheld) (ageLag n a b)
      accepted ok.2.1 ok.2.2 sub (by simp) m.reading
      (fun r used => (ae_mono (Measure.restrict_mono (sub r used) le_rfl)) (m.fittedReadings hn built))
      measured d
    let choice := CoupledPosteriorPhysicalOrder.clockEvent (n := n) d a b
    have measurable := CoupledPosteriorPhysicalOrder.clockEvent_measurable n d a b
    have selected : CalibratedOrderMeasure.selection d (ageLag n a b) = clocks ⁻¹' choice :=
      CoupledPosteriorPhysicalOrder.original_selection hn d a b
    have folded (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
        (∫ x in datedSupport [cut], (clocks ⁻¹' s).indicator m.likelihood x ∂uniformPrior base) =
          physicalMass m (lagSet a b lagBand ∩ s) := by
      rw [setIntegral_indicator ((CoupledPosteriorDomain.clocks_continuous n).measurable hs)]
      simp only [datedSupport,union_empty,source,inter_assoc,← preimage_inter]
      exact transport m hn built _ ((lagSet_measurable n a b lagBand).inter hs)
    have yes := bounds.2.1
    have no := bounds.2.2
    change Contains _ (∫ x in datedSupport [cut],
      (CalibratedOrderMeasure.selection d (ageLag n a b)).indicator m.likelihood x ∂uniformPrior base) at yes
    change Contains _ (∫ x in datedSupport [cut],
      (CalibratedOrderMeasure.selection d (ageLag n a b))ᶜ.indicator m.likelihood x ∂uniformPrior base) at no
    rw [selected,folded choice measurable] at yes
    rw [selected,← preimage_compl,folded choiceᶜ measurable.compl] at no
    exact ⟨yes,no⟩
  next => cases run

theorem checked_window_order {n} (w : World n) (hn : n = 1 ∨ n = 2)
    (withheld : List String) (event : Band) (first second : String)
    (m : WorldModel w withheld) (a b : Clock) (named : NamedClocks w first second a b)
    {windows : List Band} {table : OrderTable}
    (checked : orderTableOK w withheld event first second windows table = true)
    {band : Band} (used : band ∈ windows) (d : Direction) :
    let s := CoupledPosteriorPhysicalOrder.clockEvent (n := n) d a b
    let bounds := orderPair table band d
    MassBound bounds.1 (physicalMass m (lagSet a b band ∩ s)) ∧
      MassBound bounds.2 (physicalMass m (lagSet a b band ∩ sᶜ)) := by
  have coverage := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 band used
  cases known : table.lookup band with
  | none => simp [known] at coverage
  | some view =>
    have member : (band,view) ∈ table := by
      obtain ⟨left,right,rfl,_⟩ := List.lookup_eq_some_iff.mp known
      simp
    have confirmed := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (band,view) member)
    have replayed : (orderMasses w withheld event first second band).map OrderBands.ofMasses = some view :=
      of_decide_eq_true confirmed.1
    obtain ⟨out,run,same⟩ := Option.map_eq_some_iff.mp replayed
    have nonnegative := of_decide_eq_true (List.all_eq_true.mp confirmed.2 d (by cases d <;> simp))
    have matchPair : orderPair table band d = (d.part out,d.other out) := by
      simp only [orderPair,known,Option.map_some,Option.getD_some,← same]
      cases d <;> rfl
    have sign : 0 ≤ (orderPair table band d).1.1 ∧ 0 ≤ (orderPair table band d).2.1 := by
      simpa [orderPair,known] using nonnegative
    have enclosed := window_order_masses w hn withheld event first second band m a b named run d
    change MassBound (orderPair table band d).1 _ ∧ MassBound (orderPair table band d).2 _
    rw [matchPair] at sign ⊢
    exact ⟨⟨sign.1,enclosed.1.1,enclosed.1.2⟩,⟨sign.2,enclosed.2.1,enclosed.2.2⟩⟩

private theorem clipped_masses {n} (w : World n) (hn : n = 1 ∨ n = 2)
    (withheld : List String) (event lagBand : Band) (m : WorldModel w withheld) (a b : Clock)
    {base out} (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (verified : base.verified = true) (run : replay w base (ageLag n a b) withheld event lagBand = some out)
    (geometry : out.geometry = true) : PhysicalMasses m event a b lagBand (bandsOf out) := by
  let cut := clipBand base (ageLag n a b) lagBand
  let s := lagSet (n := n) a b lagBand
  have source : domain cut.rows = domain base.rows ∩ ((clocks (n := n)) ⁻¹' s) := by
    rw [show cut = clipBand base (ageLag n a b) lagBand from rfl,clipBand_domain]
    ext x
    change (x ∈ domain base.rows ∧ ProxyCalibration.inside lagBand ((ageLag n a b).realValue x)) ↔
      (x ∈ domain base.rows ∧ ProxyCalibration.inside lagBand
        (b.value (clocks x : Fin n → ℝ) - a.value (clocks (n := n) x)))
    rw [CoupledPosteriorOriginals.original_lag_value hn]
  have sub : domain cut.rows ⊆ domain base.rows := source.symm ▸ inter_subset_left
  exact regional_masses m hn event s (lagSet_measurable n a b lagBand) built verified
    (cuts := [cut]) run geometry (by simpa using sub) (by simp)
    (by simp only [datedSupport,union_empty,source] <;> rfl)

/-- The clock names, their common datum and both physical event tests are recovered
from the original world. The complement is taken inside the selected lag window. -/
theorem original_world_masses {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (lagBand : Band) (m : WorldModel w withheld) {result : Bands}
    (run : worldMasses w withheld event first second lagBand = some result) :
    ∃ a b, NamedClocks w first second a b ∧ PhysicalMasses m event a b lagBand result := by
  obtain ⟨base,lag,out,built,ok,found,accepted,geometry,rfl⟩ := inputs run
  obtain ⟨_,a,b,named,rfl⟩ := CoupledPosteriorPhysicalOrder.clock_pair found
  exact ⟨a,b,named,clipped_masses w hn withheld event lagBand m a b built ok accepted geometry⟩

theorem named_world_masses {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (lagBand : Band) (m : WorldModel w withheld)
    (a b : Clock) (named : NamedClocks w first second a b) {result : Bands}
    (run : worldMasses w withheld event first second lagBand = some result) :
    PhysicalMasses m event a b lagBand result := by
  obtain ⟨a',b',named',masses⟩ := original_world_masses w hn withheld event first second lagBand m run
  obtain ⟨c,d,hc,hd,_,_,rfl,rfl⟩ := named
  obtain ⟨e,f,he,hf,_,_,rfl,rfl⟩ := named'
  rw [hc] at he
  rw [hd] at hf
  cases Option.some.inj he
  cases Option.some.inj hf
  exact masses

theorem window_partition {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (lagBand : Band) (m : WorldModel w withheld)
    (a b : Clock) (s : Set (Fin n → ℝ)) (measured : MeasurableSet s) {result : Bands}
    (run : worldMasses w withheld event first second lagBand = some result) :
    physicalMass m (lagSet a b lagBand) = physicalMass m (lagSet a b lagBand ∩ s) +
      physicalMass m (lagSet a b lagBand ∩ sᶜ) := by
  obtain ⟨base,_,out,built,ok,_,accepted,_,_⟩ := inputs run
  have fi := CoupledPosteriorMeasure.physical_likelihood_integrable m hn built ok
    (CalibratedPolygonPosterior.integrate_valid accepted).1
  have hs := lagSet_measurable n a b lagBand
  simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,
    integral_indicator hs,integral_indicator (hs.inter measured),integral_indicator (hs.inter measured.compl)]
  exact (integral_inter_add_diff measured (fi.integrableOn (s := lagSet a b lagBand))).symm

theorem named_world_partition {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (lagBand : Band) (m : WorldModel w withheld)
    (a b : Clock) (_named : NamedClocks w first second a b) {result : Bands}
    (run : worldMasses w withheld event first second lagBand = some result) :
    physicalMass m (lagSet a b lagBand) = physicalMass m (lagSet a b lagBand ∩ targetSet m event) +
      physicalMass m (lagSet a b lagBand ∩ (targetSet m event)ᶜ) :=
  window_partition w hn withheld event first second lagBand m a b _ (targetSet_measurable m event) run

theorem named_world_mass_order {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (lagBand : Band) (m : WorldModel w withheld)
    (a b : Clock) (_named : NamedClocks w first second a b) {result : Bands}
    (run : worldMasses w withheld event first second lagBand = some result) :
    0 ≤ physicalMass m (lagSet a b lagBand ∩ targetSet m event) ∧
      physicalMass m (lagSet a b lagBand ∩ targetSet m event) ≤ physicalMass m (lagSet a b lagBand) ∧
      0 ≤ physicalMass m (lagSet a b lagBand) ∧ physicalMass m (lagSet a b lagBand) ≤ physicalMass m univ := by
  obtain ⟨base,_,out,built,ok,_,accepted,_,_⟩ := inputs run
  have fi := CoupledPosteriorMeasure.physical_likelihood_integrable m hn built ok
    (CalibratedPolygonPosterior.integrate_valid accepted).1
  have pos (z : Fin n → ℝ) : 0 ≤ physicalLikelihood m z :=
    CalibratedPosteriorMeasure.registeredLikelihood_nonnegative _ _ _
  have hs := lagSet_measurable n a b lagBand
  have ht := targetSet_measurable m event
  simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,integral_indicator hs,
    integral_indicator (hs.inter ht),indicator_univ]
  exact ⟨setIntegral_nonneg (hs.inter ht) (fun z _ => pos z),
    setIntegral_mono_set fi.integrableOn (Filter.Eventually.of_forall pos)
      (Filter.Eventually.of_forall fun _ h => h.1),
    setIntegral_nonneg hs (fun z _ => pos z),setIntegral_le_integral fi (Filter.Eventually.of_forall pos)⟩

/-- The lag window and its strict complement partition the posterior support,
including original priors that place positive mass on the window boundary. -/
structure OutsidePartition {n} {w : World n} {withheld} (m : WorldModel w withheld)
    (s t : Set (Fin n → ℝ)) : Prop where
  fullTarget : physicalMass m univ = physicalMass m t + physicalMass m tᶜ
  fullLag : physicalMass m univ = physicalMass m s + physicalMass m sᶜ
  targetLag : physicalMass m t = physicalMass m (s ∩ t) + physicalMass m (sᶜ ∩ t)
  otherLag : physicalMass m tᶜ = physicalMass m (s ∩ tᶜ) + physicalMass m (sᶜ ∩ tᶜ)
  outside : 0 ≤ physicalMass m sᶜ
  outsideTarget : 0 ≤ physicalMass m (sᶜ ∩ t)
  outsideOther : 0 ≤ physicalMass m (sᶜ ∩ tᶜ)

theorem named_world_outside_partition {n} {w : World n} {withheld event first second lagBand result}
    (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) (a b : Clock)
    (run : worldMasses w withheld event first second lagBand = some result) :
    OutsidePartition m (lagSet a b lagBand) (targetSet m event) := by
  obtain ⟨_,_,_,built,ok,_,accepted,_,_⟩ := inputs run
  have fi := CoupledPosteriorMeasure.physical_likelihood_integrable m hn built ok
    (CalibratedPolygonPosterior.integrate_valid accepted).1
  have split (s t : Set (Fin n → ℝ)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      physicalMass m t = physicalMass m (s ∩ t) + physicalMass m (sᶜ ∩ t) := by
    rw [inter_comm s t,inter_comm sᶜ t]
    simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,integral_indicator ht,
      integral_indicator (ht.inter hs),integral_indicator (ht.inter hs.compl)]
    exact (integral_inter_add_diff hs (fi.integrableOn (s := t))).symm
  have nonnegative (u : Set (Fin n → ℝ)) (hu : MeasurableSet u) : 0 ≤ physicalMass m u := by
    simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,integral_indicator hu]
    exact setIntegral_nonneg hu (fun _ _ => CalibratedPosteriorMeasure.registeredLikelihood_nonnegative _ _ _)
  have hs := lagSet_measurable n a b lagBand
  have ht := targetSet_measurable m event
  exact ⟨by simpa only [inter_univ] using split _ univ ht MeasurableSet.univ,
    by simpa only [inter_univ] using split _ univ hs MeasurableSet.univ,
    split _ _ hs ht,split _ _ hs ht.compl,nonnegative _ hs.compl,
    nonnegative _ (hs.compl.inter ht),nonnegative _ (hs.compl.inter ht.compl)⟩

#print axioms original_world_masses
#print axioms named_world_masses
#print axioms named_world_partition
#print axioms named_world_mass_order
#print axioms full_evidence
#print axioms full_event_masses
#print axioms regional_masses
#print axioms window_order_masses
#print axioms checked_window_order
#print axioms named_world_outside_partition

end
end SciCert.UQ.CoupledLagWindowMeasure
