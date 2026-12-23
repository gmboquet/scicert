import SciCert.UQ.CoupledChronologyPosteriorLaw

/-! The label drawn in the registered chronology mixture is retained in the
sample space. Two labels may use the same lag window. Their likelihoods use
the same physical history in a world, while their prior weights remain separate. -/
namespace SciCert.UQ.CoupledChronologyComponentMeasure

open MeasureTheory Set
open scoped ENNReal BigOperators
open AffinePolygonMoments (Band)
open CoupledHistoryOriginals (World)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Rows Entry rowsOK weight)
open CoupledChronologyPosteriorLaw (Realization Family Point OrderTables orderTable orderChecks)
open CoupledLagWindowMeasure (Bands lagSet targetSet physicalMass orderPair)
open CoupledPosteriorMeasure (physicalLikelihood)
open CalibratedPosteriorMixture (Prior)
open CalibratedPosteriorBounds (weightedBand weightedMass MassBound Direction)
open LikelihoodMixtureMeasure (joint posterior)
open LikelihoodMixtureEvents (sectionEvent)

abbrev Item := String × CoupledChronologyPrior.Component

def componentWeight (q : Registration) (r : Entry) (v : Item) : ℚ :=
  (((q.worldWeights.lookup r.1).getD []).lookup v.1).getD 0

def factor (q : Registration) (r : Entry) (v : Item) : ℚ :=
  componentWeight q r v / v.2.probability

def worldBand (q : Registration) (r : Entry) (keep : String → Bool) (get : Bands → Band) : Band :=
  weightedBand r.2.components (fun v => if keep v.1 then factor q r v else 0) (fun v => get v.2.masses)

def bands (q : Registration) (r : Entry) (keep : String → Bool) : Bands :=
  ⟨worldBand q r keep Bands.evidence,worldBand q r keep Bands.event,worldBand q r keep Bands.complement⟩

def selectedBands (q : Registration) (r : Entry) (key : String) := bands q r (· == key)
def otherBands (q : Registration) (r : Entry) (key : String) := bands q r (· != key)

def aggregateBand (q : Registration) (rows : Rows) (p : Prior) (keep : String → Bool) (get : Bands → Band) :=
  weightedBand rows (weight p) (fun r => worldBand q r keep get)

private def worldOrderBand (q : Registration) (r : Entry) (tables : OrderTables) (key : String)
    (d : Direction) (field : Band × Band → Band) : Band :=
  weightedBand r.2.components (fun v => if v.1 == key then factor q r v else 0)
    (fun v => field (orderPair (orderTable tables r) v.2.band d))

def modeOrderBand (q : Registration) (rows : Rows) (p : Prior) (tables : OrderTables) (key : String)
    (d : Direction) (field : Band × Band → Band) : Band :=
  weightedBand rows (weight p) (fun r => worldOrderBand q r tables key d field)

def lowerChecks (rows : Rows) : Bool :=
  rows.all fun r => r.2.components.all fun v => decide (0 ≤ v.2.masses.evidence.1 ∧
    0 ≤ v.2.masses.event.1 ∧ 0 ≤ v.2.masses.complement.1)

noncomputable section

variable {n : Nat} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}

def worldMass {r : Entry} (x : Realization q lookup r) (keep : String → Bool) (s : Set (Point n)) : ℝ :=
  weightedMass r.2.components (fun v => if keep v.1 then factor q r v else 0)
    (fun v => physicalMass x.model (lagSet x.first x.second v.2.band ∩ s))

def mass (f : Family q lookup rows) (p : Prior) (keep : String → Bool) (s : Fin rows.length → Set (Point n)) : ℝ :=
  ∑ i, (weight p (rows.get i) : ℝ) * worldMass (f i) keep (s i)

def fullMass (f : Family q lookup rows) (p : Prior) := mass f p (fun _ => true) (fun _ => univ)
def selectedMass (f : Family q lookup rows) (p : Prior) (key : String) := mass f p (· == key) (fun _ => univ)
def otherMass (f : Family q lookup rows) (p : Prior) (key : String) := mass f p (· != key) (fun _ => univ)
def selectedEvent (f : Family q lookup rows) (p : Prior) (key : String) :=
  mass f p (· == key) (fun i => targetSet (f i).model q.event)
def selectedComplement (f : Family q lookup rows) (p : Prior) (key : String) :=
  mass f p (· == key) (fun i => (targetSet (f i).model q.event)ᶜ)

def orderSections (f : Family q lookup rows) (d : Direction) (i : Fin rows.length) : Set (Point n) :=
  CoupledPosteriorPhysicalOrder.clockEvent d (f i).first (f i).second

theorem orderSections_measurable (f : Family q lookup rows) (d : Direction) (i : Fin rows.length) :
    MeasurableSet (orderSections f d i) :=
  CoupledPosteriorPhysicalOrder.clockEvent_measurable n d (f i).first (f i).second

private theorem slotSource {r : Entry} (hr : r ∈ rows) (ok : rowsOK q lookup rows = true)
    (x : Realization q lookup r) (v : Item) (hv : v ∈ r.2.components) :
    CoupledChronologyPrior.component x.world q.withheld q.event q.first q.second v.2.band = some v.2 ∧
    0 ≤ componentWeight q r v ∧ 0 ≤ v.2.probability ∧ (componentWeight q r v = 0 ∨ 0 < v.2.probability) := by
  have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r hr
  simp only [x.registered,x.recovered] at check
  have both := Bool.and_eq_true_iff.mp check
  obtain ⟨_,_,_,_,_,_,weighted⟩ := of_decide_eq_true both.1
  have mem : (componentWeight q r v,v.2) ∈ CoupledChronologyMixture.components q r :=
    List.mem_map.mpr ⟨v,hv,by cases v; rfl⟩
  unfold CoupledChronologyPrior.worldBands at weighted
  split at weighted
  · rename_i valid
    obtain ⟨sign,geo,_,null⟩ := of_decide_eq_true (List.all_eq_true.mp valid.2 _ mem)
    exact ⟨of_decide_eq_true (List.all_eq_true.mp both.2 v hv),sign,geo,null⟩
  · cases weighted

private theorem sourceWeight (p : Prior) (name : String) (hp : (name,p) ∈ q.priors)
    (ok : rowsOK q lookup rows = true) (r : Entry) (hr : r ∈ rows) : 0 ≤ weight p r := by
  have prior := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 (name,p) hp
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp prior).2 r hr)).2

private theorem sum_get {ι α : Type*} [AddCommMonoid α] (xs : List ι) (f : ι → α) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) :=
  ((congrArg List.sum (List.ofFn_getElem_eq_map xs f)).symm).trans (Fin.sum_ofFn _)

private theorem aggregate_bound (p : Prior) (name : String) (hp : (name,p) ∈ q.priors)
    (ok : rowsOK q lookup rows = true) (f : Family q lookup rows) (keep : String → Bool)
    (g : Entry → Band) (s : Fin rows.length → Set (Point n))
    (checked : ∀ i, MassBound (g (rows.get i)) (worldMass (f i) keep (s i))) :
    MassBound (weightedBand rows (weight p) g) (mass f p keep s) := by
  have left := sum_get rows (fun r => weight p r * (g r).1)
  have right := sum_get rows (fun r => weight p r * (g r).2)
  change MassBound (((rows.map _).sum),((rows.map _).sum)) _
  rw [left,right]
  have scaled (i : Fin rows.length) := (checked i).scale (sourceWeight p name hp ok _ (List.get_mem rows i))
  constructor
  · exact Finset.sum_nonneg (fun i _ => (scaled i).nonnegative)
  · push_cast
    exact Finset.sum_le_sum (fun i _ => by simpa [CalibratedPosteriorBounds.scaleBand] using (scaled i).lower)
  · push_cast
    exact Finset.sum_le_sum (fun i _ => by simpa [CalibratedPosteriorBounds.scaleBand] using (scaled i).upper)

theorem world_bounds {r : Entry} (hr : r ∈ rows) (hn : n = 1 ∨ n = 2)
    (ok : rowsOK q lookup rows = true) (low : lowerChecks rows = true)
    (x : Realization q lookup r) (keep : String → Bool) :
    MassBound (worldBand q r keep Bands.evidence) (worldMass x keep univ) ∧
    MassBound (worldBand q r keep Bands.event) (worldMass x keep (targetSet x.model q.event)) ∧
    MassBound (worldBand q r keep Bands.complement) (worldMass x keep (targetSet x.model q.event)ᶜ) := by
  have source := slotSource hr ok x
  have nonnegative (v : Item) (hv : v ∈ r.2.components) :
      0 ≤ (if keep v.1 then factor q r v else 0) := by
    split
    · exact div_nonneg (source v hv).2.1 (source v hv).2.2.1
    · exact le_rfl
  have each (v : Item) (hv : v ∈ r.2.components) :=
    CoupledChronologyPrior.component_masses x.world hn q.withheld q.event q.first q.second v.2.band
      x.model x.first x.second x.clocks (source v hv).1
  have lower (v : Item) (hv : v ∈ r.2.components) :
      0 ≤ v.2.masses.evidence.1 ∧ 0 ≤ v.2.masses.event.1 ∧ 0 ≤ v.2.masses.complement.1 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp low r hr) v hv)
  refine ⟨CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ nonnegative ?_,
    CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ nonnegative ?_,
    CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ nonnegative ?_⟩
  · intro v hv
    simpa only [inter_univ] using (show MassBound v.2.masses.evidence
      (physicalMass x.model (lagSet x.first x.second v.2.band)) from
        ⟨(lower v hv).1,(each v hv).1.1,(each v hv).1.2⟩)
  · intro v hv
    exact ⟨(lower v hv).2.1,(each v hv).2.1.1,(each v hv).2.1.2⟩
  · intro v hv
    exact ⟨(lower v hv).2.2,(each v hv).2.2.1,(each v hv).2.2.2⟩

theorem selected_bounds (q : Registration) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (rows : Rows) (ok : rowsOK q lookup rows = true) (low : lowerChecks rows = true)
    (f : Family q lookup rows) (name : String) (p : Prior) (hp : (name,p) ∈ q.priors) (key : String) :
    MassBound (aggregateBand q rows p (· == key) Bands.evidence) (selectedMass f p key) ∧
    MassBound (aggregateBand q rows p (· == key) Bands.event) (selectedEvent f p key) ∧
    MassBound (aggregateBand q rows p (· == key) Bands.complement) (selectedComplement f p key) ∧
    MassBound (aggregateBand q rows p (· != key) Bands.evidence) (otherMass f p key) := by
  have each (i : Fin rows.length) (keep) := world_bounds (List.get_mem rows i) hn ok low (f i) keep
  have bound (keep : String → Bool) (field : Bands → Band) (s : Fin rows.length → Set (Point n))
      (hs : ∀ i, MassBound (worldBand q (rows.get i) keep field) (worldMass (f i) keep (s i))) :=
    aggregate_bound p name hp ok f keep (fun r => worldBand q r keep field) s hs
  exact ⟨bound _ _ _ (fun i => (each i _).1),bound _ _ _ (fun i => (each i _).2.1),
    bound _ _ _ (fun i => (each i _).2.2),bound _ _ _ (fun i => (each i _).1)⟩

theorem mode_order_bounds (hn : n = 1 ∨ n = 2) (ok : rowsOK q lookup rows = true)
    {tables : OrderTables} (checked : orderChecks q lookup rows tables = true)
    (f : Family q lookup rows) (name : String) (p : Prior) (hp : (name,p) ∈ q.priors) (key : String) (d : Direction) :
    MassBound (modeOrderBand q rows p tables key d Prod.fst) (mass f p (· == key) (orderSections f d)) ∧
    MassBound (modeOrderBand q rows p tables key d Prod.snd) (mass f p (· == key) (fun i => (orderSections f d i)ᶜ)) := by
  have each (i : Fin rows.length) :
      MassBound (worldOrderBand q (rows.get i) tables key d Prod.fst) (worldMass (f i) (· == key) (orderSections f d i)) ∧
      MassBound (worldOrderBand q (rows.get i) tables key d Prod.snd) (worldMass (f i) (· == key) (orderSections f d i)ᶜ) := by
    let r := rows.get i
    let x := f i
    have registered := CoupledChronologyPosteriorLaw.checked_order_table checked (List.get_mem rows i)
      x.registered x.recovered
    have localMass (v : Item) (used : v ∈ r.2.components) :
        MassBound (orderPair (orderTable tables r) v.2.band d).1
          (physicalMass x.model (lagSet x.first x.second v.2.band ∩ orderSections f d i)) ∧
        MassBound (orderPair (orderTable tables r) v.2.band d).2
          (physicalMass x.model (lagSet x.first x.second v.2.band ∩ (orderSections f d i)ᶜ)) := by
      have present : v.2.band ∈ (CoupledChronologyMixture.components q r).map (fun c => c.2.band) := by
        rw [CoupledChronologyMixture.components,List.map_map]
        exact List.mem_map.mpr ⟨v,used,rfl⟩
      exact CoupledLagWindowMeasure.checked_window_order x.world hn q.withheld q.event q.first q.second
        x.model x.first x.second x.clocks registered present d
    have positive (v : Item) (used : v ∈ r.2.components) : 0 ≤ (if v.1 == key then factor q r v else 0) := by
      split
      · have sign := slotSource (List.get_mem rows i) ok x v used
        exact div_nonneg sign.2.1 sign.2.2.1
      · exact le_rfl
    exact ⟨CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ positive (fun v used => (localMass v used).1),
      CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ positive (fun v used => (localMass v used).2)⟩
  exact ⟨aggregate_bound p name hp ok f _ _ _ (fun i => (each i).1),
    aggregate_bound p name hp ok f _ _ _ (fun i => (each i).2)⟩

private theorem issued {n} {w : World n} {held event first second band c}
    (run : CoupledChronologyPrior.component w held event first second band = some c) :
    CoupledLagWindowMeasure.worldMasses w held event first second band = some c.masses := by
  unfold CoupledChronologyPrior.component at run
  obtain ⟨m,found,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨base,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨lag,_,same⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj same
  exact found

theorem selected_partition_by (q : Registration) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (rows : Rows) (ok : rowsOK q lookup rows = true)
    (f : Family q lookup rows) (p : Prior) (key : String)
    (s : Fin rows.length → Set (Point n)) (measurable : ∀ i, MeasurableSet (s i)) :
    selectedMass f p key = mass f p (· == key) s + mass f p (· == key) (fun i => (s i)ᶜ) := by
  unfold selectedMass mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  apply congrArg (_ * ·)
  unfold worldMass
  rw [← CalibratedPosteriorBounds.weightedMass_add]
  unfold weightedMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  simp only [inter_univ]
  apply congrArg (_ * ·)
  exact CoupledLagWindowMeasure.window_partition (f i).world hn q.withheld q.event q.first q.second
    v.2.band (f i).model (f i).first (f i).second (s i) (measurable i)
    (issued (slotSource (List.get_mem rows i) ok (f i) v hv).1)

theorem selected_partition (q : Registration) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (rows : Rows) (ok : rowsOK q lookup rows = true)
    (f : Family q lookup rows) (_name : String) (p : Prior) (_hp : (_name,p) ∈ q.priors) (key : String) :
    selectedMass f p key = selectedEvent f p key + selectedComplement f p key :=
  selected_partition_by q lookup hn rows ok f p key _ (fun i => CoupledLagWindowMeasure.targetSet_measurable (f i).model q.event)

theorem full_partition (q : Registration) (lookup : String → String → Option (World n))
    (_hn : n = 1 ∨ n = 2) (rows : Rows) (_ok : rowsOK q lookup rows = true)
    (f : Family q lookup rows) (name : String) (p : Prior) (_hp : (name,p) ∈ q.priors) (key : String) :
    fullMass f p = selectedMass f p key + otherMass f p key := by
  unfold fullMass selectedMass otherMass mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  apply congrArg (_ * ·)
  simp only [worldMass,weightedMass]
  simp only [sum_get, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : ((rows.get i).2.components.get j).1 = key <;>
    simp only [List.get_eq_getElem] at h <;> simp [h]

abbrev Slot (rows : Rows) := Sigma (fun i : Fin rows.length => Fin (rows.get i).2.components.length)

instance slotMeasurableSpace (rows : Rows) : MeasurableSpace (Slot rows) := ⊤
instance slotMeasurableSingleton (rows : Rows) : MeasurableSingletonClass (Slot rows) :=
  ⟨fun _ => trivial⟩
abbrev State (n : Nat) (rows : Rows) := Slot rows × Point n

def item (j : Slot rows) : Item := (rows.get j.1).2.components.get j.2

def slotPrior (f : Family q lookup rows) (j : Slot rows) : Measure (Point n) :=
  let x := f j.1
  CoupledChronologyPrior.partMeasure x.world x.first x.second
    (componentWeight q (rows.get j.1) (item j),(item j).2)

/-- Each slot uses exactly its own registered draw probability and its own
conditional lag-window prior. This holds also for an allowed null component. -/
theorem slot_prior (hn : n = 1 ∨ n = 2) (ok : rowsOK q lookup rows = true)
    (f : Family q lookup rows) (j : Slot rows) :
    slotPrior f j = ENNReal.ofReal (componentWeight q (rows.get j.1) (item j) : ℝ) •
      CoupledChronologyPrior.conditionalPrior (f j.1).world (f j.1).first (f j.1).second (item j).2.band := by
  let x := f j.1
  have facts := slotSource (List.get_mem rows j.1) ok x (item j) (List.get_mem _ j.2)
  apply CoupledChronologyPrior.conditional_component
  · exact CoupledChronologyPrior.component_probability x.world hn q.withheld q.event q.first q.second
      (item j).2.band x.first x.second x.clocks facts.1
  · exact facts.2.2.2

def slotComponent (f : Family q lookup rows) (p : Prior) (j : Slot rows) :
    LikelihoodMixtureMeasure.Component (Point n) :=
  ⟨slotPrior f j,physicalLikelihood (f j.1).model,weight p (rows.get j.1)⟩

def law (f : Family q lookup rows) (p : Prior) : Measure (State n rows) :=
  posterior (slotComponent f p)

def selection (keep : String → Bool) (s : Fin rows.length → Set (Point n)) (j : Slot rows) : Set (Point n) :=
  if keep (item j).1 then s j.1 else ∅

def selectedSet (n : Nat) (rows : Rows) (key : String) : Set (State n rows) :=
  sectionEvent (selection (· == key) (fun _ => univ))

def jointTarget (f : Family q lookup rows) (key : String) : Set (State n rows) :=
  sectionEvent (selection (· == key) (fun i => targetSet (f i).model q.event))

def jointOrder (f : Family q lookup rows) (key : String) (d : Direction) : Set (State n rows) :=
  sectionEvent (selection (· == key) (orderSections f d))

private theorem selection_measurable (keep : String → Bool) (s : Fin rows.length → Set (Point n))
    (hs : ∀ i, MeasurableSet (s i)) (j : Slot rows) : MeasurableSet (selection keep s j) := by
  unfold selection
  split
  · exact hs j.1
  · exact MeasurableSet.empty

private theorem slot_integrable (f : Family q lookup rows) (hn : n = 1 ∨ n = 2)
    (ok : rowsOK q lookup rows = true) (j : Slot rows) :
    Integrable (physicalLikelihood (f j.1).model) (slotPrior f j) := by
  have run := (slotSource (List.get_mem rows j.1) ok (f j.1) (item j) (List.get_mem _ j.2)).1
  obtain ⟨base,_,out,hb,hv,_,hi,_,_⟩ := CoupledLagWindowMeasure.inputs (issued run)
  have integrable := CoupledPosteriorMeasure.physical_likelihood_integrable (f j.1).model hn hb hv
    (CalibratedPolygonPosterior.integrate_valid hi).1
  exact integrable.integrableOn.smul_measure ENNReal.ofReal_ne_top

private theorem slot_integral (f : Family q lookup rows) (ok : rowsOK q lookup rows = true)
    (j : Slot rows) (s : Set (Point n)) (hs : MeasurableSet s) :
    (∫ z in s, physicalLikelihood (f j.1).model z ∂slotPrior f j) =
      (factor q (rows.get j.1) (item j) : ℝ) *
        physicalMass (f j.1).model (lagSet (f j.1).first (f j.1).second (item j).2.band ∩ s) := by
  let x := f j.1
  let lag := lagSet (n := n) x.first x.second (item j).2.band
  have hl : MeasurableSet lag := CoupledLagWindowMeasure.lagSet_measurable _ _ _ _
  have src := slotSource (List.get_mem rows j.1) ok x (item j) (List.get_mem _ j.2)
  have sign : (0 : ℝ) ≤ factor q (rows.get j.1) (item j) := by
    exact_mod_cast div_nonneg src.2.1 src.2.2.1
  change (∫ z in s, physicalLikelihood x.model z ∂(ENNReal.ofReal
    (factor q (rows.get j.1) (item j) : ℝ) • (CoupledPosteriorPrior.originalPrior x.world).restrict lag)) =
    _ * ∫ z, (lag ∩ s).indicator (physicalLikelihood x.model) z ∂CoupledPosteriorPrior.originalPrior x.world
  rw [Measure.restrict_smul,Measure.restrict_restrict hs,integral_smul_measure,ENNReal.toReal_ofReal sign,
    smul_eq_mul,integral_indicator (hl.inter hs),inter_comm s lag]

private theorem section_sum (f : Family q lookup rows) (p : Prior) (ok : rowsOK q lookup rows = true)
    (keep : String → Bool) (s : Fin rows.length → Set (Point n)) (hs : ∀ i, MeasurableSet (s i)) :
    (∑ j : Slot rows, (slotComponent f p j).weight *
      ∫ z in selection keep s j, (slotComponent f p j).likelihood z ∂(slotComponent f p j).prior) =
      mass f p keep s := by
  classical
  rw [Fintype.sum_sigma]
  unfold mass
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin (rows.get i).2.components.length, (weight p (rows.get i) : ℝ) * _) = _
  rw [← Finset.mul_sum]
  apply congrArg (_ * ·)
  unfold worldMass weightedMass
  rw [sum_get]
  apply Finset.sum_congr rfl
  intro j _
  let t : Slot rows := ⟨i,j⟩
  cases accepted : keep (item t).1 with
  | false =>
    simp [selection,slotComponent,t,item] at accepted ⊢ <;> simp_all [selection,slotComponent,t,item]
  | true =>
    have selected : keep ((rows.get i).2.components.get j).1 = true := accepted
    simp only [List.get_eq_getElem] at selected
    simpa [selection, slotComponent, t, item, selected] using slot_integral f ok t (s i) (hs i)

structure ReportLaw (f : Family q lookup rows) (p : Prior) (key : String) : Prop where
  normalizer : (joint (slotComponent f p)).real univ = fullMass f p
  probability : 0 < fullMass f p → IsProbabilityMeasure (law f p)
  selected : 0 < fullMass f p →
    (law f p).real (selectedSet n rows key) = selectedMass f p key / fullMass f p
  jointTarget : 0 < fullMass f p →
    (law f p).real (CoupledChronologyComponentMeasure.jointTarget f key) = selectedEvent f p key / fullMass f p
  conditional : 0 < fullMass f p → 0 < selectedMass f p key →
    (law f p).real (CoupledChronologyComponentMeasure.jointTarget f key) / (law f p).real (selectedSet n rows key) =
      selectedEvent f p key / selectedMass f p key
  sections : ∀ (s : Fin rows.length → Set (Point n)), (∀ i, MeasurableSet (s i)) → 0 < fullMass f p →
    (law f p).real (sectionEvent (selection (· == key) s)) = mass f p (· == key) s / fullMass f p

/-- Ratio identities for conditioning on the drawn label. The target event
and fitted likelihood always come from the very same world realization. -/
theorem labelled_posterior (q : Registration) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (rows : Rows) (ok : rowsOK q lookup rows = true)
    (f : Family q lookup rows) (name : String) (p : Prior) (hp : (name,p) ∈ q.priors) (key : String) :
    ReportLaw f p key := by
  let c := slotComponent f p
  have hw (j : Slot rows) : 0 ≤ (c j).weight := by
    change (0 : ℝ) ≤ (weight p (rows.get j.1) : ℝ)
    exact_mod_cast sourceWeight p name hp ok _ (List.get_mem rows j.1)
  have nn (j : Slot rows) (z : Point n) : 0 ≤ (c j).likelihood z :=
    CoupledChronologyPrior.likelihood_nonnegative (f j.1).model z
  have hi (j : Slot rows) : Integrable (c j).likelihood (c j).prior := slot_integrable f hn ok j
  have total : (joint c).real univ = fullMass f p := by
    rw [LikelihoodMixtureMeasure.joint_mass c hw nn hi]
    simpa [selection,c] using section_sum f p ok (fun _ => true) (fun _ => univ) (fun _ => MeasurableSet.univ)
  have prob (pos : 0 < fullMass f p) :=
    LikelihoodMixtureMeasure.posterior_probability c (total.symm ▸ pos)
  have sectionProbability (s : Fin rows.length → Set (Point n)) (hs : ∀ i, MeasurableSet (s i))
      (pos : 0 < fullMass f p) :
      (law f p).real (sectionEvent (selection (· == key) s)) = mass f p (· == key) s / fullMass f p := by
    change (posterior c).real _ = _
    rw [LikelihoodMixtureEvents.posterior_section c _ (selection_measurable _ s hs) hw nn hi (total.symm ▸ pos),
      total]
    exact congrArg (· / fullMass f p) (section_sum f p ok _ s hs)
  have hs := sectionProbability (fun _ => univ) (fun _ => MeasurableSet.univ)
  have he := sectionProbability (fun i => targetSet (f i).model q.event)
    (fun i => CoupledLagWindowMeasure.targetSet_measurable (f i).model q.event)
  refine ⟨total,prob,hs,he,?_,sectionProbability⟩
  intro pos selected
  change (law f p).real (sectionEvent _) / (law f p).real (sectionEvent _) = _
  rw [he pos,hs pos]
  change (selectedEvent f p key / fullMass f p) / (selectedMass f p key / fullMass f p) = _
  field_simp [ne_of_gt pos,ne_of_gt selected]

#print axioms slot_prior
#print axioms selected_bounds
#print axioms selected_partition
#print axioms full_partition
#print axioms labelled_posterior
#print axioms mode_order_bounds
end
end SciCert.UQ.CoupledChronologyComponentMeasure
