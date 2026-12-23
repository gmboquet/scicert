import SciCert.UQ.CoupledChronologyMixture
import SciCert.UQ.CoupledPosteriorCanonical
import SciCert.UQ.ConvexEvidence
import SciCert.UQ.LikelihoodMixtureEvents

/-! A probability law on the registered worlds and their original shared
nuisance coordinates. The likelihood reweights the world-specific chronology
prior. The target and all alternative events use the same normalization. -/
namespace SciCert.UQ.CoupledChronologyPosteriorLaw

open MeasureTheory Set
open scoped BigOperators ENNReal
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound weightedMass weightedBand Direction)
open CalibratedPosteriorMixture (Prior)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Rows Entry View Reports WorldReports rowsOK scenario report worldProbability worldHulls trueMass weight)
open CoupledHistoryOriginals (World)
open CoupledPosteriorMeasure (WorldModel physicalLikelihood)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledLagWindowMeasure (targetSet OrderTable orderTableOK)
open LikelihoodMixtureMeasure (Component joint posterior)
open LikelihoodMixtureEvents (sectionEvent)

abbrev Point (n : Nat) := Fin n → ℝ
abbrev State (n : Nat) (rows : Rows) := Fin rows.length × Point n

def label (rows : Rows) (i : Fin rows.length) : String := (rows.get i).1

def canonicalChecks {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows) : Bool :=
  rows.all fun r => match (q.roster.lookup r.1).bind (lookup r.1) with
    | some w => CoupledPosteriorCanonical.ready w
    | none => false

structure Realization {n} (q : Registration) (lookup : String → String → Option (World n)) (r : Entry) where
  lawPin : String
  world : World n
  registered : q.roster.lookup r.1 = some lawPin
  recovered : lookup r.1 lawPin = some world
  first : Clock
  second : Clock
  clocks : NamedClocks world q.first q.second first second
  model : WorldModel world q.withheld

abbrev Family {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows) :=
  (i : Fin rows.length) → Realization q lookup (rows.get i)

noncomputable section

variable {n : Nat} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}

def Realization.prior {r : Entry} (x : Realization q lookup r) : Measure (Point n) :=
  CoupledChronologyPrior.priorMeasure x.world x.first x.second (CoupledChronologyMixture.components q r)

def component (f : Family q lookup rows) (p : Prior) (i : Fin rows.length) : Component (Point n) :=
  ⟨(f i).prior,physicalLikelihood (f i).model,weight p (rows.get i)⟩

def unnormalized (f : Family q lookup rows) (p : Prior) : Measure (State n rows) := joint (component f p)
def law (f : Family q lookup rows) (p : Prior) : Measure (State n rows) := posterior (component f p)

def target (f : Family q lookup rows) : Set (State n rows) :=
  sectionEvent (fun i => targetSet (f i).model q.event)

def worldEvent (n : Nat) (rows : Rows) (name : String) : Set (State n rows) :=
  sectionEvent (fun i => if label rows i = name then (univ : Set (Point n)) else ∅)

def clockEvent (f : Family q lookup rows) (d : Direction) : Set (State n rows) :=
  sectionEvent (fun i => CoupledPosteriorPhysicalOrder.clockEvent (n := n) d (f i).first (f i).second)

private def orderWorld {n} (q : Registration) (lookup : String → String → Option (World n)) (r : Entry) :=
  (q.roster.lookup r.1).bind (lookup r.1)

abbrev OrderTables := List (String × OrderTable)

def orderTable (tables : OrderTables) (r : Entry) : OrderTable := (tables.lookup r.1).getD []

def orderChecks {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (tables : OrderTables) : Bool :=
  rows.all fun r => match orderWorld q lookup r with
    | none => false
    | some w => orderTableOK w q.withheld q.event q.first q.second
        ((CoupledChronologyMixture.components q r).map fun c => c.2.band) (orderTable tables r)

theorem checked_order_table {n} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}
    {tables : OrderTables} (ordered : orderChecks q lookup rows tables = true) {r : Entry} (used : r ∈ rows)
    {pin : String} {w : World n} (registered : q.roster.lookup r.1 = some pin) (recovered : lookup r.1 pin = some w) :
    orderTableOK w q.withheld q.event q.first q.second
      ((CoupledChronologyMixture.components q r).map fun c => c.2.band) (orderTable tables r) = true := by
  have one := List.all_eq_true.mp ordered r used
  simpa [orderWorld,registered,recovered] using one

private def rowOrder (q : Registration) (tables : OrderTables) (d : Direction) (r : Entry) : Band × Band :=
  CoupledChronologyPrior.orderBands (orderTable tables r) (CoupledChronologyMixture.components q r) d

def orderView (q : Registration) (rows : Rows) (tables : OrderTables) (d : Direction) (p : Prior) : View :=
  let v := scenario rows p
  let pair := rowOrder q tables d
  { v with probability := if 0 < v.evidence.1 then some (CalibratedPosteriorMixture.probability
      (weightedBand rows (weight p) (fun r => (pair r).1))
      (weightedBand rows (weight p) (fun r => (pair r).2))) else none }

def orderReports (q : Registration) (rows : Rows) (tables : OrderTables) (d : Direction) : Reports :=
  q.priors.map fun (name,p) => (name,orderView q rows tables d p)

private def evidence (f : Family q lookup rows) (i : Fin rows.length) : ℝ :=
  ∫ z, physicalLikelihood (f i).model z ∂(f i).prior
private def event (f : Family q lookup rows) (i : Fin rows.length) : ℝ :=
  ∫ z in targetSet (f i).model q.event, physicalLikelihood (f i).model z ∂(f i).prior
private def complement (f : Family q lookup rows) (i : Fin rows.length) : ℝ :=
  ∫ z in (targetSet (f i).model q.event)ᶜ, physicalLikelihood (f i).model z ∂(f i).prior

open CoupledChronologyMixture
  (WorldTargetView worldTargetView worldTargetCandidate worldTargetCandidates worldMixtureTarget)
open CoupledChronologyMixture
  (WorldTargetAnchors WorldTargetRange worldTargetBracket worldTargetRange worldEvidenceZero worldTargetUpper)

private theorem world_target_masses {r : Entry} (x : Realization q lookup r)
    (original : CoupledChronologyMixture.WorldSound q lookup r) :
    let e := ∫ z, physicalLikelihood x.model z ∂x.prior
    let a := ∫ z in targetSet x.model q.event, physicalLikelihood x.model z ∂x.prior
    let b := ∫ z in (targetSet x.model q.event)ᶜ, physicalLikelihood x.model z ∂x.prior
    MassBound r.2.evidence e ∧ MassBound r.2.event a ∧ MassBound r.2.complement b ∧ e = a+b := by
  obtain ⟨pin,w,hp,hw,first,second,named,m⟩ := x
  obtain ⟨_,pin',w',hp',hw',_,u,v,named',_,_,bounds⟩ := original
  cases Option.some.inj (hp.symm.trans hp')
  cases Option.some.inj (hw.symm.trans hw')
  obtain ⟨c,d,hc,hd,_,_,rfl,rfl⟩ := named
  obtain ⟨c',d',hc',hd',_,_,rfl,rfl⟩ := named'
  cases Option.some.inj (hc.symm.trans hc')
  cases Option.some.inj (hd.symm.trans hd')
  exact bounds m

structure WorldTargetSound (v : WorldTargetView) (part total : ℝ) : Prop where
  probability : CoupledChronologyMixture.RatioSound v.probability part total
  zero : v.status = "ZERO_EVIDENCE" → total = 0 ∧ v.probability = none
  unresolved : v.status = "POSITIVE_NORMALIZER_UNRESOLVED" → v.probability = none

private theorem world_target_view {r : Entry} {z a b : ℝ}
    (evidenceBound : MassBound r.2.evidence z) (partBound : MassBound r.2.event a)
    (otherBound : MassBound r.2.complement b) (partition : z = a+b) :
    WorldTargetSound (worldTargetView r) a z := by
  unfold worldTargetView
  split
  · rename_i positive
    have denominator := evidenceBound.positive_of_lower positive
    refine ⟨?_,by simp,by simp⟩
    intro band issued
    cases Option.some.inj issued
    exact ⟨denominator, partition.symm ▸
      CalibratedPosteriorBounds.probability_encloses partBound otherBound (partition ▸ denominator)⟩
  · split
    · rename_i zero
      refine ⟨?_, fun _ => ⟨evidenceBound.zero_of_upper zero, rfl⟩, by simp⟩
      intro band issued
      cases issued
    · refine ⟨?_, by simp, fun _ => rfl⟩
      intro band issued
      cases issued

/-- Each world is fitted under its original chronology mixture. The family bound
also covers every nonnegative choice of world weights with positive total evidence. -/
def WorldMixtureTargetSound (q : Registration) (lookup : String → String → Option (World n))
    (rows : Rows) : Prop :=
  ∀ f : Family q lookup rows,
    (∀ i, WorldTargetSound (worldTargetView (rows.get i)) (event f i) (evidence f i)) ∧
    ∀ p : ConvexEvidence.Combination rows.length, 0 < ConvexEvidence.average p (evidence f) →
      ∀ band, worldMixtureTarget rows = some band →
        Contains band (ConvexEvidence.average p (event f) / ConvexEvidence.average p (evidence f))

theorem reconstructed_world_mixture_target (q : Registration) (lookup : String → String → Option (World n))
    (rows : Rows) (physical : CoupledChronologyMixture.Sound q lookup rows) :
    WorldMixtureTargetSound q lookup rows := by
  intro f
  have masses (i : Fin rows.length) := world_target_masses (f i) (physical.1 _ (List.get_mem rows i))
  have reports (i : Fin rows.length) : WorldTargetSound (worldTargetView (rows.get i)) (event f i) (evidence f i) := by
    obtain ⟨hz,ha,hb,partition⟩ := masses i
    exact world_target_view hz ha hb partition
  refine ⟨reports,?_⟩
  intro p positive band issued
  have nonnegative (i : Fin rows.length) : 0 ≤ event f i ∧ 0 ≤ complement f i := by
    obtain ⟨_,ha,hb,_⟩ := masses i
    exact ⟨(show (0 : ℝ) ≤ ((rows.get i).2.event.1 : ℝ) by exact_mod_cast ha.nonnegative).trans ha.lower,
      (show (0 : ℝ) ≤ ((rows.get i).2.complement.1 : ℝ) by exact_mod_cast hb.nonnegative).trans hb.lower⟩
  have partition (i : Fin rows.length) : evidence f i = event f i + complement f i := (masses i).2.2.2
  have hz (i : Fin rows.length) : 0 ≤ evidence f i :=
    (partition i).symm ▸ add_nonneg (nonnegative i).1 (nonnegative i).2
  have vanishes (i : Fin rows.length) (hi : evidence f i = 0) : event f i = 0 := by
    have parts := nonnegative i
    linarith only [partition i,hi,parts.1,parts.2]
  apply ConvexEvidence.ratio_enclosed p (event f) (evidence f) band hz vanishes ?_ positive
  intro i positiveEvidence
  have upper : (rows.get i).2.evidence.2 ≠ 0 := fun h =>
    positiveEvidence.ne' ((masses i).1.zero_of_upper h)
  unfold worldMixtureTarget at issued
  split at issued
  · let candidate := ((worldTargetView (rows.get i)).probability).getD (0,1)
    have member : candidate ∈ worldTargetCandidates rows :=
      List.mem_filterMap.mpr ⟨rows.get i, List.get_mem rows i, by
        simp only [worldTargetCandidate, if_neg upper, candidate]⟩
    have inside : Contains candidate (event f i / evidence f i) := by
      cases present : (worldTargetView (rows.get i)).probability with
      | some b => simpa only [candidate, present, Option.getD_some] using ((reports i).probability b present).2
      | none =>
        have withinUnit : 0 ≤ event f i / evidence f i ∧ event f i / evidence f i ≤ 1 := by
          refine ⟨div_nonneg (nonnegative i).1 (hz i),(div_le_iff₀ positiveEvidence).mpr ?_⟩
          linarith only [partition i,(nonnegative i).2]
        simpa only [candidate, present, Option.getD_none, Contains, Rat.cast_zero, Rat.cast_one] using withinUnit
    exact CalibratedPosteriorStudy.hull_contains issued member _ inside
  · cases issued

/-- Vary only the prior world weights while retaining one physical realization
and the original within-world chronology and fitted likelihood. -/
def AttainableWorldTarget (f : Family q lookup rows) (value : ℝ) : Prop :=
  ∃ p : ConvexEvidence.Combination rows.length, 0 < ConvexEvidence.average p (evidence f) ∧
    ConvexEvidence.average p (event f) / ConvexEvidence.average p (evidence f) = value

structure WorldTargetRangeBounds (range : WorldTargetRange) (attainable : ℝ → Prop) : Prop where
  lower : ∀ band x, range.attained = some band → Contains band x → attainable x
  upper : ∀ bands x, range.enclosure = some bands → attainable x → ∃ band ∈ bands, Contains band x
  exact_range : range.exact = true → ∀ x, attainable x ↔ ∃ band, range.attained = some band ∧ Contains band x

def WorldTargetRangeSound (q : Registration) (lookup : String → String → Option (World n))
    (rows : Rows) (anchors : Option (WorldTargetAnchors rows)) : Prop :=
  ∀ f : Family q lookup rows, WorldTargetRangeBounds (worldTargetRange rows anchors) (AttainableWorldTarget f)

theorem reconstructed_world_target_range (q : Registration) (lookup : String → String → Option (World n))
    (rows : Rows) (anchors : Option (WorldTargetAnchors rows))
    (physical : CoupledChronologyMixture.Sound q lookup rows)
    (sound : WorldMixtureTargetSound q lookup rows) : WorldTargetRangeSound q lookup rows anchors := by
  intro f
  let range := worldTargetRange rows anchors
  have lower (band : Band) (x : ℝ) (issued : range.attained = some band)
      (inside : Contains band x) : AttainableWorldTarget f x := by
    change (anchors.bind (worldTargetBracket rows)).map Prod.fst = some band at issued
    obtain ⟨w,picked,rfl⟩ := Option.map_eq_some_iff.mp issued
    obtain ⟨ij,_,found⟩ := Option.bind_eq_some_iff.mp picked
    unfold worldTargetBracket at found
    obtain ⟨lo,left,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨hi,right,result⟩ := Option.bind_eq_some_iff.mp rest
    split at result
    · have endpoints : (lo.2,hi.1) = w.1 := congrArg Prod.fst (Option.some.inj result)
      rw [← endpoints] at inside
      obtain ⟨zi,first⟩ := ((sound f).1 ij.1).probability lo left
      obtain ⟨zj,last⟩ := ((sound f).1 ij.2).probability hi right
      exact ConvexEvidence.attain_between (event f) (evidence f) ij.1 ij.2 zi zj x
        (first.2.trans inside.1) (inside.2.trans last.1)
    · cases result
  have upper (bands : List Band) (x : ℝ) (issued : range.enclosure = some bands)
      (present : AttainableWorldTarget f x) : ∃ band ∈ bands, Contains band x := by
    obtain ⟨p,positive,rfl⟩ := present
    cases outer : worldMixtureTarget rows with
    | some band =>
      have eq : [band] = bands := by simpa [range,worldTargetRange,worldTargetUpper,outer] using issued
      exact ⟨band,by simp [← eq],(sound f).2 p positive band outer⟩
    | none =>
      by_cases allZero : worldEvidenceZero rows = true
      · have vanish (i : Fin rows.length) : evidence f i = 0 := by
          have atWorld := List.all_eq_true.mp allZero (rows.get i) (List.get_mem rows i)
          have zero : (rows.get i).2.evidence.2 = 0 := eq_of_beq atWorld
          exact (world_target_masses (f i) (physical.1 _ (List.get_mem rows i))).1.zero_of_upper zero
        simp [ConvexEvidence.average,vanish] at positive
      · simp [range,worldTargetRange,worldTargetUpper,outer,allZero] at issued
  refine ⟨lower,upper,?_⟩
  intro exactness x
  change decide (range.enclosure = some range.attained.toList) = true at exactness
  have eq := of_decide_eq_true exactness
  constructor
  · intro attainable
    obtain ⟨band,used,inside⟩ := upper _ x eq attainable
    cases h : range.attained with
    | none => simp [h] at used
    | some v =>
      have same : band = v := by simpa [h] using used
      exact ⟨band,by simp [h,same],inside⟩
  · rintro ⟨band,issued,inside⟩
    exact lower band x issued inside

private def named (rows : Rows) (f : Fin rows.length → ℝ) : String → ℝ :=
  Function.extend (label rows) f (fun _ => 0)

private theorem named_at (unique : Function.Injective (label rows)) (f : Fin rows.length → ℝ) (i : Fin rows.length) :
    named rows f (label rows i) = f i := by simp only [named,unique.extend_apply]

private theorem named_physical (f : Family q lookup rows) (unique : Function.Injective (label rows)) :
    CoupledChronologyMixture.Physical q lookup rows
      (named rows (evidence f)) (named rows (event f)) (named rows (complement f)) := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  refine ⟨(f i).lawPin,(f i).world,(f i).registered,(f i).recovered,(f i).model,
    (f i).first,(f i).second,(f i).clocks,?_,?_,?_⟩
  · exact named_at unique (evidence f) i
  · exact named_at unique (event f) i
  · exact named_at unique (complement f) i

private theorem same_clocks {w : World n} {first second a b u v}
    (left : NamedClocks w first second a b) (right : NamedClocks w first second u v) : a = u ∧ b = v := by
  obtain ⟨c,d,hc,hd,_,_,rfl,rfl⟩ := left
  obtain ⟨s,t,hs,ht,_,_,rfl,rfl⟩ := right
  cases Option.some.inj (hc.symm.trans hs)
  cases Option.some.inj (hd.symm.trans ht)
  exact ⟨rfl,rfl⟩

private theorem prior_probability {r : Entry} (x : Realization q lookup r)
    (original : CoupledChronologyMixture.WorldSound q lookup r) : IsProbabilityMeasure x.prior := by
  obtain ⟨pin,w,hp,hw,first,second,clock,model⟩ := x
  obtain ⟨_,pin',w',hp',hw',_,u,v,named,normalized,_⟩ := original
  cases Option.some.inj (hp.symm.trans hp')
  cases Option.some.inj (hw.symm.trans hw')
  obtain ⟨rfl,rfl⟩ := same_clocks clock named
  exact normalized

private theorem sum_named (p : Prior) (unique : Function.Injective (label rows)) (f : Fin rows.length → ℝ) :
    trueMass rows p (named rows f) = ∑ i : Fin rows.length, (weight p (rows.get i) : ℝ)*f i := by
  let g := fun r : Entry => (weight p r : ℝ)*named rows f r.1
  have enumerated : (rows.map g).sum = ∑ i : Fin rows.length, g (rows.get i) :=
    ((congrArg List.sum (List.ofFn_getElem_eq_map rows g)).symm).trans (Fin.sum_ofFn _)
  change (rows.map g).sum = _
  rw [enumerated]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((weight p (rows.get i) : ℝ) * ·) (named_at unique f i)

private theorem normalizer (f : Family q lookup rows) (p : Prior) (unique : Function.Injective (label rows))
    (hw : ∀ i, 0 ≤ (component f p i).weight)
    (hi : ∀ i, Integrable (component f p i).likelihood (component f p i).prior) :
    (unnormalized f p).real univ = trueMass rows p (named rows (evidence f)) := by
  exact (LikelihoodMixtureMeasure.joint_mass (component f p) hw
    (fun i x => CoupledChronologyPrior.likelihood_nonnegative (f i).model x) hi).trans
      (sum_named p unique (evidence f)).symm

private theorem target_probability (f : Family q lookup rows) (p : Prior) (unique : Function.Injective (label rows))
    (hw : ∀ i, 0 ≤ (component f p i).weight)
    (hi : ∀ i, Integrable (component f p i).likelihood (component f p i).prior)
    (positive : 0 < (unnormalized f p).real univ) :
    (law f p).real (target f) =
      trueMass rows p (named rows (event f)) / trueMass rows p (named rows (evidence f)) := by
  rw [law,target,LikelihoodMixtureEvents.posterior_section _ _
    (fun i => CoupledLagWindowMeasure.targetSet_measurable (f i).model q.event) hw
    (fun i x => CoupledChronologyPrior.likelihood_nonnegative (f i).model x) hi positive]
  rw [← normalizer f p unique hw hi,sum_named p unique] <;> rfl

private theorem world_probability (f : Family q lookup rows) (p : Prior) (unique : Function.Injective (label rows))
    (hw : ∀ i, 0 ≤ (component f p i).weight)
    (hi : ∀ i, Integrable (component f p i).likelihood (component f p i).prior)
    (positive : 0 < (unnormalized f p).real univ) (i : Fin rows.length) :
    (law f p).real (worldEvent n rows (label rows i)) =
      (weight p (rows.get i) : ℝ)*evidence f i / (unnormalized f p).real univ := by
  let sets := fun j : Fin rows.length => if label rows j = label rows i then (univ : Set (Point n)) else ∅
  have measurable (j) : MeasurableSet (sets j) := by by_cases h : label rows j = label rows i <;> simp [sets,h]
  change (posterior (component f p)).real (sectionEvent sets) = _
  rw [LikelihoodMixtureEvents.posterior_section _ sets measurable hw
    (fun j x => CoupledChronologyPrior.likelihood_nonnegative (f j).model x) hi positive]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [sets,component,evidence]
  · intro j _ different
    have no : label rows j ≠ label rows i := fun equal => different (unique equal)
    simp [sets,no]
  · simp

structure ReportLaw (f : Family q lookup rows) (p : Prior) : Prop where
  evidence : MassBound (scenario rows p).evidence ((unnormalized f p).real univ)
  zero : (scenario rows p).evidence.2 = 0 → unnormalized f p = 0
  positive : 0 < (unnormalized f p).real univ → IsProbabilityMeasure (law f p)
  unavailable : (scenario rows p).probability = none → (scenario rows p).worlds = none ∧
    (((scenario rows p).status = "ZERO_EVIDENCE" ∧ unnormalized f p = 0) ∨
     ((scenario rows p).status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧
      (scenario rows p).evidence.1 = 0 ∧ 0 < (scenario rows p).evidence.2))
  target : ∀ b, (scenario rows p).probability = some b →
    IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (CoupledChronologyPosteriorLaw.target f))
  worlds : ∀ i b, worldProbability (label rows i) (scenario rows p) = some b →
    IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (worldEvent n rows (label rows i)))
  targetHull : ∀ b, CoupledChronologyMixture.hull (report q rows) = some b →
    IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (CoupledChronologyPosteriorLaw.target f))
  worldHulls : ∀ ws : WorldReports, CoupledChronologyMixture.worldHulls q (report q rows) = some ws →
    ∀ i, ∃ b, (label rows i,b) ∈ ws ∧ IsProbabilityMeasure (law f p) ∧
      Contains b ((law f p).real (worldEvent n rows (label rows i)))

def Sound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows) : Prop :=
  Function.Injective (label rows) ∧
    (∃ f : Family q lookup rows, ∀ i, CoupledPosteriorCanonical.IsCanonical (f i).world q.withheld (f i).model) ∧
    ∀ f : Family q lookup rows, ∀ name p, (name,p) ∈ q.priors → ReportLaw f p

/-- Original material determines both the family of likelihood models and the
events. A coherent canonical physical model exists in every registered world.
All admissible realizations satisfy the same published posterior enclosures. -/
theorem reconstructed_posterior (q : Registration) (lookup : String → String → Option (World n))
    (dimension : n = 1 ∨ n = 2) (rows : Rows) (checked : rowsOK q lookup rows = true)
    (canonical : canonicalChecks q lookup rows = true) : Sound q lookup rows := by
  classical
  have bounds := CoupledChronologyMixture.reconstructed_mixture q lookup dimension rows checked
  have layout := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨_,_,_,_,_,distinct,_⟩ := of_decide_eq_true layout.1
  have unique : Function.Injective (label rows) := by
    intro j k same
    let j' : Fin (rows.map Prod.fst).length := ⟨j.val, by simpa using j.isLt⟩
    let k' : Fin (rows.map Prod.fst).length := ⟨k.val, by simpa using k.isLt⟩
    have keys : (rows.map Prod.fst).get j' = (rows.map Prod.fst).get k' := by
      simpa [j',k',label,List.get_eq_getElem] using same
    apply Fin.ext
    exact congrArg (fun slot : Fin (rows.map Prod.fst).length => slot.val) (distinct.get_inj_iff.mp keys)
  refine ⟨unique,?_,?_⟩
  · have existsRow (i : Fin rows.length) :
        ∃ x : Realization q lookup (rows.get i), CoupledPosteriorCanonical.IsCanonical x.world q.withheld x.model := by
      obtain ⟨_,pin,w,hp,hw,_,a,b,named,_⟩ := bounds.1 (rows.get i) (List.get_mem rows i)
      have ready := List.all_eq_true.mp canonical (rows.get i) (List.get_mem rows i)
      have original : CoupledPosteriorCanonical.ready w = true := by simpa only [hp, hw, Option.bind_some] using ready
      obtain ⟨model,coherent⟩ := CoupledPosteriorCanonical.exists_canonical w dimension q.withheld original
      exact ⟨⟨pin,w,hp,hw,a,b,named,model⟩,coherent⟩
    choose f hf using existsRow
    exact ⟨f,hf⟩
  · intro f name p hp
    have namedPrior := List.all_eq_true.mp layout.2 (name,p) hp
    have hw (i : Fin rows.length) : 0 ≤ (component f p i).weight := by
      have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp namedPrior).2 (rows.get i) (List.get_mem rows i)
      change 0 ≤ (weight p (rows.get i) : ℝ)
      exact_mod_cast (show 0 ≤ weight p (rows.get i) from of_decide_eq_true (Bool.and_eq_true_iff.mp row).2)
    have hi (i : Fin rows.length) : Integrable (component f p i).likelihood (component f p i).prior := by
      letI := prior_probability (f i) (bounds.1 (rows.get i) (List.get_mem rows i))
      exact CoupledChronologyPrior.likelihood_integrable (f i).model (f i).prior
    obtain ⟨_,_,_,v,across,worlds⟩ := bounds.2 _ _ _ (named_physical f unique) name p hp
    have norm := normalizer f p unique hw hi
    have probability (positive : 0 < (unnormalized f p).real univ) : IsProbabilityMeasure (law f p) :=
      LikelihoodMixtureMeasure.posterior_probability (component f p) positive
    have zero (upper : (scenario rows p).evidence.2 = 0) : unnormalized f p = 0 := by
      have realZero := norm.trans (v.1.zero_of_upper upper)
      have finite : unnormalized f p univ ≠ ∞ := LikelihoodMixtureMeasure.joint_finite (component f p) hw
        (fun i x => CoupledChronologyPrior.likelihood_nonnegative (f i).model x) hi
      exact Measure.measure_univ_eq_zero.mp (((ENNReal.toReal_eq_zero_iff _).mp realZero).resolve_right finite)
    have withTarget (band : Band) (positive : 0 < trueMass rows p (named rows (evidence f)))
        (inside : Contains band (trueMass rows p (named rows (event f)) / trueMass rows p (named rows (evidence f)))) :
        IsProbabilityMeasure (law f p) ∧ Contains band ((law f p).real (target f)) := by
      have pos : 0 < (unnormalized f p).real univ := norm.symm ▸ positive
      exact ⟨probability pos,(target_probability f p unique hw hi pos).symm ▸ inside⟩
    have withWorld (i : Fin rows.length) (band : Band) (positive : 0 < trueMass rows p (named rows (evidence f)))
        (inside : Contains band ((weight p (rows.get i) : ℝ) * named rows (evidence f) (label rows i) /
          trueMass rows p (named rows (evidence f)))) :
        IsProbabilityMeasure (law f p) ∧ Contains band ((law f p).real (worldEvent n rows (label rows i))) := by
      have pos : 0 < (unnormalized f p).real univ := norm.symm ▸ positive
      rw [named_at unique,← norm] at inside
      exact ⟨probability pos,(world_probability f p unique hw hi pos i).symm ▸ inside⟩
    refine ⟨norm.symm ▸ v.1,zero,probability,?_,?_,?_,?_,?_⟩
    · intro missing
      have claim := v.2
      rw [missing] at claim
      refine ⟨claim.1,?_⟩
      rcases claim.2 with ⟨label,upper,_⟩ | unresolved
      · exact Or.inl ⟨label,zero upper⟩
      · exact Or.inr unresolved
    · intro band received
      have claim := v.2
      rw [received] at claim
      exact withTarget band claim.2.2.1 claim.2.2.2
    · intro i band received
      have w := (worlds (rows.get i) (List.get_mem rows i)).1 band received
      exact withWorld i band w.1 w.2
    · intro band received
      have w := across band received
      exact withTarget band w.1 w.2
    · intro ws received i
      obtain ⟨b,member,positive,contained⟩ := (worlds (rows.get i) (List.get_mem rows i)).2 ws received
      exact ⟨b,member,withWorld i b positive contained⟩

def OrderSound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (tables : OrderTables) : Prop :=
  ∀ (f : Family q lookup rows) name p, (name,p) ∈ q.priors → ∀ d,
    let valid (value : Option Band) := ∀ b, value = some b →
      IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (clockEvent f d))
    valid (orderView q rows tables d p).probability ∧
      valid (CoupledChronologyMixture.hull (orderReports q rows tables d))

/-- Every direction and its across-prior hull use the physical posterior
already reconstructed for the target and the registered world alternatives. -/
theorem reconstructed_order (q : Registration) (lookup : String → String → Option (World n))
    (dimension : n = 1 ∨ n = 2) (rows : Rows) (tables : OrderTables) (checked : rowsOK q lookup rows = true)
    (canonical : canonicalChecks q lookup rows = true) (ordered : orderChecks q lookup rows tables = true) :
    OrderSound q lookup rows tables := by
  have mixture := CoupledChronologyMixture.reconstructed_mixture q lookup dimension rows checked
  obtain ⟨unique,_,lawful⟩ := reconstructed_posterior q lookup dimension rows checked canonical
  intro f name p hp d
  have layout := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  have namedPrior := List.all_eq_true.mp layout.2 (name,p) hp
  have nonnegative (r : Entry) (used : r ∈ rows) : 0 ≤ weight p r :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp namedPrior).2 r used)).2
  have hw (i : Fin rows.length) : 0 ≤ (component f p i).weight := by
    change 0 ≤ (weight p (rows.get i) : ℝ)
    exact_mod_cast nonnegative (rows.get i) (List.get_mem rows i)
  have hi (i : Fin rows.length) : Integrable (component f p i).likelihood (component f p i).prior := by
    letI := prior_probability (f i) (mixture.1 (rows.get i) (List.get_mem rows i))
    exact CoupledChronologyPrior.likelihood_integrable (f i).model (f i).prior
  let select := fun i : Fin rows.length =>
    CoupledPosteriorPhysicalOrder.clockEvent (n := n) d (f i).first (f i).second
  have measurable (i : Fin rows.length) : MeasurableSet (select i) :=
    CoupledPosteriorPhysicalOrder.clockEvent_measurable n d (f i).first (f i).second
  let yes := fun i : Fin rows.length => ∫ z in select i, physicalLikelihood (f i).model z ∂(f i).prior
  let no := fun i : Fin rows.length => ∫ z in (select i)ᶜ, physicalLikelihood (f i).model z ∂(f i).prior
  have sums (i : Fin rows.length) : evidence f i = yes i + no i :=
    (integral_add_compl (measurable i) (hi i)).symm
  let pair := rowOrder q tables d
  have sides (r : Entry) (used : r ∈ rows) :
      MassBound (pair r).1 (named rows yes r.1) ∧ MassBound (pair r).2 (named rows no r.1) := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp used
    let x := f i
    have check := checked_order_table ordered (List.get_mem rows i) x.registered x.recovered
    obtain ⟨bars,components⟩ := CoupledChronologyMixture.checked_components checked
      (List.get_mem rows i) x.registered x.recovered
    have bound := CoupledChronologyPrior.world_order_bands x.world dimension q.withheld q.event q.first q.second
      x.model x.first x.second x.clocks _ components bars _ check d
    change MassBound (pair (rows.get i)).1 (named rows yes (label rows i)) ∧
      MassBound (pair (rows.get i)).2 (named rows no (label rows i))
    simpa [pair,rowOrder,named_at unique,yes,no,select,Realization.prior,x] using bound
  have norm : (unnormalized f p).real univ = trueMass rows p (named rows yes) + trueMass rows p (named rows no) := by
    rw [normalizer f p unique hw hi,sum_named p unique (evidence f),sum_named p unique yes,sum_named p unique no,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sums,mul_add]
  have scenarioBound : CoupledChronologyMixture.RatioSound (orderView q rows tables d p).probability
      (trueMass rows p (named rows yes)) ((unnormalized f p).real univ) := by
    intro band issued
    have full := (lawful f name p hp).evidence
    by_cases positive : 0 < (scenario rows p).evidence.1
    · have good := full.positive_of_lower positive
      have same : CalibratedPosteriorMixture.probability
          (weightedBand rows (weight p) (fun r => (pair r).1))
          (weightedBand rows (weight p) (fun r => (pair r).2)) = band := by
        simpa [orderView,positive,pair] using issued
      have enclosure := CalibratedPosteriorBounds.weighted_probability_encloses rows (weight p)
        (fun r => (pair r).1) (fun r => (pair r).2)
        (fun r => named rows yes r.1) (fun r => named rows no r.1) nonnegative
        (fun r used => (sides r used).1) (fun r used => (sides r used).2) (norm ▸ good)
      exact ⟨good,by simpa only [same,norm,trueMass] using enclosure⟩
    · simp [orderView,positive] at issued
  have probability (b : Band) (good : 0 < (unnormalized f p).real univ)
      (enclosed : Contains b (trueMass rows p (named rows yes) / (unnormalized f p).real univ)) :
      IsProbabilityMeasure (law f p) ∧ Contains b ((law f p).real (clockEvent f d)) := by
    have ratio : (law f p).real (clockEvent f d) =
        trueMass rows p (named rows yes) / (unnormalized f p).real univ := by
      change (posterior (component f p)).real (sectionEvent select) = _
      rw [LikelihoodMixtureEvents.posterior_section _ select measurable hw
        (fun i z => CoupledChronologyPrior.likelihood_nonnegative (f i).model z) hi good, sum_named p unique yes] <;> rfl
    exact ⟨(lawful f name p hp).positive good,ratio.symm ▸ enclosed⟩
  have member : (name,orderView q rows tables d p) ∈ orderReports q rows tables d :=
    List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  have hull := CoupledChronologyMixture.hull_member View.probability member scenarioBound
  exact ⟨fun b h => let h := scenarioBound b h; probability b h.1 h.2,
    fun b h => let h := hull b h; probability b h.1 h.2⟩

#print axioms reconstructed_posterior
#print axioms reconstructed_world_mixture_target
#print axioms reconstructed_world_target_range
#print axioms reconstructed_order
end
end SciCert.UQ.CoupledChronologyPosteriorLaw
