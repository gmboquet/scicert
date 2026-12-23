import SciCert.UQ.CoupledLagWindowTails

/-! Conditional target probabilities given a closed window of elapsed time
between two registered readings. Each named prior weights the joint masses
on the original physical priors before the conditional ratio is taken. -/
namespace SciCert.UQ.CoupledLagWindowPosterior

open SciCert.Wire
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound weightedBand weightedMass)
open CalibratedPosteriorMixture (Prior probability)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals LagWindowRegistration reconstruct integrateWorld)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorMeasure (WorldModel)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks physicalMass)
open CoupledLagWindowMeasure (Bands lagSet targetSet worldMasses PhysicalMasses OutsidePartition)

structure RowMasses where
  inside : Bands
  outside : Bands
  deriving DecidableEq

abbrev Rows := List (String × RowMasses)

structure View where
  status : String
  evidence : Band
  probability : Option Band
  lagProbability : Option Band
  jointProbability : Option Band
  deriving DecidableEq

abbrev Reports := List (String × View)

private def lookupMasses (rows : Rows) (row : WorldIntegrals) : RowMasses :=
  let zero : Bands := ⟨(0,0),(0,0),(0,0)⟩
  (rows.lookup row.name).getD ⟨zero,zero⟩

def rowMasses (rows : Rows) (row : WorldIntegrals) : Bands := (lookupMasses rows row).inside

def outsideMasses (rows : Rows) (row : WorldIntegrals) : Bands := (lookupMasses rows row).outside

def rowsOK {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (q : LagWindowRegistration) (rows : Rows) : Bool :=
  decide (rows.map Prod.fst = s.worlds.map WorldIntegrals.name ∧ (rows.map Prod.fst).Nodup) &&
    s.worlds.all fun row =>
      match lookup row.name row.lawPin with
      | none => false
      | some w =>
        let v := rowMasses rows row
        let o := outsideMasses rows row
        decide (row.integral.geometry = true ∧ 0 ≤ row.integral.masses.evidence.1 ∧
          0 ≤ row.integral.masses.event.1 ∧ 0 ≤ row.integral.masses.complement.1 ∧
          0 ≤ v.evidence.1 ∧ 0 ≤ v.event.1 ∧ 0 ≤ v.complement.1 ∧
          0 ≤ o.evidence.1 ∧ 0 ≤ o.event.1 ∧ 0 ≤ o.complement.1 ∧
          worldMasses w s.withheld s.eventBand q.first q.second q.band = some v ∧
          CoupledLagWindowTails.worldMasses w s.withheld s.eventBand q.first q.second q.band = some o)

private def weight (p : Prior) (row : WorldIntegrals) : ℚ := (p.lookup ("",row.name)).getD 0

private def portion (part full : Band) : Option Band :=
  if 0 < full.1 then some (min 1 (part.1/full.2),min 1 (part.2/full.1)) else none

private def makeView (e a b : Band) (lag joint : Option Band) : View :=
  if 0 < e.1 then ⟨"BOUNDED",e,some (probability a b),lag,joint⟩
  else if e.2 = 0 then ⟨"ZERO_EVIDENCE",e,none,lag,joint⟩
  else ⟨"POSITIVE_NORMALIZER_UNRESOLVED",e,none,lag,joint⟩

private def fullBand (r : WorldIntegrals) : Band := r.integral.masses.evidence
private def fullEventBand (r : WorldIntegrals) : Band := r.integral.masses.event
private def fullOtherBand (r : WorldIntegrals) : Band := r.integral.masses.complement

def scenario (s : Reconstruction) (rows : Rows) (p : Prior) : View :=
  let total (get : Bands → Band) := weightedBand s.worlds (weight p) (fun r => get (rowMasses rows r))
  let full := weightedBand s.worlds (weight p) fullBand
  makeView (total Bands.evidence) (total Bands.event) (total Bands.complement)
    (portion (total Bands.evidence) full) (portion (total Bands.event) full)

def report (s : Reconstruction) (rows : Rows) : Reports :=
  s.priors.map fun (name,p) => (name,scenario s rows p)

structure OutsideView where
  outside : View
  contrast : Option Band
  deriving DecidableEq

abbrev OutsideReports := List (String × OutsideView)

private def remainder (full inside : Band) : Band :=
  (max 0 (full.1 - inside.2),max 0 (full.2 - inside.1))

private def tighten := CalibratedPosteriorBounds.meetBand

private def difference (left right : Band) : Band :=
  (left.1 - right.2,left.2 - right.1)

def outsideScenario (s : Reconstruction) (rows : Rows) (p : Prior) : OutsideView :=
  let total (get : Bands → Band) := weightedBand s.worlds (weight p) (fun r => get (rowMasses rows r))
  let direct (get : Bands → Band) := weightedBand s.worlds (weight p) (fun r => get (outsideMasses rows r))
  let full := weightedBand s.worlds (weight p) fullBand
  let e := tighten (direct Bands.evidence) (remainder full (total Bands.evidence))
  let a := tighten (direct Bands.event)
    (remainder (weightedBand s.worlds (weight p) fullEventBand) (total Bands.event))
  let b := tighten (direct Bands.complement)
    (remainder (weightedBand s.worlds (weight p) fullOtherBand) (total Bands.complement))
  let outside := makeView e a b (portion e full) (portion a full)
  ⟨outside,(scenario s rows p).probability.bind fun inside => outside.probability.map (difference inside)⟩

def outsideReport (s : Reconstruction) (rows : Rows) : OutsideReports :=
  s.priors.map fun (name,p) => (name,outsideScenario s rows p)

private def fieldHull {α : Type} (get : α → Option Band) (rs : List (String × α)) : Option Band :=
  if rs.all (fun r => (get r.2).isSome) then
    CalibratedPosteriorStudy.hull? (rs.filterMap fun r => get r.2)
  else none

def hull := fieldHull View.probability
def lagHull := fieldHull View.lagProbability
def jointHull := fieldHull View.jointProbability
def outsideHull := fieldHull (fun r : OutsideView => r.outside.probability)
def outsideLagHull := fieldHull (fun r : OutsideView => r.outside.lagProbability)
def outsideJointHull := fieldHull (fun r : OutsideView => r.outside.jointProbability)
def contrastHull := fieldHull OutsideView.contrast

noncomputable section

private theorem source_sum (s : Reconstruction) (p : Prior) (f : String → ℝ) :
    s.trueMass p f = weightedMass s.worlds (weight p) (fun r => f r.name) := by
  simp only [CoupledPosteriorOriginals.Reconstruction.trueMass,CalibratedPosteriorStudy.Study.trueMass,
    CalibratedPosteriorStudy.Study.integralRows,CoupledPosteriorOriginals.Reconstruction.study,
    weightedMass,List.map_map,Function.comp_def] <;> rfl

/-- Integrals of the original fitted likelihood across the target event and
its complement, both with and without restriction to the lag window. -/
def OriginalMasses {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (q : LagWindowRegistration) (f x y e a b : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    ∃ (m : WorldModel w s.withheld) (first second : Clock), NamedClocks w q.first q.second first second ∧
      f row.name = physicalMass m Set.univ ∧ x row.name = physicalMass m (targetSet m s.eventBand) ∧
      y row.name = physicalMass m (targetSet m s.eventBand)ᶜ ∧
      e row.name = physicalMass m (lagSet first second q.band) ∧
      a row.name = physicalMass m (lagSet first second q.band ∩ targetSet m s.eventBand) ∧
      b row.name = physicalMass m (lagSet first second q.band ∩ (targetSet m s.eventBand)ᶜ)

def ViewSound (v : View) (e a : ℝ) : Prop :=
  MassBound v.evidence e ∧
    match v.probability with
    | some band => v.status = "BOUNDED" ∧ 0 < e ∧ Contains band (a / e)
    | none =>
      (v.status = "ZERO_EVIDENCE" ∧ v.evidence.2 = 0 ∧ e = 0) ∨
      (v.status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧ v.evidence.1 = 0 ∧ 0 < v.evidence.2)

def RatioSound (value : Option Band) (part full : ℝ) : Prop :=
  ∀ band, value = some band → 0 < full ∧ Contains band (part/full)

def ContrastSound (value : Option Band) (a e x z : ℝ) : Prop :=
  ∀ band, value = some band → 0 < e ∧ 0 < z ∧ Contains band (a / e - x / z)

def Sound {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (q : LagWindowRegistration) (rows : Rows) : Prop :=
  (∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    integrateWorld row.name row.lawPin w s.eventBand s.withheld s.order = some row ∧
    ∀ m : WorldModel w s.withheld, ∃ first second : Clock, NamedClocks w q.first q.second first second ∧
      PhysicalMasses m s.eventBand first second q.band (rowMasses rows row) ∧
      (physicalMass m (lagSet first second q.band) =
        physicalMass m (lagSet first second q.band ∩ targetSet m s.eventBand) +
        physicalMass m (lagSet first second q.band ∩ (targetSet m s.eventBand)ᶜ)) ∧
      OutsidePartition m (lagSet first second q.band) (targetSet m s.eventBand) ∧
      CoupledLagWindowMeasure.MassesOn m s.eventBand (lagSet first second q.band)ᶜ (outsideMasses rows row)) ∧
  ∀ f x y e a b : String → ℝ, OriginalMasses s lookup q f x y e a b →
    ∀ name p, (name,p) ∈ s.priors →
      let v := scenario s rows p
      let o := outsideScenario s rows p
      let outside := s.trueMass p f - s.trueMass p e
      let outsideTarget := s.trueMass p x - s.trueMass p a
      (name,v) ∈ report s rows ∧ s.trueMass p e = s.trueMass p a + s.trueMass p b ∧
        ViewSound v (s.trueMass p e) (s.trueMass p a) ∧
        RatioSound (hull (report s rows)) (s.trueMass p a) (s.trueMass p e) ∧
        MassBound (weightedBand s.worlds (weight p) fullBand) (s.trueMass p f) ∧
        RatioSound v.lagProbability (s.trueMass p e) (s.trueMass p f) ∧
        RatioSound v.jointProbability (s.trueMass p a) (s.trueMass p f) ∧
        RatioSound (lagHull (report s rows)) (s.trueMass p e) (s.trueMass p f) ∧
        RatioSound (jointHull (report s rows)) (s.trueMass p a) (s.trueMass p f) ∧
        (name,o) ∈ outsideReport s rows ∧ ViewSound o.outside outside outsideTarget ∧
        RatioSound o.outside.lagProbability outside (s.trueMass p f) ∧
        RatioSound o.outside.jointProbability outsideTarget (s.trueMass p f) ∧
        RatioSound (outsideHull (outsideReport s rows)) outsideTarget outside ∧
        RatioSound (outsideLagHull (outsideReport s rows)) outside (s.trueMass p f) ∧
        RatioSound (outsideJointHull (outsideReport s rows)) outsideTarget (s.trueMass p f) ∧
        ContrastSound o.contrast (s.trueMass p a) (s.trueMass p e) outsideTarget outside ∧
        ContrastSound (contrastHull (outsideReport s rows)) (s.trueMass p a) (s.trueMass p e)
          outsideTarget outside

private theorem remainder_sound {f e : Band} {total selected : ℝ}
    (full : MassBound f total) (inside : MassBound e selected) (nested : selected ≤ total) :
    MassBound (remainder f e) (total - selected) := by
  refine ⟨le_max_left _ _,?_,?_⟩
  · simp only [remainder,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
    exact max_le (sub_nonneg.mpr nested) (sub_le_sub full.lower inside.upper)
  · simp only [remainder,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
    exact (sub_le_sub full.upper inside.lower).trans (le_max_right _ _)

private theorem tighten_sound {l r : Band} {mass : ℝ}
    (left : MassBound l mass) (right : MassBound r mass) : MassBound (tighten l r) mass :=
  left.meet right

private theorem contrast_sound {inside outside : Option Band} {a e x z : ℝ}
    (first : RatioSound inside a e) (second : RatioSound outside x z) :
    ContrastSound (inside.bind fun l => outside.map (difference l)) a e x z := by
  intro band result
  cases inside with
  | none => simp at result
  | some l =>
    cases outside with
    | none => simp at result
    | some r =>
      have same : difference l r = band := by simpa using result
      have i := first l rfl
      have o := second r rfl
      refine ⟨i.1,o.1,?_⟩
      rw [← same]
      simp only [Contains,difference,Rat.cast_sub]
      exact ⟨sub_le_sub i.2.1 o.2.2,sub_le_sub i.2.2 o.2.1⟩

private theorem view_sound {e a b : Band} {lag joint : Option Band} {z x y : ℝ}
    (evidence : MassBound e z) (event : MassBound a x) (other : MassBound b y) (partition : z = x+y) :
    ViewSound (makeView e a b lag joint) z x := by
  by_cases positive : 0 < e.1
  · have hz := evidence.positive_of_lower positive
    have ratio := CalibratedPosteriorBounds.probability_encloses event other
      (show 0 < x+y from partition ▸ hz)
    rw [← partition] at ratio
    rw [makeView,if_pos positive]
    exact ⟨evidence,rfl,hz,ratio⟩
  · by_cases zero : e.2 = 0
    · rw [makeView,if_neg positive,if_pos zero]
      exact ⟨evidence,Or.inl ⟨rfl,zero,evidence.zero_of_upper zero⟩⟩
    · have lo : e.1 = 0 := le_antisymm (le_of_not_gt positive) evidence.nonnegative
      have hi : 0 < e.2 := by
        have nonneg : (0 : ℝ) ≤ (e.2 : ℝ) :=
          (show (0 : ℝ) ≤ (e.1 : ℝ) by exact_mod_cast evidence.nonnegative).trans
            (evidence.lower.trans evidence.upper)
        exact lt_of_le_of_ne (by exact_mod_cast nonneg) (Ne.symm zero)
      rw [makeView,if_neg positive,if_neg zero]
      exact ⟨evidence,Or.inr ⟨rfl,lo,hi⟩⟩

private theorem conditional_sound {v : View} {z x : ℝ} (view : ViewSound v z x) :
    RatioSound v.probability x z := by
  intro band defined
  have proved := view.2
  rw [defined] at proved
  exact proved.2

private theorem hull_member {α : Type} (get : α → Option Band) {rs : List (String × α)} {r : String × α}
    {band : Band} (member : r ∈ rs) (result : fieldHull get rs = some band) :
    ∃ b, get r.2 = some b ∧ b ∈ rs.filterMap (fun r => get r.2) ∧
      CalibratedPosteriorStudy.hull? (rs.filterMap fun r => get r.2) = some band := by
  unfold fieldHull at result
  split at result
  · rename_i defined
    have chosen := List.all_eq_true.mp defined r member
    cases hp : get r.2 with
    | none => simp [hp] at chosen
    | some b => exact ⟨b,by simp [hp],List.mem_filterMap.mpr ⟨r,member,hp⟩,result⟩
  · contradiction

private theorem hull_sound {α : Type} (get : α → Option Band) {rs : List (String × α)}
    {name : String} {v : α} {z x : ℝ}
    (member : (name,v) ∈ rs) (view : RatioSound (get v) x z) : RatioSound (fieldHull get rs) x z := by
  intro band result
  obtain ⟨b,hp,present,formed⟩ := hull_member get member result
  have science := view b hp
  exact ⟨science.1,CalibratedPosteriorStudy.hull_contains formed present _ science.2⟩

private theorem contrast_hull_sound {rs : OutsideReports} {name : String} {v : OutsideView} {a e x z : ℝ}
    (member : (name,v) ∈ rs) (view : ContrastSound v.contrast a e x z) :
    ContrastSound (contrastHull rs) a e x z := by
  intro band result
  obtain ⟨b,hp,present,formed⟩ := hull_member OutsideView.contrast member result
  have science := view b hp
  exact ⟨science.1,science.2.1,CalibratedPosteriorStudy.hull_contains formed present _ science.2.2⟩

private theorem portion_sound {p f : Band} {x z : ℝ} (part : MassBound p x) (full : MassBound f z)
    (subset : x ≤ z) : RatioSound (portion p f) x z := by
  intro band result
  by_cases positive : 0 < f.1
  · have eq : (min 1 (p.1/f.2),min 1 (p.2/f.1)) = band := by simpa [portion,positive] using result
    have lo : (0 : ℝ) < (f.1 : ℝ) := by exact_mod_cast positive
    have pos := full.positive_of_lower positive
    have hi := pos.trans_le full.upper
    have nonnegative : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast part.nonnegative
    have hx := nonnegative.trans part.lower
    refine ⟨pos,?_⟩
    rw [← eq]
    simp only [Contains,Rat.cast_min,Rat.cast_one,Rat.cast_div]
    constructor
    · apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ hi pos).mpr
      exact (mul_le_mul_of_nonneg_right part.lower pos.le).trans (mul_le_mul_of_nonneg_left full.upper hx)
    · apply le_min ((div_le_iff₀ pos).mpr (by simpa using subset))
      apply (div_le_div_iff₀ pos lo).mpr
      exact (mul_le_mul_of_nonneg_right part.upper lo.le).trans
        (mul_le_mul_of_nonneg_left full.lower (hx.trans part.upper))
  · simp [portion,positive] at result

private theorem weighted_le (rows : List WorldIntegrals) (p : Prior) (f g : String → ℝ)
    (weights : ∀ r ∈ rows, 0 ≤ weight p r) (subset : ∀ r ∈ rows, f r.name ≤ g r.name) :
    weightedMass rows (weight p) (fun r => f r.name) ≤ weightedMass rows (weight p) (fun r => g r.name) := by
  induction rows with
  | nil => simp [weightedMass]
  | cons r rs ih =>
    have sign : (0 : ℝ) ≤ (weight p r : ℝ) := by exact_mod_cast weights r (List.Mem.head _)
    have tail := ih (fun a ha => weights a (List.mem_cons_of_mem r ha))
      (fun a ha => subset a (List.mem_cons_of_mem r ha))
    simpa only [weightedMass,List.map_cons,List.sum_cons] using
      add_le_add (mul_le_mul_of_nonneg_left (subset r (List.Mem.head _)) sign) tail

private structure RowBounds (r : WorldIntegrals) (rows : Rows) (f x y e a b : ℝ) : Prop where
  full : MassBound (fullBand r) f
  fullEvent : MassBound (fullEventBand r) x
  fullOther : MassBound (fullOtherBand r) y
  lag : MassBound (rowMasses rows r).evidence e
  event : MassBound (rowMasses rows r).event a
  other : MassBound (rowMasses rows r).complement b
  outside : MassBound (outsideMasses rows r).evidence (f-e)
  outsideTarget : MassBound (outsideMasses rows r).event (x-a)
  outsideOther : MassBound (outsideMasses rows r).complement (y-b)
  partition : e = a+b
  fullPartition : f = x+y
  event_le_lag : a ≤ e
  lag_le_full : e ≤ f
  event_le_full : a ≤ x
  other_le_full : b ≤ y

theorem reconstructed_lag_window {n : Nat} {request physicalModel : Value} {wrapperPin targetId : String}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction} {q : LagWindowRegistration}
    {rows : Rows} (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (weights : s.registeredWeightsOK = true) (checked : rowsOK s (requestWorld request recover) q rows = true) :
    Sound s (requestWorld request recover) q rows := by
  have dimension : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have roster := original_roster_of_reconstruct parsed
  have entry (r : WorldIntegrals) (hr : r ∈ s.worlds) (w : World n)
      (hw : requestWorld request recover r.name r.lawPin = some w) :
      r.integral.geometry = true ∧ 0 ≤ r.integral.masses.evidence.1 ∧
      0 ≤ r.integral.masses.event.1 ∧ 0 ≤ r.integral.masses.complement.1 ∧
      0 ≤ (rowMasses rows r).evidence.1 ∧ 0 ≤ (rowMasses rows r).event.1 ∧
      0 ≤ (rowMasses rows r).complement.1 ∧
      0 ≤ (outsideMasses rows r).evidence.1 ∧ 0 ≤ (outsideMasses rows r).event.1 ∧
      0 ≤ (outsideMasses rows r).complement.1 ∧
      worldMasses w s.withheld s.eventBand q.first q.second q.band = some (rowMasses rows r) ∧
      CoupledLagWindowTails.worldMasses w s.withheld s.eventBand q.first q.second q.band =
        some (outsideMasses rows r) := by
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 r hr
    simpa only [hw,decide_eq_true_eq] using ok
  constructor
  · intro r hr
    obtain ⟨w,built,integral⟩ := roster r hr
    refine ⟨w,built,integral,?_⟩
    intro m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,run,outsideRun⟩ := entry r hr w built
    obtain ⟨first,second,named,bounds⟩ := CoupledLagWindowMeasure.original_world_masses w dimension
      s.withheld s.eventBand q.first q.second q.band m run
    exact ⟨first,second,named,bounds,CoupledLagWindowMeasure.named_world_partition w dimension s.withheld
      s.eventBand q.first q.second q.band m first second named run,
      CoupledLagWindowMeasure.named_world_outside_partition m dimension first second run,
      CoupledLagWindowTails.named_world_masses m dimension first second named outsideRun⟩
  · intro f x y e a b physical name p selected
    have row (r : WorldIntegrals) (hr : r ∈ s.worlds) :
        RowBounds r rows (f r.name) (x r.name) (y r.name) (e r.name) (a r.name) (b r.name) := by
      obtain ⟨w,hw,m,first,second,named,hf,hx,hy,he,ha,hb⟩ := physical r hr
      obtain ⟨geom,fl,xl,yl,el,al,bl,ol,ot,oo,run,outsideRun⟩ := entry r hr w hw
      obtain ⟨original,originalId,fit⟩ := roster r hr
      have same : original = w := Option.some.inj (originalId.symm.trans hw)
      subst original
      obtain ⟨built,eventEq,_⟩ := CoupledPosteriorMeasure.replay_inputs r.name r.lawPin s.eventBand s.order fit
      obtain ⟨full,fullEvent,fullOther⟩ := CoupledPosteriorMeasure.original_world_masses w dimension
        r.name r.lawPin s.eventBand s.withheld s.order m fit geom
      have transported := CoupledLagWindowMeasure.full_event_masses m dimension built s.eventBand
      rw [CoupledLagWindowMeasure.full_evidence m dimension built] at full
      rw [eventEq,transported.1] at fullEvent
      rw [eventEq,transported.2] at fullOther
      obtain ⟨eb,ab,bb⟩ := CoupledLagWindowMeasure.named_world_masses w dimension s.withheld s.eventBand
        q.first q.second q.band m first second named run
      have nested := CoupledLagWindowMeasure.named_world_mass_order w dimension s.withheld s.eventBand
        q.first q.second q.band m first second named run
      have parts := CoupledLagWindowMeasure.named_world_outside_partition m dimension first second run
      obtain ⟨outer,outerTarget,outerOther⟩ :=
        CoupledLagWindowTails.named_world_masses m dimension first second named outsideRun
      have rest {total inside outside : ℝ} (partition : total = inside + outside) :
          outside = total - inside := by
        rw [partition]
        ring
      rw [rest parts.fullLag] at outer
      rw [rest parts.targetLag] at outerTarget
      rw [rest parts.otherLag] at outerOther
      rw [hf,hx,hy,he,ha,hb]
      exact ⟨⟨fl,full.1,full.2⟩,⟨xl,fullEvent.1,fullEvent.2⟩,⟨yl,fullOther.1,fullOther.2⟩,
        ⟨el,eb.1,eb.2⟩,⟨al,ab.1,ab.2⟩,⟨bl,bb.1,bb.2⟩,
        ⟨ol,outer.1,outer.2⟩,⟨ot,outerTarget.1,outerTarget.2⟩,⟨oo,outerOther.1,outerOther.2⟩,
        CoupledLagWindowMeasure.named_world_partition w dimension s.withheld s.eventBand q.first q.second
          q.band m first second named run,parts.fullTarget,nested.2.1,nested.2.2.2,
        (le_add_of_nonneg_right parts.outsideTarget).trans_eq parts.targetLag.symm,
        (le_add_of_nonneg_right parts.outsideOther).trans_eq parts.otherLag.symm⟩
    have nonnegative (r : WorldIntegrals) (hr : r ∈ s.worlds) : 0 ≤ weight p r := by
      have positive := List.all_eq_true.mp weights (name,p) selected
      have inRows : (("",r.name),r.integral) ∈ s.integralRows := List.mem_map.mpr ⟨r,hr,rfl⟩
      have good := List.all_eq_true.mp positive _ inRows
      cases h : p.lookup ("",r.name) with
      | none => simp [h] at good
      | some v => simpa [weight,h] using (show 0 ≤ v by simpa [h] using good)
    have total (get : WorldIntegrals → Band) (f : String → ℝ)
        (bound : ∀ r ∈ s.worlds, MassBound (get r) (f r.name)) :
        MassBound (weightedBand s.worlds (weight p) get) (s.trueMass p f) := by
      rw [source_sum]
      exact CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ nonnegative bound
    have partition (f x y : String → ℝ) (parts : ∀ r ∈ s.worlds, f r.name = x r.name + y r.name) :
        s.trueMass p f = s.trueMass p x + s.trueMass p y := by
      rw [source_sum s p f,source_sum s p x,source_sum s p y,← CalibratedPosteriorBounds.weightedMass_add]
      unfold weightedMass
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      dsimp only
      rw [parts r hr]
    have split := partition e a b fun r hr => (row r hr).partition
    have fullSplit := partition f x y fun r hr => (row r hr).fullPartition
    have full := total fullBand f fun r hr => (row r hr).full
    have fullEvent := total fullEventBand x fun r hr => (row r hr).fullEvent
    have fullOther := total fullOtherBand y fun r hr => (row r hr).fullOther
    have lag := total (fun r => (rowMasses rows r).evidence) e fun r hr => (row r hr).lag
    have joint := total (fun r => (rowMasses rows r).event) a fun r hr => (row r hr).event
    have other := total (fun r => (rowMasses rows r).complement) b fun r hr => (row r hr).other
    have view : ViewSound (scenario s rows p) (s.trueMass p e) (s.trueMass p a) := view_sound lag joint other split
    have lag_le : s.trueMass p e ≤ s.trueMass p f := by
      rw [source_sum s p e,source_sum s p f]
      exact weighted_le s.worlds p e f nonnegative fun r hr => (row r hr).lag_le_full
    have joint_le : s.trueMass p a ≤ s.trueMass p f := by
      rw [source_sum s p a,source_sum s p f]
      exact weighted_le s.worlds p a f nonnegative fun r hr => (row r hr).event_le_lag.trans (row r hr).lag_le_full
    have projections (e a b : Band) (l j : Option Band) :
        (makeView e a b l j).lagProbability = l ∧ (makeView e a b l j).jointProbability = j := by
      by_cases positive : 0 < e.1 <;> by_cases zero : e.2 = 0 <;> simp [makeView,positive,zero]
    have lagRatio : RatioSound (scenario s rows p).lagProbability (s.trueMass p e) (s.trueMass p f) := by
      unfold scenario
      rw [(projections _ _ _ _ _).1]
      exact portion_sound lag full lag_le
    have jointRatio : RatioSound (scenario s rows p).jointProbability (s.trueMass p a) (s.trueMass p f) := by
      unfold scenario
      rw [(projections _ _ _ _ _).2]
      exact portion_sound joint full joint_le
    have member : (name,scenario s rows p) ∈ report s rows := List.mem_map.mpr ⟨(name,p),selected,rfl⟩
    have conditional := conditional_sound view
    have event_le : s.trueMass p a ≤ s.trueMass p x := by
      rw [source_sum s p a,source_sum s p x]
      exact weighted_le s.worlds p a x nonnegative fun r hr => (row r hr).event_le_full
    have other_le : s.trueMass p b ≤ s.trueMass p y := by
      rw [source_sum s p b,source_sum s p y]
      exact weighted_le s.worlds p b y nonnegative fun r hr => (row r hr).other_le_full
    have subtraction (f e : String → ℝ) :
        s.trueMass p (fun name => f name - e name) = s.trueMass p f - s.trueMass p e := by
      have equiv := partition f (fun name => f name - e name) e
        (fun r _ => (sub_add_cancel (f r.name) (e r.name)).symm)
      linarith only [equiv]
    have tail := total (fun r => (outsideMasses rows r).evidence) (fun name => f name - e name)
      (fun r hr => (row r hr).outside)
    have tailTarget := total (fun r => (outsideMasses rows r).event) (fun name => x name - a name)
      (fun r hr => (row r hr).outsideTarget)
    have tailOther := total (fun r => (outsideMasses rows r).complement) (fun name => y name - b name)
      (fun r hr => (row r hr).outsideOther)
    rw [subtraction f e] at tail
    rw [subtraction x a] at tailTarget
    rw [subtraction y b] at tailOther
    have outside := tighten_sound tail (remainder_sound full lag lag_le)
    have outsideTarget := tighten_sound tailTarget (remainder_sound fullEvent joint event_le)
    have outsideOther := tighten_sound tailOther (remainder_sound fullOther other other_le)
    have outsideSplit : s.trueMass p f - s.trueMass p e =
        (s.trueMass p x - s.trueMass p a) + (s.trueMass p y - s.trueMass p b) := by
      rw [fullSplit,split]
      ring
    have outView : ViewSound (outsideScenario s rows p).outside
        (s.trueMass p f - s.trueMass p e) (s.trueMass p x - s.trueMass p a) :=
      view_sound outside outsideTarget outsideOther outsideSplit
    have realNonneg {band : Band} {value : ℝ} (h : MassBound band value) : 0 ≤ value :=
      (show (0 : ℝ) ≤ (band.1 : ℝ) by exact_mod_cast h.nonnegative).trans h.lower
    have outside_le := sub_le_self (s.trueMass p f) (realNonneg lag)
    have full_target_le : s.trueMass p x ≤ s.trueMass p f := by
      rw [fullSplit]
      exact le_add_of_nonneg_right (realNonneg fullOther)
    have outside_target_le := (sub_le_self (s.trueMass p x) (realNonneg joint)).trans full_target_le
    have outLagRatio : RatioSound (outsideScenario s rows p).outside.lagProbability
        (s.trueMass p f - s.trueMass p e) (s.trueMass p f) := by
      dsimp only [outsideScenario]
      rw [(projections _ _ _ _ _).1]
      exact portion_sound outside full outside_le
    have outJointRatio : RatioSound (outsideScenario s rows p).outside.jointProbability
        (s.trueMass p x - s.trueMass p a) (s.trueMass p f) := by
      dsimp only [outsideScenario]
      rw [(projections _ _ _ _ _).2]
      exact portion_sound outsideTarget full outside_target_le
    have outMember : (name,outsideScenario s rows p) ∈ outsideReport s rows :=
      List.mem_map.mpr ⟨(name,p),selected,rfl⟩
    have outConditional := conditional_sound outView
    have contrast : ContrastSound (outsideScenario s rows p).contrast
        (s.trueMass p a) (s.trueMass p e) (s.trueMass p x - s.trueMass p a) (s.trueMass p f - s.trueMass p e) :=
      contrast_sound conditional outConditional
    exact ⟨member,split,view,hull_sound View.probability member conditional,full,lagRatio,jointRatio,
      hull_sound View.lagProbability member lagRatio,hull_sound View.jointProbability member jointRatio,
      outMember,outView,outLagRatio,outJointRatio,
      hull_sound (fun v : OutsideView => v.outside.probability) outMember outConditional,
      hull_sound (fun v : OutsideView => v.outside.lagProbability) outMember outLagRatio,
      hull_sound (fun v : OutsideView => v.outside.jointProbability) outMember outJointRatio,contrast,
      contrast_hull_sound outMember contrast⟩

#print axioms reconstructed_lag_window
end
end SciCert.UQ.CoupledLagWindowPosterior
