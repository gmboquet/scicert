import SciCert.UQ.CoupledChronologyComponentOriginals
import SciCert.UQ.CoupledChronologyComponentMeasure

/-! Infer the label drawn from a registered chronology mixture. Distinct
labels keep their own weight even if their lag supports overlap or coincide.
The conditional target probability uses the selected component's evidence. -/
namespace SciCert.UQ.CoupledChronologyComponentPosterior

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound Contains Direction)
open CalibratedPosteriorMixture (Prior probability)
open CalibratedPolygonPosterior (addBand)
open CoupledHistoryOriginals (World)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Rows rowsOK)
open CoupledChronologyPosteriorLaw (Family OrderTables orderChecks)
open CoupledChronologyComponentMeasure (aggregateBand selectedMass selectedEvent selectedComplement otherMass fullMass
  modeOrderBand orderSections orderSections_measurable jointOrder)
open CoupledLagWindowMeasure (Bands)

structure View where
  evidence : Band
  event : Band
  complement : Band
  other : Band
  probability : Option Band
  joint : Option Band
  conditionalStatus : String
  conditional : Option Band
  deriving DecidableEq

abbrev Reports := List (String × View)

private def makeView (z a b o : Band) : View :=
  let full := 0 < z.1 + o.1
  let status := if 0 < z.1 then "BOUNDED" else if z.2 = 0 then "ZERO_EVIDENCE" else "POSITIVE_NORMALIZER_UNRESOLVED"
  ⟨z,a,b,o,if full then some (probability z o) else none,
    if full then some (probability a (addBand b o)) else none,
    status,if 0 < z.1 then some (probability a b) else none⟩

def scenario (q : Registration) (rows : Rows) (p : Prior) (selected : String) : View :=
  let yes := aggregateBand q rows p (fun k => k == selected)
  makeView (yes Bands.evidence) (yes Bands.event) (yes Bands.complement)
    (aggregateBand q rows p (fun k => k != selected) Bands.evidence)

def report (q : Registration) (rows : Rows) (selected : String) : Reports :=
  q.priors.map fun (name,p) => (name,scenario q rows p selected)

private def fieldHull (get : View → Option Band) (rs : Reports) : Option Band := do
  let bands ← rs.mapM fun r => get r.2
  CalibratedPosteriorStudy.hull? bands

def componentHull := fieldHull View.probability
def jointHull := fieldHull View.joint
def conditionalHull := fieldHull View.conditional

def modeOrderProbability (q : Registration) (rows : Rows) (tables : OrderTables)
    (p : Prior) (key : String) (d : Direction) : Option Band :=
  if 0 < (scenario q rows p key).evidence.1 then
    some (probability (modeOrderBand q rows p tables key d Prod.fst) (modeOrderBand q rows p tables key d Prod.snd))
  else none

def modeOrderReport (q : Registration) (rows : Rows) (tables : OrderTables)
    (key : String) (d : Direction) : List (String × Option Band) :=
  q.priors.map fun (name,p) => (name,modeOrderProbability q rows tables p key d)

def modeOrderHull (rs : List (String × Option Band)) : Option Band := do
  let bands ← rs.mapM Prod.snd
  CalibratedPosteriorStudy.hull? bands

def modeOrderKind (q : Registration) (rows : Rows) (tables : OrderTables) : String :=
  let probabilities := q.windows.flatMap fun (k,_) =>
    [Direction.before,.after,.tie].flatMap fun d => (modeOrderReport q rows tables k d).map Prod.snd
  if probabilities.all Option.isSome then
    if probabilities.all (fun v => v.any fun b => b.1 == b.2) then "exact-posterior-quantities" else "outer-enclosure"
  else if q.priors.all (fun (_,p) => (CoupledChronologyMixture.scenario rows p).status == "ZERO_EVIDENCE") then "zero-evidence"
  else if probabilities.any Option.isSome then "partially-defined-posterior" else "unresolved"

private def defined (v : View) : Bool := v.probability.isSome && v.joint.isSome && v.conditional.isSome
private def anyDefined (v : View) : Bool := v.probability.isSome || v.joint.isSome || v.conditional.isSome

private def singleton (v : View) : Bool :=
  match v.probability, v.joint, v.conditional with
  | some p, some j, some c => ((p.1 == p.2) && (j.1 == j.2)) && (c.1 == c.2)
  | _, _, _ => false

def kind (rs : Reports) : String :=
  if rs.all (fun r => r.2.evidence.2 + r.2.other.2 == 0) then "zero-evidence"
  else if rs.all (fun r => defined r.2) then
    if rs.all (fun r => singleton r.2) then "exact-posterior-quantities" else "outer-enclosure"
  else if rs.any (fun r => anyDefined r.2) then "partially-defined-posterior" else "unresolved"

def overallKind (fitted component : String) : String :=
  if component == "exact-posterior-quantities" then fitted else component

/-- Raw masses may be outer bounds while all the issued probabilities are point values. -/
theorem kind_exact {rs : Reports} (exactKind : kind rs = "exact-posterior-quantities") {name : String} {v : View}
    (registered : (name,v) ∈ rs) : ∃ p j c, v.probability = some p ∧ v.joint = some j ∧ v.conditional = some c ∧
      p.1 = p.2 ∧ j.1 = j.2 ∧ c.1 = c.2 := by
  unfold kind at exactKind
  split at exactKind
  · exact False.elim ((by decide : ("zero-evidence" : String) ≠ "exact-posterior-quantities") exactKind)
  split at exactKind
  · split at exactKind
    · rename_i points
      have valid := List.all_eq_true.mp points (name,v) registered
      change singleton v = true at valid
      cases hp : v.probability with
      | none => simp [singleton,hp] at valid
      | some p =>
        cases hj : v.joint with
        | none => simp [singleton,hp,hj] at valid
        | some j =>
          cases hc : v.conditional with
          | none => simp [singleton,hp,hj,hc] at valid
          | some c =>
            simp only [singleton,hp,hj,hc,Bool.and_eq_true] at valid
            exact ⟨p,j,c,by simp [hp],by simp [hj],by simp [hc],
              eq_of_beq valid.1.1,eq_of_beq valid.1.2,eq_of_beq valid.2⟩
    · exact False.elim ((by decide : ("outer-enclosure" : String) ≠ "exact-posterior-quantities") exactKind)
  · split at exactKind
    · exact False.elim ((by decide : ("partially-defined-posterior" : String) ≠ "exact-posterior-quantities") exactKind)
    · exact False.elim ((by decide : ("unresolved" : String) ≠ "exact-posterior-quantities") exactKind)

private theorem add_bound {a b : Band} {x y : ℝ} (ha : MassBound a x) (hb : MassBound b y) :
    MassBound (addBand a b) (x+y) :=
  ⟨add_nonneg ha.nonnegative hb.nonnegative,
    by simpa only [addBand,Rat.cast_add] using add_le_add ha.lower hb.lower,
    by simpa only [addBand,Rat.cast_add] using add_le_add ha.upper hb.upper⟩

def Reported (value : Option Band) (num denom : ℝ) : Prop :=
  ∀ band, value = some band → 0 < denom ∧ Contains band (num/denom)

structure Bounds (v : View) (z a b o total : ℝ) : Prop where
  evidence : MassBound v.evidence z
  event : MassBound v.event a
  complement : MassBound v.complement b
  other : MassBound v.other o
  full : MassBound (addBand v.evidence v.other) total
  within : z = a+b
  whole : total = z+o
  marginal : Reported v.probability z total
  joint : Reported v.joint a total
  conditional : Reported v.conditional a z
  zero : v.conditionalStatus = "ZERO_EVIDENCE" → z = 0 ∧ v.conditional = none
  unresolved : v.conditionalStatus = "POSITIVE_NORMALIZER_UNRESOLVED" →
    v.evidence.1 = 0 ∧ 0 < v.evidence.2 ∧ v.conditional = none

private theorem scenario_bounds {z a b o : Band} {Z A B O T : ℝ}
    (hz : MassBound z Z) (ha : MassBound a A) (hb : MassBound b B) (ho : MassBound o O)
    (within : Z = A+B) (whole : T = Z+O) : Bounds (makeView z a b o) Z A B O T := by
  have full : MassBound (addBand z o) T := whole.symm ▸ add_bound hz ho
  refine ⟨hz,ha,hb,ho,full,within,whole,?_,?_,?_,?_,?_⟩
  · intro band reported
    by_cases positive : 0 < z.1+o.1
    · have eq : probability z o = band := by simpa [makeView,positive] using reported
      have ht := full.positive_of_lower positive
      refine ⟨ht,?_⟩
      rw [← eq,whole]
      exact CalibratedPosteriorBounds.probability_encloses hz ho (whole ▸ ht)
    · simp [makeView,positive] at reported
  · intro band reported
    by_cases positive : 0 < z.1+o.1
    · have eq : probability a (addBand b o) = band := by simpa [makeView,positive] using reported
      have ht := full.positive_of_lower positive
      have partition : T = A+(B+O) := by rw [whole,within,add_assoc]
      refine ⟨ht,?_⟩
      rw [← eq,partition]
      exact CalibratedPosteriorBounds.probability_encloses ha (add_bound hb ho) (partition ▸ ht)
    · simp [makeView,positive] at reported
  · intro band reported
    by_cases positive : 0 < z.1
    · have eq : probability a b = band := by simpa [makeView,positive] using reported
      have pos := hz.positive_of_lower positive
      refine ⟨pos,?_⟩
      rw [← eq,within]
      exact CalibratedPosteriorBounds.probability_encloses ha hb (within ▸ pos)
    · simp [makeView,positive] at reported
  · intro zero
    by_cases positive : 0 < z.1
    · simp [makeView,positive] at zero
    · by_cases upper : z.2 = 0
      · exact ⟨hz.zero_of_upper upper,by simp [makeView,positive]⟩
      · simp [makeView,positive,upper] at zero
  · intro unresolved
    by_cases positive : 0 < z.1
    · simp [makeView,positive] at unresolved
    · by_cases upper : z.2 = 0
      · simp [makeView,positive,upper] at unresolved
      · have nonnegative : (0 : ℝ) ≤ (z.2 : ℝ) :=
          (show (0 : ℝ) ≤ (z.1 : ℝ) by exact_mod_cast hz.nonnegative).trans (hz.lower.trans hz.upper)
        exact ⟨le_antisymm (le_of_not_gt positive) hz.nonnegative,
          lt_of_le_of_ne (by exact_mod_cast nonnegative) (Ne.symm upper),by simp [makeView,positive]⟩

private theorem hull_contains (get : View → Option Band) {rs : Reports} {name : String} {v : View}
    {num denom : ℝ} (member : (name,v) ∈ rs) (row : Reported (get v) num denom) :
    Reported (fieldHull get rs) num denom := by
  intro band published
  obtain ⟨bands,all,formed⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨part,used,status⟩ := CalibratedPosteriorStudy.map_some_member (fun r : String × View => get r.2) rs all member
  obtain ⟨positive,inside⟩ := row part status
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains formed used _ inside⟩

noncomputable section
variable {n : Nat} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}

structure MassReport (f : Family q lookup rows) (p : Prior) (key : String) : Prop where
  scenarioBounds : Bounds (scenario q rows p key) (selectedMass f p key) (selectedEvent f p key)
    (selectedComplement f p key) (otherMass f p key) (fullMass f p)
  marginalHull : Reported (componentHull (report q rows key)) (selectedMass f p key) (fullMass f p)
  jointHull : Reported (CoupledChronologyComponentPosterior.jointHull (report q rows key)) (selectedEvent f p key) (fullMass f p)
  targetHull : Reported (conditionalHull (report q rows key)) (selectedEvent f p key) (selectedMass f p key)

theorem mass_report (q : Registration) (lookup : String → String → Option (World n)) (hn : n = 1 ∨ n = 2)
    (rows : Rows) (checked : rowsOK q lookup rows = true)
    (lower : CoupledChronologyComponentMeasure.lowerChecks rows = true)
    (f : Family q lookup rows) (name : String) (p : Prior) (hp : (name,p) ∈ q.priors) (key : String) :
    MassReport f p key := by
  obtain ⟨z,a,b,o⟩ := CoupledChronologyComponentMeasure.selected_bounds q lookup hn rows checked lower f name p hp key
  have within := CoupledChronologyComponentMeasure.selected_partition q lookup hn rows checked f name p hp key
  have total := CoupledChronologyComponentMeasure.full_partition q lookup hn rows checked f name p hp key
  have bound : Bounds (scenario q rows p key) (selectedMass f p key) (selectedEvent f p key)
      (selectedComplement f p key) (otherMass f p key) (fullMass f p) := scenario_bounds z a b o within total
  have member : (name,scenario q rows p key) ∈ report q rows key := List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  exact ⟨bound,hull_contains View.probability member bound.marginal,hull_contains View.joint member bound.joint,
    hull_contains View.conditional member bound.conditional⟩

open MeasureTheory
open CoupledChronologyComponentMeasure (law selectedSet jointTarget)

def ProbabilityBound {X : Type*} [MeasurableSpace X] (value : Option Band) (μ : Measure X) (s : Set X) : Prop :=
  ∀ band, value = some band → IsProbabilityMeasure μ ∧ Contains band (μ.real s)

def ConditionalBound {X : Type*} [MeasurableSpace X] (value : Option Band) (μ : Measure X) (joint selected : Set X) : Prop :=
  ∀ band, value = some band → IsProbabilityMeasure μ ∧ 0 < μ.real selected ∧
    Contains band (μ.real joint / μ.real selected)

/-- All three probabilities describe the same posterior on the world, the
drawn component label, and the original shared nuisance assignment. -/
structure PosteriorReport (f : Family q lookup rows) (p : Prior) (key : String) : Prop where
  masses : MassReport f p key
  marginal : ProbabilityBound (scenario q rows p key).probability (law f p) (selectedSet n rows key)
  joint : ProbabilityBound (scenario q rows p key).joint (law f p) (jointTarget f key)
  conditional : ConditionalBound (scenario q rows p key).conditional (law f p) (jointTarget f key) (selectedSet n rows key)
  marginalHull : ProbabilityBound (componentHull (report q rows key)) (law f p) (selectedSet n rows key)
  jointHull : ProbabilityBound (CoupledChronologyComponentPosterior.jointHull (report q rows key)) (law f p) (jointTarget f key)
  conditionalHull : ConditionalBound (CoupledChronologyComponentPosterior.conditionalHull (report q rows key))
    (law f p) (jointTarget f key) (selectedSet n rows key)

def Sound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows) (key : String) : Prop :=
  ∀ f : Family q lookup rows, ∀ name p, (name,p) ∈ q.priors →
    (name,scenario q rows p key) ∈ report q rows key ∧ PosteriorReport f p key

theorem reconstructed_component (q : Registration) (lookup : String → String → Option (World n)) (hn : n = 1 ∨ n = 2)
    (rows : Rows) (checked : rowsOK q lookup rows = true)
    (lower : CoupledChronologyComponentMeasure.lowerChecks rows = true) (key : String) : Sound q lookup rows key := by
  intro f name p hp
  have mass := mass_report q lookup hn rows checked lower f name p hp key
  have physical := CoupledChronologyComponentMeasure.labelled_posterior q lookup hn rows checked f name p hp key
  have marginal (value : Option Band) (issued : Reported value (selectedMass f p key) (fullMass f p)) :
      ProbabilityBound value (law f p) (selectedSet n rows key) := by
    intro band selected
    obtain ⟨pos,inside⟩ := issued band selected
    exact ⟨physical.probability pos,(physical.selected pos).symm ▸ inside⟩
  have joint (value : Option Band) (issued : Reported value (selectedEvent f p key) (fullMass f p)) :
      ProbabilityBound value (law f p) (jointTarget f key) := by
    intro band selected
    obtain ⟨pos,inside⟩ := issued band selected
    exact ⟨physical.probability pos,(physical.jointTarget pos).symm ▸ inside⟩
  have conditional (value : Option Band) (issued : Reported value (selectedEvent f p key) (selectedMass f p key)) :
      ConditionalBound value (law f p) (jointTarget f key) (selectedSet n rows key) := by
    intro band selected
    obtain ⟨selectedPos,inside⟩ := issued band selected
    have nonnegative := mass.scenarioBounds.other
    have rest : 0 ≤ otherMass f p key :=
      (show (0 : ℝ) ≤ ((scenario q rows p key).other.1 : ℝ) by exact_mod_cast nonnegative.nonnegative).trans nonnegative.lower
    have pos : 0 < fullMass f p := by rw [mass.scenarioBounds.whole]; exact add_pos_of_pos_of_nonneg selectedPos rest
    exact ⟨physical.probability pos,(physical.selected pos).symm ▸ div_pos selectedPos pos,
      (physical.conditional pos selectedPos).symm ▸ inside⟩
  exact ⟨List.mem_map.mpr ⟨(name,p),hp,rfl⟩,mass,marginal _ mass.scenarioBounds.marginal,
    joint _ mass.scenarioBounds.joint,conditional _ mass.scenarioBounds.conditional,
    marginal _ mass.marginalHull,joint _ mass.jointHull,conditional _ mass.targetHull⟩

def ModeOrderSound (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (tables : OrderTables) : Prop :=
  ∀ (f : Family q lookup rows) name p, (name,p) ∈ q.priors → ∀ key d,
    ConditionalBound (modeOrderProbability q rows tables p key d) (law f p) (jointOrder f key d) (selectedSet n rows key) ∧
    ConditionalBound (modeOrderHull (modeOrderReport q rows tables key d)) (law f p) (jointOrder f key d) (selectedSet n rows key)

/-- Within each label, the denominator is that label's posterior mass.
A zero or possibly zero mode mass cannot yield a conditional order band. -/
theorem reconstructed_mode_order (q : Registration) (lookup : String → String → Option (World n)) (hn : n = 1 ∨ n = 2)
    (rows : Rows) (tables : OrderTables) (checked : rowsOK q lookup rows = true)
    (lower : CoupledChronologyComponentMeasure.lowerChecks rows = true) (orders : orderChecks q lookup rows tables = true) :
    ModeOrderSound q lookup rows tables := by
  intro f name p hp key d
  let selected := selectedMass f p key
  let yes := CoupledChronologyComponentMeasure.mass f p (· == key) (orderSections f d)
  let no := CoupledChronologyComponentMeasure.mass f p (· == key) (fun i => (orderSections f d i)ᶜ)
  have measured := orderSections_measurable f d
  have within : selected = yes+no :=
    CoupledChronologyComponentMeasure.selected_partition_by q lookup hn rows checked f p key _ measured
  have base := (mass_report q lookup hn rows checked lower f name p hp key).scenarioBounds
  have ⟨a,b⟩ := CoupledChronologyComponentMeasure.mode_order_bounds hn checked orders f name p hp key d
  have scenarioOrder : Reported (modeOrderProbability q rows tables p key d) yes selected := by
    intro band present
    by_cases positive : 0 < (scenario q rows p key).evidence.1
    · have published : probability (modeOrderBand q rows p tables key d Prod.fst)
          (modeOrderBand q rows p tables key d Prod.snd) = band := by
        simpa [modeOrderProbability,positive] using present
      have pos : 0 < selected := base.evidence.positive_of_lower positive
      exact ⟨pos,by
        rw [← published,within]
        exact CalibratedPosteriorBounds.probability_encloses a b (within ▸ pos)⟩
    · simp [modeOrderProbability,positive] at present
  have physical := CoupledChronologyComponentMeasure.labelled_posterior q lookup hn rows checked f name p hp key
  have translate (value : Option Band) (reported : Reported value yes selected) :
      ConditionalBound value (law f p) (jointOrder f key d) (selectedSet n rows key) := by
    intro band present
    obtain ⟨pos,enclosed⟩ := reported band present
    have rest : 0 ≤ otherMass f p key :=
      (show (0 : ℝ) ≤ ((scenario q rows p key).other.1 : ℝ) by exact_mod_cast base.other.nonnegative).trans base.other.lower
    have full : 0 < fullMass f p := by rw [base.whole]; exact add_pos_of_pos_of_nonneg pos rest
    have ratio : (law f p).real (jointOrder f key d) / (law f p).real (selectedSet n rows key) = yes / selected := by
      have joint : (law f p).real (jointOrder f key d) = yes / fullMass f p := physical.sections _ measured full
      rw [joint,physical.selected full]
      change (yes / fullMass f p) / (selected / fullMass f p) = yes / selected
      field_simp [ne_of_gt full,ne_of_gt pos]
    exact ⟨physical.probability full,(physical.selected full).symm ▸ div_pos pos full,ratio.symm ▸ enclosed⟩
  refine ⟨translate _ scenarioOrder,translate _ ?_⟩
  intro band issued
  obtain ⟨bands,all,formed⟩ := Option.bind_eq_some_iff.mp issued
  let rs := modeOrderReport q rows tables key d
  have registered : (name,modeOrderProbability q rows tables p key d) ∈ rs := List.mem_map.mpr ⟨(name,p),hp,rfl⟩
  obtain ⟨entry,used,h⟩ := CalibratedPosteriorStudy.map_some_member
    (fun x : String × Option Band => x.2) rs all registered
  obtain ⟨pos,enclosed⟩ := scenarioOrder entry h
  exact ⟨pos,CalibratedPosteriorStudy.hull_contains formed used _ enclosed⟩

#print axioms kind_exact
#print axioms mass_report
#print axioms reconstructed_component
#print axioms reconstructed_mode_order
end
end SciCert.UQ.CoupledChronologyComponentPosterior
