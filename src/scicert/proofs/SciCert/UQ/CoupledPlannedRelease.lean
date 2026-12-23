import SciCert.UQ.CoupledPlannedOriginals
import SciCert.UQ.CoupledPlannedPosterior

namespace SciCert.UQ.CoupledPlannedRelease

open Set MeasureTheory
open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains)
open CoupledPosteriorPredictive (Registration)
open CoupledCensoredReports (Rows Reports View hull)
open CoupledPlannedReports (Question scenario)
open CoupledPosteriorOriginals (Reconstruction)
open CoupledHistoryOriginals (World)
open CoupledCensoredPosteriorLaw (Family)
open CalibratedPosteriorMixture (Prior)
open CoupledPlannedLaw (law raw event)
open ProxyCalibrationOriginals (PlannedInstrument readPlannedInstrument)

abbrev Fields := List (String × Value)

private def pin? : Value → Option String
  | .string text => if Measures.digestSyntax text then some text else none
  | _ => none

/-- Strict chart keys, original scale and offset strings, canonical type. Field
order in the original JSON objects plays no role in this comparison. -/
private def chartKey (doc : Value) : Option (Measures.Ty × String × String) := do
  let u ← MeasureSource.unit? 256 doc
  let .object fields := doc | none
  let .string scale ← field? fields "scale" | none
  let .string offset ← field? fields "offset" | none
  return (u.type,scale,offset)

def inventories (qs : List Registration) (supportPin : String) (support acquisition : Value) :
    Option (Fields × Fields) := do
  let names := qs.map Registration.channel
  guard (names.Nodup ∧ 1 ≤ names.length ∧ names.length ≤ 8)
  let _ ← pin? (.string supportPin)
  let s ← object? ["format","instruments"] support
  literal? "scicert-planned-reading-support/1" (← field? s "format")
  let a ← object? ["format","support","readings"] acquisition
  literal? "scicert-planned-reading-acquisition/1" (← field? a "format")
  literal? supportPin (← field? a "support")
  let supportRows ← object? names (← field? s "instruments")
  let readings ← object? names (← field? a "readings")
  return (supportRows,readings)

/-- The same original design pin occurs in the issued registration, the sample
support and the acquired reading. The score uses the literal released value. -/
def displayedValue (q : Registration) (design : PlannedInstrument) (supports readings : Fields) : Option ℚ := do
  let s ← object? ["instrument","sample","family","collection"] (← field? supports q.channel)
  literal? q.source (← field? s "instrument")
  let _ ← SciCert.Statistics.AffineMeasurementOriginals.label? (← field? s "sample")
  let _ ← pin? (← field? s "family")
  let _ ← pin? (← field? s "collection")
  let a ← object? ["instrument","unit","value"] (← field? readings q.channel)
  literal? q.source (← field? a "instrument")
  literal? q.channel (← field? design.fields "channel")
  let declared ← chartKey (← field? design.fields "unit")
  let received ← chartKey (← field? a "unit")
  guard (declared = received)
  rational? 256 (← field? a "value")

def canonicalReading (q : Registration) (docs : String → Option Value) (supports readings : Fields) :
    Option ℚ := do
  let doc ← docs q.source
  let d ← readPlannedInstrument doc
  let v ← displayedValue q d supports readings
  return d.unit.scale*v+d.unit.offset

private def inBin (q : Registration) (x : ℚ) : Bool :=
  decide (q.interval.1 ≤ x ∧ x ≤ q.interval.2)

private def observed (q : Registration) (docs : String → Option Value) (supports readings : Fields) :
    Option (String × Bool) :=
  (canonicalReading q docs supports readings).map fun x => (q.channel,inBin q x)

private def readAll (docs : String → Option Value) (supports readings : Fields) :
    List Registration → Option (List (String × Bool))
  | [] => some []
  | q::qs => do
    let b ← observed q docs supports readings
    let rest ← readAll docs supports readings qs
    return b::rest

def events (qs : List Registration) (docs : String → Option Value) (supportPin : String)
    (support acquisition : Value) : Option (List (String × Bool)) := do
  let rows ← inventories qs supportPin support acquisition
  readAll docs rows.1 rows.2 qs

def hit (bits : List (String × Bool)) : Bool := bits.all Prod.snd

def question (observedHit : Bool) : Question :=
  if observedHit then .targetInside else .targetOutside

/-- Every component of the conjunction is compared in its registered
canonical chart against both inclusive endpoints of its issued interval. -/
def Reading (q : Registration) (docs : String → Option Value) (supports readings : Fields)
    (outcome : String × Bool) : Prop :=
  ∃ doc d v, docs q.source = some doc ∧ readPlannedInstrument doc = some d ∧
    displayedValue q d supports readings = some v ∧ outcome.1 = q.channel ∧
    (outcome.2 = true ↔ q.interval.1 ≤ d.unit.scale*v+d.unit.offset ∧
      d.unit.scale*v+d.unit.offset ≤ q.interval.2)

private theorem observed_sound {q docs supports readings b}
    (ok : observed q docs supports readings = some b) : Reading q docs supports readings b := by
  obtain ⟨x,computed,eq⟩ := Option.map_eq_some_iff.mp ok
  unfold canonicalReading at computed
  obtain ⟨doc,hd,more⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨d,hs,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨v,hv,hx⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj hx
  cases eq
  exact ⟨doc,d,v,hd,hs,hv,rfl,by simp [inBin]⟩

private theorem readAll_sound {docs supports readings qs bits}
    (ok : readAll docs supports readings qs = some bits) :
    List.Forall₂ (fun q b => Reading q docs supports readings b) qs bits := by
  induction qs generalizing bits with
  | nil =>
    have eq : ([] : List (String × Bool)) = bits := Option.some.inj ok
    subst bits
    exact .nil
  | cons q qs ih =>
    obtain ⟨b,hb,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,endEq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj endEq
    exact .cons (observed_sound hb) (ih ht)

structure Released (qs : List Registration) (docs : String → Option Value) (supportPin : String)
    (support acquisition : Value) (bits : List (String × Bool)) : Prop where
  originals : ∃ supports readings, inventories qs supportPin support acquisition = some (supports,readings) ∧
    List.Forall₂ (fun q b => Reading q docs supports readings b) qs bits
  inside : hit bits = true ↔ ∀ b ∈ bits, b.2 = true
  outside : hit bits = false ↔ ∃ b ∈ bits, b.2 = false

theorem events_sound {qs docs supportPin support acquisition bits}
    (checked : events qs docs supportPin support acquisition = some bits) :
    Released qs docs supportPin support acquisition bits := by
  obtain ⟨⟨supports,readings⟩,header,decoded⟩ := Option.bind_eq_some_iff.mp checked
  have included : hit bits = true ↔ ∀ b ∈ bits, b.2 = true := List.all_eq_true
  refine ⟨⟨supports,readings,header,readAll_sound decoded⟩,included,?_⟩
  constructor
  · intro outside
    apply Classical.byContradiction
    intro noMiss
    have inside := included.mpr (fun b hb => by
      cases hbv : b.2 with
      | false => exact False.elim (noMiss ⟨b,hb,hbv⟩)
      | true => rfl)
    exact Bool.noConfusion (outside.symm.trans inside)
  · rintro ⟨b,hb,hmiss⟩
    cases h : hit bits with
    | false => rfl
    | true => exact (included.mp h b hb).symm.trans hmiss

/-- The squared loss of the frozen forecast for the subsequently observed bit. -/
noncomputable def loss (observedHit : Bool) (p : ℝ) : ℝ := if observedHit then (1-p)^2 else p^2

def lossBand (observedHit : Bool) (b : Band) : Band :=
  if observedHit then ((max 0 (1-b.2))^2,(max 0 (1-b.1))^2)
  else ((max 0 b.1)^2,(max 0 b.2)^2)

def scoreView (observedHit : Bool) (v : View) : View :=
  {v with probability := v.probability.map (lossBand observedHit)}

def report (observedHit : Bool) (rs : Reports) : Reports :=
  rs.map fun (name,v) => (name,scoreView observedHit v)

theorem loss_enclosed (observedHit : Bool) (b : Band) (p : ℝ) (hp : p ∈ Icc 0 1)
    (hb : Contains b p) : Contains (lossBand observedHit b) (loss observedHit p) := by
  obtain ⟨lo,hi⟩ := hb
  have squares {x y z : ℝ} (nonnegative : 0 ≤ y) (lb : x ≤ y) (ub : y ≤ z) :
      (max 0 x)^2 ≤ y^2 ∧ y^2 ≤ (max 0 z)^2 :=
    ⟨pow_le_pow_left₀ (le_max_left _ _) (max_le nonnegative lb) 2,
     pow_le_pow_left₀ nonnegative (ub.trans (le_max_right _ _)) 2⟩
  cases observedHit
  · simpa only [lossBand,loss,Bool.false_eq_true,if_false,Contains,Rat.cast_pow,Rat.cast_max,Rat.cast_zero]
      using squares hp.1 lo hi
  · simpa only [lossBand,loss,if_true,Contains,Rat.cast_pow,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one]
      using squares (sub_nonneg.mpr hp.2) (sub_le_sub_left hi 1) (sub_le_sub_left lo 1)

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {inside outside : Rows}

structure Named (f : Family s lookup qs widths) (inside outside : Rows) (observedHit : Bool)
    (fs ts : Reports) (name : String) (p : Prior) : Prop where
  frozen : CoupledPlannedPosterior.Scenario f inside outside .forecast fs name p
  selected : CoupledPlannedPosterior.Scenario f inside outside (question observedHit) ts name p
  registered : (name,scoreView observedHit (scenario s inside outside .forecast p)) ∈ report observedHit fs
  unavailable : (scoreView observedHit (scenario s inside outside .forecast p)).probability = none ↔
    (scenario s inside outside .forecast p).probability = none
  bounded : ∀ b, (scoreView observedHit (scenario s inside outside .forecast p)).probability = some b →
    0 < (raw f p .forecast).real univ ∧ IsProbabilityMeasure (law f p .forecast) ∧
      Contains b (loss observedHit ((law f p .forecast).real (event f .forecast)))
  allPriors : ∀ b, hull (report observedHit fs) = some b →
    IsProbabilityMeasure (law f p .forecast) ∧ Contains b (loss observedHit ((law f p .forecast).real (event f .forecast)))

private theorem named_sound {f : Family s lookup qs widths} {recorded : Bool} {fs ts : Reports} {name : String} {p : Prior}
    (frozen : CoupledPlannedPosterior.Scenario f inside outside .forecast fs name p)
    (selected : CoupledPlannedPosterior.Scenario f inside outside (question recorded) ts name p) :
    Named f inside outside recorded fs ts name p := by
  let v := scenario s inside outside .forecast p
  have member : (name,scoreView recorded v) ∈ report recorded fs :=
    List.mem_map.mpr ⟨(name,v),frozen.registered,rfl⟩
  have bounded (b : Band) (published : (scoreView recorded v).probability = some b) :
      0 < (raw f p .forecast).real univ ∧ IsProbabilityMeasure (law f p .forecast) ∧
      Contains b (loss recorded ((law f p .forecast).real (event f .forecast))) := by
    obtain ⟨a,got,eq⟩ := Option.map_eq_some_iff.mp published
    have conditional := frozen.conditional
    change (scenario s inside outside .forecast p).probability = some a at got
    rw [got] at conditional
    obtain ⟨_,positive,normalized,contained⟩ := conditional
    letI := normalized
    have hp : (law f p .forecast).real (event f .forecast) ∈ Icc 0 1 :=
      ⟨measureReal_nonneg,(measureReal_mono (μ := law f p .forecast) (subset_univ _)).trans (by simp)⟩
    subst b
    exact ⟨positive,normalized,loss_enclosed recorded a _ hp contained⟩
  refine ⟨frozen,selected,member,?_,bounded,?_⟩
  · change v.probability.map (lossBand recorded) = none ↔ v.probability = none
    cases v.probability <;> simp
  · intro b issued
    let rs := (report recorded fs).map fun (k,v) => (k,v.probability)
    have present : (name,(scoreView recorded v).probability) ∈ rs :=
      List.mem_map.mpr ⟨_,member,rfl⟩
    change CoupledPosteriorPredictive.hull rs = some b at issued
    unfold CoupledPosteriorPredictive.hull at issued
    split at issued
    · rename_i all
      have existsBand := List.all_eq_true.mp all _ present
      cases hv : (scoreView recorded v).probability with
      | none => simp [hv] at existsBand
      | some a =>
        obtain ⟨_,normalized,within⟩ := bounded a hv
        exact ⟨normalized,CalibratedPosteriorStudy.hull_contains issued
          (List.mem_filterMap.mpr ⟨_,present,hv⟩) _ within⟩
    · contradiction

structure Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (inside outside : Rows) (docs : String → Option Value)
    (supportPin : String) (support acquisition : Value) (bits : List (String × Bool)) (fs ts : Reports) : Prop where
  original : Released qs docs supportPin support acquisition bits
  selectedInside : question (hit bits) = .targetInside ↔ ∀ b ∈ bits, b.2 = true
  selectedOutside : question (hit bits) = .targetOutside ↔ ∃ b ∈ bits, b.2 = false
  named : ∀ (f : Family s lookup qs widths) name p, (name,p) ∈ s.priors →
    Named f inside outside (hit bits) fs ts name p

theorem reconstructed_release {docs supportPin support acquisition bits fs ts}
    (posterior : CoupledPlannedPosterior.Sound s lookup qs widths inside outside)
    (checked : events qs docs supportPin support acquisition = some bits)
    (forecast : CoupledPlannedReports.report s inside outside .forecast = some fs)
    (selected : CoupledPlannedReports.report s inside outside (question (hit bits)) = some ts) :
    Sound s lookup qs widths inside outside docs supportPin support acquisition bits fs ts := by
  have original := events_sound checked
  have hi : question (hit bits) = .targetInside ↔ hit bits = true := by cases hit bits <;> simp [question]
  have ho : question (hit bits) = .targetOutside ↔ hit bits = false := by cases hit bits <;> simp [question]
  exact ⟨original,hi.trans original.inside,ho.trans original.outside,fun f name p hp =>
    named_sound (posterior.scenarios f .forecast name p hp fs forecast)
      (posterior.scenarios f _ name p hp ts selected)⟩

#print axioms events_sound
#print axioms loss_enclosed
#print axioms reconstructed_release

end
end SciCert.UQ.CoupledPlannedRelease
