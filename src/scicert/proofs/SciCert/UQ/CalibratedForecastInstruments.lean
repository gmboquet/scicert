import SciCert.UQ.CalibratedPredictiveMeasure

/-! Registered marginal reading probabilities on a shared calibrated cell.
The bounds depend on each measured response and its original instrument. -/
namespace SciCert.UQ.CalibratedForecastInstruments

open MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Response PreparedSensor partitionCalibration)
open CalibratedPredictiveMeasure (Cell centerBand)
open CalibratedMomentMeasure (RepresentsAE localForm form_error_ae)
open ProxyCalibration (inside)

abbrev Point := Fin 2 → ℝ

structure Instrument where
  name : String
  width : ℚ
  interval : Band
  deriving DecidableEq

def InstrumentValid (q : Instrument) : Prop := 0 < q.width ∧ q.interval.1 ≤ q.interval.2

def unitBand (b : Band) : Prop := 0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1

instance (b : Band) : Decidable (unitBand b) := by unfold unitBand; infer_instance

private def localChance (c : Cell) (q : Instrument) : Option Band := do
  let s ← c.2.find? (fun row => !row.fitted && row.name == q.name)
  let r := centerBand c.1 s
  let b := TriangularReadingPrediction.bounds q.width q.interval.1 q.interval.2 r.1 r.2
  guard (unitBand b)
  return b

def bands (c : Cell) (q : List Instrument) : Option (List (Instrument × Band)) :=
  q.mapM fun item => (localChance c item).map (fun b => (item,b))

private theorem band_sources {qs c entries} (asked : bands c qs = some entries) :
    entries.map Prod.fst = qs ∧ ∀ q b, (q,b) ∈ entries → localChance c q = some b := by
  induction qs generalizing entries with
  | nil =>
    have empty : [] = entries := Option.some.inj asked
    simp [← empty]
  | cons q rest ih =>
    unfold bands at asked
    rw [List.mapM_cons] at asked
    obtain ⟨head,first,next⟩ := Option.bind_eq_some_iff.mp asked
    obtain ⟨tail,later,finish⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨b,computed,selected⟩ := Option.map_eq_some_iff.mp first
    have result : head :: tail = entries := Option.some.inj finish
    have tagged : (q,b) = head := selected
    subst entries
    subst head
    obtain ⟨roster,source⟩ := ih later
    refine ⟨by simp only [List.map_cons,roster],?_⟩
    intro other interval member
    rcases List.mem_cons.mp member with same | used
    · cases same
      exact computed
    · exact source other interval used

private theorem guard_passed {p : Prop} [Decidable p] {v : Unit} (accepted : (guard p : Option Unit) = some v) : p := by
  by_contra invalid
  simp [guard,invalid] at accepted

noncomputable section

def chance (q : Instrument) (center : Point → ℝ) (x : Point) : ℝ :=
  TriangularReadingPrediction.probability q.width q.interval.1 q.interval.2 (center x)

theorem marginal_bounds {qs : List Instrument} {d : Region} (ps : List (PreparedSensor d)) (c : Cell)
    (member : c ∈ (partitionCalibration ps d).components) (centers : String → Point → ℝ) (target : Response)
    (verified : c.1.verified = true) (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE d (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    {entries : List (Instrument × Band)} (opened : bands c qs = some entries) :
    entries.map Prod.fst = qs ∧ (∀ entry ∈ entries, unitBand entry.2) ∧
      ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), ∀ entry ∈ entries,
        inside entry.2 (chance entry.1 (centers entry.1.name) x) := by
  obtain ⟨roster,source⟩ := band_sources opened
  have point (entry : Instrument × Band) (used : entry ∈ entries) :
      unitBand entry.2 ∧ ∀ᵐ x ∂(volume.restrict (domain c.1.rows)),
        inside entry.2 (chance entry.1 (centers entry.1.name) x) := by
    rcases entry with ⟨q,b⟩
    have hq : q ∈ qs := roster ▸ List.mem_map.mpr ⟨(q,b),used,rfl⟩
    have run := source q b used
    unfold localChance at run
    obtain ⟨sensor,found,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,check,finish⟩ := Option.bind_eq_some_iff.mp rest
    let v := centerBand c.1 sensor
    have eq : TriangularReadingPrediction.bounds q.width q.interval.1 q.interval.2 v.1 v.2 = b :=
      Option.some.inj finish
    subst b
    have chosen : localForm target (some q.name) c.2 = some (sensor.nominal,sensor.radius) := by
      simp [localForm,found]
    have error := form_error_ae d ps target (some q.name) (centers q.name) (represented q hq) c member chosen
    refine ⟨guard_passed check,?_⟩
    filter_upwards [Region.extent_ae verified sensor.nominal,error] with x nominal close
    have distance := abs_le.mp close
    apply TriangularReadingPrediction.bounds_sound (valid q hq).1 (valid q hq).2
    simp only [v,centerBand,Rat.cast_sub,Rat.cast_add]
    exact ⟨by linarith [nominal.1,distance.1],by linarith [nominal.2,distance.2]⟩
  have all : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), ∀ entry ∈ entries,
      inside entry.2 (chance entry.1 (centers entry.1.name) x) := by
    classical
    have finite : {p | p ∈ entries}.Countable := by
      simpa only [List.coe_toFinset] using entries.toFinset.finite_toSet.countable
    exact (ae_ball_iff finite).2 (fun p used => (point p used).2)
  exact ⟨roster,fun p hp => (point p hp).1,all⟩

#print axioms marginal_bounds
end
end SciCert.UQ.CalibratedForecastInstruments
