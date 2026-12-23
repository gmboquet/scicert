import SciCert.UQ.StratigraphicPredictivePosterior

/-! A released reading scores the original fitted forecast for its adopted
interval. Both the reading and the interval are interpreted in the same chart. -/
namespace SciCert.UQ.StratigraphicReadingScore

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open SciCert.Statistics.AffineMeasurementOriginals (label?)
open AffinePolygonMoments (Band)
open ProxyCalibration (inside)

structure Release where
  channel : String
  sample : String
  family : String
  collection : String
  lower : ℚ
  upper : ℚ
  observed : ℚ
  scale : ℚ
  offset : ℚ
  deriving DecidableEq

def read (request : Value) (supportPin : String) (support original : Value) : Option Release := do
  let .object q := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? q "format")
  let forecast ← object? ["channel","unit","lower","upper","noise_law"] (← field? q "future_reading")
  literal? "fresh-conditionally-independent-triangular-reading/v1" (← field? forecast "noise_law")
  let name ← label? (← field? forecast "channel")
  let held ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  guard (name ∈ held)
  let unit ← MeasureSource.unit? 256 (← field? forecast "unit")
  let lower ← rational? 256 (← field? forecast "lower")
  let upper ← rational? 256 (← field? forecast "upper")
  let acquired ← object? ["format","channel","unit","sample","family","collection"] support
  literal? "scicert-prospective-stratigraphic-reading-support/1" (← field? acquired "format")
  literal? name (← field? acquired "channel")
  let supportUnit ← MeasureSource.unit? 256 (← field? acquired "unit")
  let sample ← label? (← field? acquired "sample")
  let .string family ← field? acquired "family" | none
  let .string collection ← field? acquired "collection" | none
  guard (Measures.digestSyntax supportPin && Measures.digestSyntax family && Measures.digestSyntax collection)
  let reading ← object? ["format","support","unit","value"] original
  literal? "scicert-prospective-stratigraphic-reading/1" (← field? reading "format")
  literal? supportPin (← field? reading "support")
  let releaseUnit ← MeasureSource.unit? 256 (← field? reading "unit")
  guard (lower ≤ upper ∧ unit = supportUnit ∧ unit = releaseUnit)
  let observed ← rational? 256 (← field? reading "value")
  return ⟨name,sample,family,collection,lower,upper,observed,unit.scale,unit.offset⟩

abbrev Readings := List (String × ℚ)

private def originalChartOK (request : List (String × Value))
    (physics : List (String × Value)) (study : StratigraphicPosteriorOriginals.Reconstruction)
    (name : String) (chart : Value) : Bool :=
  let forecast := Value.object [("channel",.string name),("unit",chart),("lower",.string "0/1"),
    ("upper",.string "0/1"),("noise_law",.string "fresh-conditionally-independent-triangular-reading/v1")]
  let synthetic := Value.object (("future_reading",forecast) :: request.filter (fun e => e.1 != "future_reading"))
  study.archives.all fun a =>
    match StratigraphicPredictivePosterior.registration synthetic physics a with
    | none => false
    | some q => decide (0 < q.instrument.width)

/-- Admit only the registered acquisition roster. Every secondary chart is
checked against its original withheld instrument in every archive. -/
def readAcquisition (request : Value) (physics : List (String × Value))
    (study : StratigraphicPosteriorOriginals.Reconstruction) (supportPin : String) (support original : Value) :
    Option (Release × Readings) := do
  let .object q := request | none
  let .object supportFields := support | none
  let .string format ← field? supportFields "format" | none
  if format = "scicert-prospective-stratigraphic-reading-support/1" then
    let primary ← read request supportPin support original
    return (primary,[(primary.channel,primary.scale * primary.observed + primary.offset)])
  else
    literal? "scicert-prospective-stratigraphic-reading-support/2" (.string format)
    let baseKeys := ["format","channel","unit","sample","family","collection"]
    let desc ← object? ("additional" :: baseKeys) support
    let raw ← object? ["format","support","unit","value","additional"] original
    literal? "scicert-prospective-stratigraphic-reading/2" (← field? raw "format")
    let legacy (key : String) (fields : List (String × Value)) : Value :=
      .object (("format",.string key) :: fields.filter (fun e => e.1 != "format" && e.1 != "additional"))
    let primary ← read request supportPin (legacy "scicert-prospective-stratigraphic-reading-support/1" desc)
      (legacy "scicert-prospective-stratigraphic-reading/1" raw)
    let .object extra ← field? desc "additional" | none
    let names := extra.map Prod.fst
    guard (!names.isEmpty ∧ names.length < 64 ∧ names.Nodup ∧ primary.channel ∉ names)
    let extras ← object? names (← field? raw "additional")
    let sorted := extra.mergeSort (fun a b => a.1 ≤ b.1)
    let decoded ← sorted.mapM fun (name,metadata) => do
      let details ← object? ["unit","sample","family","collection"] metadata
      let value ← object? ["unit","value"] (← field? extras name)
      let chart ← field? details "unit"
      let expected ← MeasureSource.unit? 256 chart
      let released ← MeasureSource.unit? 256 (← field? value "unit")
      guard (expected = released ∧ originalChartOK q physics study name chart = true)
      let observed ← rational? 256 (← field? value "value")
      let sample ← label? (← field? details "sample")
      let .string family ← field? details "family" | none
      let .string collection ← field? details "collection" | none
      guard (Measures.digestSyntax family && Measures.digestSyntax collection)
      return ((name,expected.scale * observed + expected.offset),family,(collection,sample))
    guard ((primary.family :: decoded.map (fun r => r.2.1)).Nodup ∧
      ((primary.collection,primary.sample) :: decoded.map (fun r => r.2.2)).Nodup)
    return (primary,(primary.channel,primary.scale * primary.observed + primary.offset) :: decoded.map Prod.fst)

/-- The forecast's chronological phase is selected in the original request. -/
def adoptedDates (request : Value) : Option (List String) := do
  let .object q := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? q "format")
  SciCert.Statistics.StratigraphicOriginals.requestedHeldout q

def Release.hit (r : Release) : Bool :=
  decide (r.lower ≤ r.observed ∧ r.observed ≤ r.upper)

def Release.canonical (r : Release) (x : ℚ) : ℚ := r.scale * x + r.offset

theorem hit_iff_canonical (r : Release) (positive : 0 < r.scale) :
    r.hit = true ↔ r.canonical r.lower ≤ r.canonical r.observed ∧
      r.canonical r.observed ≤ r.canonical r.upper := by
  have ordered (a b : ℚ) : r.canonical a ≤ r.canonical b ↔ a ≤ b := by
    simp only [Release.canonical,add_le_add_iff_right]
    exact ⟨fun h => le_of_mul_le_mul_left h positive,fun h => mul_le_mul_of_nonneg_left h positive.le⟩
  simp only [Release.hit,decide_eq_true_eq,ordered]

abbrev Reports := List (String × Option Band)

def unitBands (rs : Reports) : Bool :=
  rs.all fun r => match r.2 with
    | none => true
    | some b => decide (0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1)

def band (hit : Bool) (p : Band) : Band :=
  if hit then ((1-p.2)^2,(1-p.1)^2) else (p.1^2,p.2^2)

def reports (hit : Bool) (rs : Reports) : Reports :=
  rs.map fun (name,p) => (name,p.map (band hit))

noncomputable def loss (hit : Bool) (p : ℝ) : ℝ :=
  (p - (if hit then 1 else 0))^2

theorem band_sound {hit : Bool} {b : Band} {p : ℝ} (nonnegative : 0 ≤ b.1) (unit : b.2 ≤ 1)
    (physical : inside b p) : inside (band hit b) (loss hit p) := by
  have nonneg : (0 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast nonnegative
  have atMost : (b.2 : ℝ) ≤ 1 := by exact_mod_cast unit
  have square {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
    simpa only [pow_two] using mul_le_mul h h hx (hx.trans h)
  cases hit
  · simpa [band,loss,inside,Rat.cast_pow] using
      And.intro (square nonneg physical.1) (square (nonneg.trans physical.1) physical.2)
  · have lo := square (sub_nonneg.mpr atMost) (sub_le_sub_left physical.2 1)
    have hi := square (sub_nonneg.mpr (physical.2.trans atMost)) (sub_le_sub_left physical.1 1)
    have same : (p-1)^2 = (1-p)^2 := by ring
    simpa [band,loss,inside,Rat.cast_pow,Rat.cast_sub,same] using And.intro lo hi

theorem report_sound {hit : Bool} {rs : Reports} {name : String} {b : Band} {p : ℝ}
    (certified : unitBands rs = true) (member : (name,some b) ∈ rs) (physical : inside b p) :
    ∃ scored, (name,some scored) ∈ reports hit rs ∧ inside scored (loss hit p) ∧
      ∀ range, StratigraphicPredictivePosterior.hull (reports hit rs) = some range → inside range (loss hit p) := by
  have checked := List.all_eq_true.mp certified (name,some b) member
  obtain ⟨nonneg,_,unit⟩ : 0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1 := of_decide_eq_true checked
  have found : (name,some (band hit b)) ∈ reports hit rs :=
    List.mem_map.mpr ⟨(name,some b),member,rfl⟩
  have bounded := band_sound (hit := hit) nonneg unit physical
  refine ⟨band hit b,found,bounded,?_⟩
  intro range shown
  unfold StratigraphicPredictivePosterior.hull at shown
  obtain ⟨bands,complete,computed⟩ := Option.bind_eq_some_iff.mp shown
  obtain ⟨inner,included,same⟩ := CalibratedPosteriorStudy.map_some_member Prod.snd
    (reports hit rs) complete found
  have eq : band hit b = inner := Option.some.inj same
  exact CalibratedPosteriorStudy.hull_contains computed included _ (eq ▸ bounded)

theorem transformed_loss_sound {hit : Bool} {probability published : Option Band} {b : Band} {p : ℝ}
    (valid : unitBands [("",probability)] = true) (scored : probability.map (band hit) = published)
    (present : probability = some b) (physical : inside b p) :
    ∃ result, published = some result ∧ inside result (loss hit p) := by
  subst probability
  have checked := List.all_eq_true.mp valid ("",some b) (by simp)
  obtain ⟨lo,_,hi⟩ : 0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1 := of_decide_eq_true checked
  exact ⟨band hit b,scored.symm,band_sound lo hi physical⟩

#print axioms hit_iff_canonical
#print axioms band_sound
#print axioms report_sound
#print axioms transformed_loss_sound
end SciCert.UQ.StratigraphicReadingScore
