import SciCert.UQ.StratigraphicReadingUpdate

/-! A held-out outcome is compared under two original alternatives after
dividing by each alternative's own fitted likelihood mass. -/
namespace SciCert.UQ.StratigraphicEvidenceComparison

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.AffineMeasurementOriginals (label?)
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound)
open StratigraphicPosteriorOriginals (Reconstruction WorldId)
open StratigraphicPosteriorReports (Rows)
open StratigraphicJointMeasure (SignalFamily values)

structure Registration where
  first : WorldId
  second : WorldId
  minimum : ℚ
  deriving DecidableEq

private def alternative (value : Value) : Option WorldId := do
  let q ← object? ["archive","world"] value
  return (← label? (← field? q "archive"), ← label? (← field? q "world"))

def read (request : Value) : Option Registration := do
  let .object fields := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? fields "format")
  let q ← object? ["alternatives","minimum_factor"] (← field? fields "history_evidence_comparison")
  let [first,second] ← array? alternative (← field? q "alternatives") | none
  let minimum ← rational? 96 (← field? q "minimum_factor")
  guard (first ≠ second ∧ 1 ≤ minimum)
  return ⟨first,second,minimum⟩

def registered (s : Reconstruction) (q : Registration) : Bool :=
  decide (q.first ∈ s.worldIds ∧ q.second ∈ s.worldIds ∧ 1 ≤ q.minimum)

structure Evidence where
  before : Band
  after : Band
  deriving DecidableEq

def ratio (probability : Bool) (num den : Band) : Option Band :=
  if 0 < den.1 then
    let upper := num.2 / den.1
    some (num.1 / den.2, if probability then min 1 upper else upper)
  else none

inductive Outcome where
  | baselineZero | baselineUnresolved | bothZero | firstFavored | secondFavored | withinFactor | unresolved
  deriving DecidableEq

def verdict (minimum : ℚ) (firstFit secondFit : Band) (first second : Option Band) : Outcome :=
  if firstFit.2 = 0 ∨ secondFit.2 = 0 then .baselineZero
  else match first,second with
    | some a,some b =>
      if a.2 = 0 ∧ b.2 = 0 then .bothZero
      else if minimum*b.2 < a.1 then .firstFavored
      else if minimum*a.2 < b.1 then .secondFavored
      else if a.2 ≤ minimum*b.1 ∧ b.2 ≤ minimum*a.1 then .withinFactor
      else .unresolved
    | _,_ => .baselineUnresolved

structure Report where
  first : Evidence
  second : Evidence
  firstPrediction : Option Band
  secondPrediction : Option Band
  factor : Option Band
  outcome : Outcome
  deriving DecidableEq

def calculate (probability : Bool) (q : Registration) (a b : Evidence) : Report :=
  let first := ratio probability a.after a.before
  let second := ratio probability b.after b.before
  let factor := first.bind fun x => second.bind fun y => ratio false x y
  ⟨a,b,first,second,factor,verdict q.minimum a.before b.before first second⟩

private def select (before after : Rows) (id : WorldId) : Option Evidence := do
  let old ← before.lookup id
  let new ← after.lookup id
  return ⟨old.masses.evidence,new.masses.evidence⟩

def report (probability : Bool) (q : Registration) (before after : Rows) : Option Report := do
  let first ← select before after q.first
  let second ← select before after q.second
  return calculate probability q first second

def dateReplay (s : Reconstruction) (q : Registration) : Option Report := do
  let fit ← s.phaseIntegrals false
  let updated ← s.phaseIntegrals true
  report true q fit updated

def readingReplay (s : Reconstruction) (q : Registration) (phase : Bool)
    (rows : List StratigraphicReadingUpdate.Replay) : Option Report := do
  let fit ← s.phaseIntegrals phase
  report false q fit (StratigraphicReadingUpdate.rowsOf rows)

noncomputable section

def RatioBound (reported : Option Band) (num den : ℝ) : Prop :=
  ∀ band, reported = some band → 0 < den ∧ MassBound band (num / den)

theorem ratio_sound {probability : Bool} {n d : Band} {a b : ℝ}
    (num : MassBound n a) (den : MassBound d b) (unit : probability = true → a ≤ b) :
    RatioBound (ratio probability n d) a b := by
  intro band published
  by_cases positive : 0 < d.1
  · have shape : (n.1 / d.2, if probability then min 1 (n.2 / d.1) else n.2 / d.1) = band := by
      simpa [ratio,positive] using published
    subst band
    have dl : (0 : ℝ) < (d.1 : ℝ) := by exact_mod_cast positive
    have db := dl.trans_le den.lower
    have du := db.trans_le den.upper
    have nl : (0 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast num.nonnegative
    have na := nl.trans num.lower
    have nu := na.trans num.upper
    refine ⟨db,⟨div_nonneg num.nonnegative (by exact_mod_cast du.le),?_,?_⟩⟩
    · rw [Rat.cast_div]
      apply (div_le_div_iff₀ du db).mpr
      exact (mul_le_mul_of_nonneg_right num.lower db.le).trans (mul_le_mul_of_nonneg_left den.upper na)
    · have high : a / b ≤ (n.2 : ℝ) / (d.1 : ℝ) := by
        apply (div_le_div_iff₀ db dl).mpr
        exact (mul_le_mul_of_nonneg_right num.upper dl.le).trans (mul_le_mul_of_nonneg_left den.lower nu)
      by_cases capped : probability = true
      · have atMost : a / b ≤ 1 := (div_le_iff₀ db).mpr (by simpa using unit capped)
        simpa [capped,Rat.cast_min,Rat.cast_div] using le_min atMost high
      · simpa [capped,Rat.cast_div] using high
  · simp [ratio,positive] at published

def Meaning (minimum : ℚ) (outcome : Outcome) (fit₁ fit₂ new₁ new₂ : ℝ) : Prop :=
  match outcome with
  | .baselineZero => fit₁ = 0 ∨ fit₂ = 0
  | .baselineUnresolved | .unresolved => True
  | .bothZero => 0 < fit₁ ∧ 0 < fit₂ ∧ new₁ / fit₁ = 0 ∧ new₂ / fit₂ = 0
  | .firstFavored => 0 < fit₁ ∧ 0 < fit₂ ∧ (minimum : ℝ) * (new₂ / fit₂) < new₁ / fit₁
  | .secondFavored => 0 < fit₁ ∧ 0 < fit₂ ∧ (minimum : ℝ) * (new₁ / fit₁) < new₂ / fit₂
  | .withinFactor => 0 < fit₁ ∧ 0 < fit₂ ∧
      new₁ / fit₁ ≤ (minimum : ℝ) * (new₂ / fit₂) ∧ new₂ / fit₂ ≤ (minimum : ℝ) * (new₁ / fit₁)

private theorem dominates {a b : Band} {x y : ℝ} {minimum : ℚ}
    (lower : MassBound a x) (upper : MassBound b y) (nonnegative : 0 ≤ minimum)
    (strict : minimum * b.2 < a.1) : (minimum : ℝ) * y < x := by
  have sign : (0 : ℝ) ≤ minimum := by exact_mod_cast nonnegative
  have margin : (minimum : ℝ) * (b.2 : ℝ) < (a.1 : ℝ) := by exact_mod_cast strict
  exact (mul_le_mul_of_nonneg_left upper.upper sign).trans_lt (margin.trans_le lower.lower)

private theorem within {a b : Band} {x y : ℝ} {minimum : ℚ}
    (upper : MassBound a x) (lower : MassBound b y) (nonnegative : 0 ≤ minimum)
    (allowed : a.2 ≤ minimum * b.1) : x ≤ (minimum : ℝ) * y := by
  have sign : (0 : ℝ) ≤ minimum := by exact_mod_cast nonnegative
  have limit : (a.2 : ℝ) ≤ (minimum : ℝ) * (b.1 : ℝ) := by exact_mod_cast allowed
  exact upper.upper.trans (limit.trans (mul_le_mul_of_nonneg_left lower.lower sign))

private theorem verdict_sound {minimum : ℚ} {old₁ old₂ : Band} {first second : Option Band}
    {fit₁ fit₂ new₁ new₂ : ℝ} (threshold : 1 ≤ minimum)
    (before₁ : MassBound old₁ fit₁) (before₂ : MassBound old₂ fit₂)
    (predicted₁ : RatioBound first new₁ fit₁) (predicted₂ : RatioBound second new₂ fit₂) :
    Meaning minimum (verdict minimum old₁ old₂ first second) fit₁ fit₂ new₁ new₂ := by
  by_cases zero : old₁.2 = 0 ∨ old₂.2 = 0
  · simpa only [verdict,if_pos zero,Meaning] using
      zero.elim (fun z => Or.inl (before₁.zero_of_upper z)) (fun z => Or.inr (before₂.zero_of_upper z))
  cases first with
  | none => simp [verdict,zero,Meaning]
  | some a =>
    cases second with
    | none => simp [verdict,zero,Meaning]
    | some b =>
      obtain ⟨p₁,h₁⟩ := predicted₁ a rfl
      obtain ⟨p₂,h₂⟩ := predicted₂ b rfl
      have nonneg : 0 ≤ minimum := (by norm_num : (0 : ℚ) ≤ 1).trans threshold
      by_cases both : a.2 = 0 ∧ b.2 = 0
      · simpa [verdict,zero,both,Meaning] using
          And.intro p₁ (And.intro p₂ (And.intro (h₁.zero_of_upper both.1) (h₂.zero_of_upper both.2)))
      by_cases firstWins : minimum*b.2 < a.1
      · simpa [verdict,zero,both,firstWins,Meaning] using
          And.intro p₁ (And.intro p₂ (dominates h₁ h₂ nonneg firstWins))
      by_cases secondWins : minimum*a.2 < b.1
      · simpa [verdict,zero,both,firstWins,secondWins,Meaning] using
          And.intro p₁ (And.intro p₂ (dominates h₂ h₁ nonneg secondWins))
      by_cases comparable : a.2 ≤ minimum*b.1 ∧ b.2 ≤ minimum*a.1
      · simpa [verdict,zero,both,firstWins,secondWins,comparable,Meaning] using
          And.intro p₁ (And.intro p₂ (And.intro (within h₁ h₂ nonneg comparable.1) (within h₂ h₁ nonneg comparable.2)))
      · simp [verdict,zero,both,firstWins,secondWins,comparable,Meaning]

def Sound (q : Registration) (r : Report) (fit updated : WorldId → ℝ) : Prop :=
  MassBound r.first.before (fit q.first) ∧ MassBound r.first.after (updated q.first) ∧
  MassBound r.second.before (fit q.second) ∧ MassBound r.second.after (updated q.second) ∧
  RatioBound r.firstPrediction (updated q.first) (fit q.first) ∧
  RatioBound r.secondPrediction (updated q.second) (fit q.second) ∧
  RatioBound r.factor (updated q.first / fit q.first) (updated q.second / fit q.second) ∧
  Meaning q.minimum r.outcome (fit q.first) (fit q.second) (updated q.first) (updated q.second)

private theorem selected_mass {before after : Rows} {id : WorldId} {e : Evidence}
    (opened : select before after id = some e) (fit updated : WorldId → ℝ)
    (bf : ∀ row ∈ before, MassBound row.2.masses.evidence (fit row.1))
    (bu : ∀ row ∈ after, MassBound row.2.masses.evidence (updated row.1)) :
    MassBound e.before (fit id) ∧ MassBound e.after (updated id) := by
  obtain ⟨f,foundF,next⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨u,foundU,published⟩ := Option.bind_eq_some_iff.mp next
  have exactEvidence : (⟨f.masses.evidence,u.masses.evidence⟩ : Evidence) = e := Option.some.inj published
  subst e
  have member {rows : Rows} {v} (known : rows.lookup id = some v) : (id,v) ∈ rows := by
    obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp known
    simp
  exact ⟨bf _ (member foundF),bu _ (member foundU)⟩

theorem report_sound {probability : Bool} {q : Registration} {before after : Rows} {r : Report}
    (published : report probability q before after = some r) (threshold : 1 ≤ q.minimum)
    (fit updated : WorldId → ℝ)
    (bf : ∀ row ∈ before, MassBound row.2.masses.evidence (fit row.1))
    (bu : ∀ row ∈ after, MassBound row.2.masses.evidence (updated row.1))
    (unit : probability = true → updated q.first ≤ fit q.first ∧ updated q.second ≤ fit q.second) :
    Sound q r fit updated := by
  obtain ⟨a,first,next⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨b,second,result⟩ := Option.bind_eq_some_iff.mp next
  have shape : calculate probability q a b = r := Option.some.inj result
  subst r
  obtain ⟨f₁,u₁⟩ := selected_mass first fit updated bf bu
  obtain ⟨f₂,u₂⟩ := selected_mass second fit updated bf bu
  have firstPrediction := ratio_sound u₁ f₁ (fun h => (unit h).1)
  have secondPrediction := ratio_sound u₂ f₂ (fun h => (unit h).2)
  refine ⟨f₁,u₁,f₂,u₂,firstPrediction,secondPrediction,?_,verdict_sound threshold f₁ f₂ firstPrediction secondPrediction⟩
  intro band factor
  obtain ⟨v₁,r₁,step⟩ := Option.bind_eq_some_iff.mp factor
  obtain ⟨v₂,r₂,division⟩ := Option.bind_eq_some_iff.mp step
  exact ratio_sound (probability := false) (firstPrediction v₁ r₁).2 (secondPrediction v₂ r₂).2
    (fun impossible => Bool.noConfusion impossible) band division

def DateSound (s : Reconstruction) (q : Registration) (r : Report) : Prop :=
  ∀ signals : SignalFamily s, Sound q r (fun id => (values s signals false id).evidence)
    (fun id => (values s signals true id).evidence)

theorem date_sound {s : Reconstruction} {q : Registration} {r : Report}
    (published : dateReplay s q = some r) (inRoster : registered s q = true)
    (checked : (s.phaseIntegrals false).map (StratigraphicWorldWeights.phaseChecks s) = some true)
    (withheld : StratigraphicJointMeasure.available s true = true)
    (updatedSigns : (s.phaseIntegrals true).map StratigraphicDateMeasure.nonnegativeEvidence = some true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true) : DateSound s q r := by
  intro signals
  obtain ⟨fit,base,next⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨updated,followup,computed⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨first,second,threshold⟩ : q.first ∈ s.worldIds ∧ q.second ∈ s.worldIds ∧ 1 ≤ q.minimum :=
    of_decide_eq_true inRoster
  have fitChecked : StratigraphicWorldWeights.phaseChecks s fit = true := by
    simpa [base] using checked
  have fitSigns := (Bool.and_eq_true_iff.mp fitChecked).1
  have signs : StratigraphicDateMeasure.nonnegativeEvidence updated = true := by
    simpa [followup] using updatedSigns
  have unique := StratigraphicJointMeasure.distinct_world_ids s false base fitChecked
  have actual := StratigraphicJointMeasure.physical_dates s signals unique withheld
  have subset := StratigraphicDateMeasure.physical_date_mass_le s source geometry separation _ _ actual
  exact report_sound computed threshold _ _
    (StratigraphicDateMeasure.physical_date_phase_bounds s false fit base source geometry separation fitSigns _ _ actual)
    (StratigraphicDateMeasure.physical_date_phase_bounds s true updated followup source geometry separation signs _ _ actual)
    (fun _ => ⟨subset q.first first,subset q.second second⟩)

def ReadingSound (s : Reconstruction) (q : Registration) (phase : Bool)
    (release : StratigraphicReadingScore.Readings) (rows : List StratigraphicReadingUpdate.Replay) (r : Report) : Prop :=
  ∃ originals : ∀ row ∈ rows, row.Original s release phase,
    ∀ signals : SignalFamily s, ∀ event other,
      StratigraphicReadingUpdate.Physical release originals signals event other →
      Sound q r (fun id => (values s signals phase id).evidence) (fun id => event id + other id)

theorem reading_sound {s : Reconstruction} {q : Registration} {phase release rows r}
    (opened : StratigraphicReadingUpdate.replay s release phase = some rows)
    (published : readingReplay s q phase rows = some r) (inRoster : registered s q = true)
    (fitChecked : (s.phaseIntegrals phase).map (StratigraphicWorldWeights.phaseChecks s) = some true)
    (available : StratigraphicJointMeasure.available s phase = true)
    (checked : StratigraphicReadingUpdate.checks s release rows = true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true) : ReadingSound s q phase release rows r := by
  obtain ⟨fit,base,computed⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨_,_,threshold⟩ : q.first ∈ s.worldIds ∧ q.second ∈ s.worldIds ∧ 1 ≤ q.minimum :=
    of_decide_eq_true inRoster
  have baseOK : StratigraphicWorldWeights.phaseChecks s fit = true := by simpa [base] using fitChecked
  have signs := (Bool.and_eq_true_iff.mp baseOK).1
  have unique := StratigraphicJointMeasure.distinct_world_ids s phase base baseOK
  let originals : ∀ row ∈ rows, row.Original s release phase := fun _ used =>
    StratigraphicReadingUpdate.original opened used
  refine ⟨originals,?_⟩
  intro signals event other actual
  have originalEvidence := StratigraphicJointMeasure.physical_evidence s phase signals unique available source
  have bounded := StratigraphicWorldWeights.physical_evidence_bounds s phase source geometry separation
    fit base signs _ originalEvidence
  have after := StratigraphicReadingUpdate.physical_bounds originals checked source geometry separation
    signals event other actual
  exact report_sound computed threshold _ _ bounded (fun row used => (after row used).evidence)
    (fun impossible => Bool.noConfusion impossible)

#print axioms ratio_sound
#print axioms report_sound
#print axioms date_sound
#print axioms reading_sound
end
end SciCert.UQ.StratigraphicEvidenceComparison
