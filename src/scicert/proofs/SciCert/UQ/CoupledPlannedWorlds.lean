import SciCert.UQ.CoupledBinaryDiscrimination
import SciCert.UQ.CoupledCensoredComparison
import SciCert.UQ.CoupledPlannedExperiment

namespace SciCert.UQ.CoupledPlannedWorlds

open Set MeasureTheory
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedForecastInstruments (Instrument)
open CalibratedPredictiveMeasure (Masses)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorPredictive (Registration)
open CoupledJointPrediction (instruments jointMass)
open CoupledJointPredictionLaw (Coupling)
open CoupledJointPredictionEvent (jointMeasure readingEvent)
open CoupledCensoredReports (Rows rowMasses)
open CoupledCensoredComparison (probability selectedWorlds fittedLaw)

structure View where
  firstProbability : Option Band
  secondProbability : Option Band
  firstKind : String
  secondKind : String
  separation : Option Band
  balancedAccuracy : Option Band
  kind : String
  status : String
  deriving DecidableEq

def bandKind (zero : Bool) : Option Band → String
  | none => if zero then "zero-evidence" else "unresolved"
  | some a => if a.1 = a.2 then "exact-posterior-quantities" else "outer-enclosure"

private def status (zero : Bool) (first second : Option Band) : String :=
  if zero then "zero-fit-evidence" else
    match first, second with
    | some a, some b =>
      if b.2 < a.1 then "first-higher-inside-probability"
      else if a.2 < b.1 then "second-higher-inside-probability"
      else if a.1 = a.2 ∧ b.1 = b.2 ∧ a.1 = b.1 then "equal-inside-probability"
      else "inconclusive"
    | _, _ => "unresolved-fit"

private def separationOf (a b : Option Band) : Option Band :=
  a.bind fun x => b.map (CoupledBinaryDiscrimination.separationBand x)

private def fit (r : WorldIntegrals) : Band := r.integral.masses.evidence

private def intersect (a b : Band) : Band := (max a.1 b.1,min a.2 b.2)

/-- Both enclosures concern the same fitted law. The disjoint complement
mass also determines the probability when one prospective outcome is null. -/
def insideBand (yes no base : Band) : Option Band :=
  (probability yes base).map fun q => intersect q (CalibratedPosteriorMixture.probability yes no)

private def result (yes no : Rows) (first second : WorldIntegrals) : View :=
  let a := insideBand (rowMasses yes first).evidence (rowMasses no first).evidence (fit first)
  let b := insideBand (rowMasses yes second).evidence (rowMasses no second).evidence (fit second)
  let zero := decide ((fit first).2 = 0 ∨ (fit second).2 = 0)
  let d := separationOf a b
  ⟨a,b,bandKind (decide ((fit first).2 = 0)) a,bandKind (decide ((fit second).2 = 0)) b,
    d,d.map CoupledBinaryDiscrimination.accuracyBand,bandKind zero d,status zero a b⟩

def compare (s : Reconstruction) (inside outside : Rows) (pair : String × String) : Option View :=
  (selectedWorlds s pair).map fun (a,b) => result inside outside a b

noncomputable section

variable {n : Nat} {w : World n} {held : List String} {is : List Instrument}

def insideProbability (m : ForecastModel w held) (c : Coupling is m.calibrated) : ℝ :=
  (fittedLaw m c).real (readingEvent m is true)

structure WorldSound (m : ForecastModel w held) (c : Coupling is m.calibrated)
    (base selected : Band) (band : Option Band) (kind : String) : Prop where
  fitted : MassBound base m.originalEvidence
  insideMass : MassBound selected (jointMass m c true)
  normalized : 0 < m.originalEvidence → IsProbabilityMeasure (fittedLaw m c) ∧
    insideProbability m c = jointMass m c true / m.originalEvidence
  bounded : ∀ I, band = some I → 0 < m.originalEvidence ∧ Contains I (insideProbability m c)
  unavailable : band = none ↔ base.1 ≤ 0
  zero : kind = "zero-evidence" → m.originalEvidence = 0

private theorem quotient_sound {base : Band} {yes no : Masses} {event : Band}
    {m : ForecastModel w held} {c : Coupling is m.calibrated}
    (h : CoupledPlannedExperiment.WorldBounds m c event base yes no) :
    WorldSound m c base yes.evidence (probability yes.evidence base)
      (bandKind (decide (base.2 = 0)) (probability yes.evidence base)) := by
  have selected : MassBound yes.evidence (jointMass m c true) := (h.outcome true).1
  have nonnegative : 0 ≤ jointMass m c true :=
    (show (0 : ℝ) ≤ (yes.evidence.1 : ℝ) by exact_mod_cast selected.nonnegative).trans selected.lower
  have normalized (pos : 0 < m.originalEvidence) : IsProbabilityMeasure (fittedLaw m c) ∧
      insideProbability m c = jointMass m c true / m.originalEvidence := by
    constructor
    · constructor
      rw [fittedLaw,Measure.smul_apply,smul_eq_mul,h.totalMeasure]
      exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr pos)) ENNReal.ofReal_ne_top
    · rw [insideProbability,Measure.real,fittedLaw,Measure.smul_apply,smul_eq_mul,h.totalMeasure,
        h.outcomeMeasure true,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal pos.le,
        ENNReal.toReal_ofReal nonnegative,div_eq_mul_inv,mul_comm]
  refine ⟨h.fitted,selected,normalized,?_,?_,?_⟩
  · intro I ok
    by_cases pos : 0 < base.1
    · have eq : (yes.evidence.1/base.2,min 1 (yes.evidence.2/base.1)) = I := by
        simpa [probability,pos] using ok
      have hz := h.fitted.positive_of_lower pos
      obtain ⟨hprob,ratio⟩ := normalized hz
      letI := hprob
      have cap : insideProbability m c ≤ 1 :=
        (measureReal_mono (μ := fittedLaw m c) (subset_univ _)).trans (by simp)
      refine ⟨hz,?_⟩
      rw [← eq]
      simp only [Contains,Rat.cast_div,Rat.cast_min,Rat.cast_one]
      have upper := hz.trans_le h.fitted.upper
      have lower : (0 : ℝ) < (base.1 : ℝ) := by exact_mod_cast pos
      refine ⟨?_,le_min cap ?_⟩ <;> rw [ratio]
      · exact (div_le_div_iff₀ upper hz).mpr ((mul_le_mul_of_nonneg_right selected.lower hz.le).trans
          (mul_le_mul_of_nonneg_left h.fitted.upper nonnegative))
      · exact (div_le_div_iff₀ hz lower).mpr ((mul_le_mul_of_nonneg_right selected.upper lower.le).trans
          (mul_le_mul_of_nonneg_left h.fitted.lower (nonnegative.trans selected.upper)))
    · simp [probability,pos] at ok
  · by_cases pos : 0 < base.1
    · simp [probability,pos,not_le.mpr pos]
    · simp [probability,pos,le_of_not_gt pos]
  · intro claim
    by_cases zero : base.2 = 0
    · exact h.fitted.zero_of_upper zero
    · cases reported : probability yes.evidence base with
      | none => simp [reported,bandKind,zero] at claim
      | some b =>
        by_cases point : b.1 = b.2 <;> simp [reported,bandKind,point] at claim

private theorem world_sound {base : Band} {yes no : Masses} {event : Band}
    {m : ForecastModel w held} {c : Coupling is m.calibrated}
    (h : CoupledPlannedExperiment.WorldBounds m c event base yes no) :
    WorldSound m c base yes.evidence (insideBand yes.evidence no.evidence base)
      (bandKind (decide (base.2 = 0)) (insideBand yes.evidence no.evidence base)) := by
  have original := quotient_sound h
  refine ⟨h.fitted,original.insideMass,original.normalized,?_,?_,?_⟩
  · intro I chosen
    obtain ⟨Q,computed,eq⟩ := Option.map_eq_some_iff.mp chosen
    obtain ⟨pos,hQ⟩ := original.bounded Q computed
    have positive : 0 < jointMass m c true + jointMass m c false := by rwa [← h.partition]
    have partitionBound := CalibratedPosteriorBounds.probability_encloses
      original.insideMass (show MassBound no.evidence (jointMass m c false) from (h.outcome false).1) positive
    have hP : Contains (CalibratedPosteriorMixture.probability yes.evidence no.evidence) (insideProbability m c) := by
      rw [(original.normalized pos).2,h.partition]
      exact partitionBound
    subst I
    refine ⟨pos,?_⟩
    simpa only [Contains,intersect,Rat.cast_max,Rat.cast_min] using And.intro
      (max_le hQ.1 hP.1) (le_min hQ.2 hP.2)
  · rw [← original.unavailable]
    unfold insideBand
    cases probability yes.evidence base <;> simp
  · intro claim
    by_cases zero : base.2 = 0
    · exact h.fitted.zero_of_upper zero
    · cases reported : insideBand yes.evidence no.evidence base with
      | none => simp [reported,bandKind,zero] at claim
      | some b => by_cases same : b.1 = b.2 <;> simp [reported,bandKind,same] at claim

/-- An unresolved fit carries no assertion about equality or ordering of the two laws. -/
def StatusSound (s : String) (x y p q : ℝ) : Prop :=
  (s = "first-higher-inside-probability" → 0 < x ∧ 0 < y ∧ q < p) ∧
  (s = "second-higher-inside-probability" → 0 < x ∧ 0 < y ∧ p < q) ∧
  (s = "equal-inside-probability" → 0 < x ∧ 0 < y ∧ p = q) ∧
  (s = "zero-fit-evidence" → x = 0 ∨ y = 0)

private theorem status_sound {first second : Option Band} {base other : Band} {x y p q : ℝ}
    (hx : MassBound base x) (hy : MassBound other y)
    (ha : ∀ A, first = some A → 0 < x ∧ Contains A p)
    (hb : ∀ B, second = some B → 0 < y ∧ Contains B q) :
    StatusSound (status (decide (base.2 = 0 ∨ other.2 = 0)) first second) x y p q := by
  by_cases dead : base.2 = 0 ∨ other.2 = 0
  · simpa [status,StatusSound,dead] using dead.imp hx.zero_of_upper hy.zero_of_upper
  cases a : first with
  | none => simp [status,StatusSound,dead,a]
  | some A =>
    cases b : second with
    | none => simp [status,StatusSound,dead,a,b]
    | some B =>
      obtain ⟨xp,al,au⟩ := ha A a
      obtain ⟨yp,bl,bu⟩ := hb B b
      by_cases left : B.2 < A.1
      · have order := bu.trans_lt ((show (B.2 : ℝ) < A.1 by exact_mod_cast left).trans_le al)
        simpa [StatusSound,status,dead,left] using And.intro xp (And.intro yp order)
      by_cases right : A.2 < B.1
      · have order := au.trans_lt ((show (A.2 : ℝ) < B.1 by exact_mod_cast right).trans_le bl)
        simpa [StatusSound,status,dead,left,right] using And.intro xp (And.intro yp order)
      by_cases same : A.1 = A.2 ∧ B.1 = B.2 ∧ A.1 = B.1
      · have av : p = (A.1 : ℝ) := le_antisymm (by simpa only [← same.1] using au) al
        have bv : q = (B.1 : ℝ) := le_antisymm (by simpa only [← same.2.1] using bu) bl
        have eq : p = q := av.trans ((show (A.1 : ℝ) = (B.1 : ℝ) by exact_mod_cast same.2.2).trans bv.symm)
        simp only [status,decide_eq_true_eq,if_neg dead,if_neg left,if_neg right,if_pos same]
        simpa [StatusSound] using And.intro xp (And.intro yp eq)
      · simp [StatusSound,status,dead,left,right,same]

open CoupledBinaryDiscrimination
  (balanced guessProbability accuracy separation best separationBand accuracyBand)

noncomputable def bit {Ω : Type*} (bin : Set Ω) (x : Ω) : Bool :=
  @decide (x ∈ bin) (Classical.propDecidable _)

private theorem bit_true {Ω : Type*} (bin : Set Ω) : bit bin ⁻¹' ({true} : Set Bool) = bin := by
  classical
  ext x
  simp [bit]

/-- Consequences for the reported bit of each physical experiment. The
balanced score gives each of these two fitted worlds weight one half. -/
structure BinaryExperiment {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') (A : Set Ω) (B : Set Ω') : Prop where
  totalVariation : IsGreatest (range (fun S : Set Bool =>
    |μ.real (bit A ⁻¹' S) - ν.real (bit B ⁻¹' S)|)) (separation (μ.real A) (ν.real B))
  correctness : ∀ i o : ℝ, balanced (μ.real A) (ν.real B) i o =
    ((∫ x, guessProbability A i o x ∂μ) + ∫ x, guessProbability B (1-i) (1-o) x ∂ν)/2
  optimal : ∀ i ∈ Icc (0:ℝ) 1, ∀ o ∈ Icc (0:ℝ) 1,
    balanced (μ.real A) (ν.real B) i o ≤ accuracy (μ.real A) (ν.real B)
  bestRule :
    let p := μ.real A
    let q := ν.real B
    best p q true ∈ Icc 0 1 ∧ best p q false ∈ Icc 0 1 ∧
      balanced p q (best p q true) (best p q false) = accuracy p q

private theorem experiment_sound {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} {B : Set Ω'} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    BinaryExperiment μ ν A B := by
  refine ⟨?_,CoupledBinaryDiscrimination.expected_balanced μ ν A B ha hb,
    fun i hi o ho => CoupledBinaryDiscrimination.optimal _ _ i o hi ho,
    CoupledBinaryDiscrimination.best_rule _ _⟩
  simpa only [bit_true] using CoupledBinaryDiscrimination.observable_total_variation μ ν (bit A) (bit B)
    (by simpa only [bit_true] using ha) (by simpa only [bit_true] using hb)

structure PairSound {w₁ w₂ : World n} {held : List String} {is : List Instrument}
    (v : View) (m₁ : ForecastModel w₁ held) (c₁ : Coupling is m₁.calibrated)
    (m₂ : ForecastModel w₂ held) (c₂ : Coupling is m₂.calibrated) : Prop where
  ordering : StatusSound v.status m₁.originalEvidence m₂.originalEvidence
    (insideProbability m₁ c₁) (insideProbability m₂ c₂)
  missing : v.separation = none ↔ v.firstProbability = none ∨ v.secondProbability = none
  preferredRule :
    let p := insideProbability m₁ c₁
    let q := insideProbability m₂ c₂
    (v.status = "first-higher-inside-probability" → best p q true = 1 ∧ best p q false = 0) ∧
    (v.status = "second-higher-inside-probability" → best p q true = 0 ∧ best p q false = 1)
  separationBound : ∀ D, v.separation = some D → 0 < m₁.originalEvidence ∧ 0 < m₂.originalEvidence ∧
    Contains D (separation (insideProbability m₁ c₁) (insideProbability m₂ c₂))
  accuracyBound : ∀ B, v.balancedAccuracy = some B → 0 < m₁.originalEvidence ∧ 0 < m₂.originalEvidence ∧
    Contains B (accuracy (insideProbability m₁ c₁) (insideProbability m₂ c₂))
  experiment : 0 < m₁.originalEvidence → 0 < m₂.originalEvidence →
    BinaryExperiment (fittedLaw m₁ c₁) (fittedLaw m₂ c₂) (readingEvent m₁ is true) (readingEvent m₂ is true)

private theorem pair_sound {w₁ w₂ : World n} {m₁ : ForecastModel w₁ held} {m₂ : ForecastModel w₂ held}
    {c₁ : Coupling is m₁.calibrated} {c₂ : Coupling is m₂.calibrated}
    (a b : WorldIntegrals) (yes no : Rows) (withheld : ∀ i ∈ is, i.name ∈ held)
    (first : WorldSound m₁ c₁ (fit a) (rowMasses yes a).evidence (result yes no a b).firstProbability
      (result yes no a b).firstKind)
    (second : WorldSound m₂ c₂ (fit b) (rowMasses yes b).evidence (result yes no a b).secondProbability
      (result yes no a b).secondKind) :
    PairSound (result yes no a b) m₁ c₁ m₂ c₂ := by
  let p := insideProbability m₁ c₁
  let q := insideProbability m₂ c₂
  let v := result yes no a b
  have distance (D : Band) (hd : v.separation = some D) :
      0 < m₁.originalEvidence ∧ 0 < m₂.originalEvidence ∧ Contains D (separation p q) := by
    change (v.firstProbability.bind fun x => v.secondProbability.map (separationBand x)) = some D at hd
    obtain ⟨x,ex,rest⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨y,ey,eq⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨px,hp⟩ := first.bounded x ex
    obtain ⟨py,hq⟩ := second.bounded y ey
    subst D
    exact ⟨px,py,CoupledBinaryDiscrimination.separation_enclosed x y p q hp hq⟩
  have ordered : StatusSound v.status m₁.originalEvidence m₂.originalEvidence p q :=
    status_sound first.fitted second.fitted first.bounded second.bounded
  refine ⟨ordered,?_,?_,distance,?_,?_⟩
  · change separationOf v.firstProbability v.secondProbability = none ↔
      v.firstProbability = none ∨ v.secondProbability = none
    cases v.firstProbability <;> cases v.secondProbability <;> simp [separationOf]
  · constructor
    · intro firstHigher
      have lt := (ordered.1 firstHigher).2.2
      simp [best]
      exact lt.le
    · intro secondHigher
      have lt := (ordered.2.1 secondHigher).2.2
      simp [best]
      exact lt
  · intro B hB
    change v.separation.map accuracyBand = some B at hB
    obtain ⟨D,hD,eq⟩ := Option.map_eq_some_iff.mp hB
    obtain ⟨px,py,h⟩ := distance D hD
    subst B
    exact ⟨px,py,CoupledBinaryDiscrimination.accuracy_enclosed D p q h⟩
  · intro hx hy
    letI := (first.normalized hx).1
    letI := (second.normalized hy).1
    apply experiment_sound
    · exact CoupledJointPredictionWitness.jointSet_measurable is m₁.calibrated
        (fun i hi => m₁.withheldMeasurable i.name (withheld i hi))
    · exact CoupledJointPredictionWitness.jointSet_measurable is m₂.calibrated
        (fun i hi => m₂.withheldMeasurable i.name (withheld i hi))

variable {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {yes no : Rows}

def Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (inside outside : Rows) (pair : String × String) (v : View) : Prop :=
  pair.1 ≠ pair.2 ∧ ∃ a ∈ s.worlds, ∃ b ∈ s.worlds, a.name = pair.1 ∧ b.name = pair.2 ∧
    (∀ r ∈ [a,b], ∃ w, lookup r.name r.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
      Nonempty (Coupling (instruments qs widths) m.calibrated)) ∧
    ∀ w₁, lookup a.name a.lawPin = some w₁ → ∀ (m₁ : ForecastModel w₁ s.withheld)
      (c₁ : Coupling (instruments qs widths) m₁.calibrated),
    ∀ w₂, lookup b.name b.lawPin = some w₂ → ∀ (m₂ : ForecastModel w₂ s.withheld)
      (c₂ : Coupling (instruments qs widths) m₂.calibrated),
      WorldSound m₁ c₁ (fit a) (rowMasses inside a).evidence v.firstProbability v.firstKind ∧
      WorldSound m₂ c₂ (fit b) (rowMasses inside b).evidence v.secondProbability v.secondKind ∧
      PairSound v m₁ c₁ m₂ c₂ ∧ v = result inside outside a b

theorem reconstructed_comparison {pair : String × String} {v : View}
    (experiment : CoupledPlannedExperiment.Sound s lookup qs widths yes no)
    (selected : compare s yes no pair = some v) : Sound s lookup qs widths yes no pair v := by
  obtain ⟨worlds,chosen,finalView⟩ := Option.map_eq_some_iff.mp selected
  unfold selectedWorlds at chosen
  obtain ⟨_,guarded,next⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨a,aa,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨b,bb,finish⟩ := Option.bind_eq_some_iff.mp next
  have distinct : pair.1 ≠ pair.2 := by
    intro same
    simp [guard,same] at guarded
  cases Option.some.inj finish
  cases finalView
  have ma := List.mem_of_find?_eq_some aa
  have mb := List.mem_of_find?_eq_some bb
  have ha := List.find?_some aa
  have hb := List.find?_some bb
  refine ⟨distinct,a,ma,b,mb,beq_iff_eq.mp ha,beq_iff_eq.mp hb,?_,?_⟩
  · intro r member
    have hr : r ∈ s.worlds := by
      rcases List.mem_cons.mp member with eq | rest
      · simpa [eq] using ma
      · have eq : r = b := List.mem_singleton.mp rest
        simpa [eq] using mb
    obtain ⟨w,found,m,_,coupling⟩ := experiment.canonical r hr
    exact ⟨w,found,m,coupling⟩
  · intro w₁ hw₁ m₁ c₁ w₂ hw₂ m₂ c₂
    have first := world_sound (experiment.worldBounds a ma w₁ hw₁ m₁ c₁)
    have second := world_sound (experiment.worldBounds b mb w₂ hw₂ m₂ c₂)
    exact ⟨first,second,pair_sound a b yes no experiment.selectedWithheld first second,rfl⟩

#print axioms reconstructed_comparison

end
end SciCert.UQ.CoupledPlannedWorlds
