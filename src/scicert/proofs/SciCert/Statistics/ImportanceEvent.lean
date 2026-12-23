import SciCert.Statistics.Importance
import SciCert.Statistics.TwoStrata
import SciCert.Statistics.NumericalEvents
import SciCert.Statistics.BoundedIIDSource

namespace SciCert.Statistics.ImportanceEvent
open scoped BigOperators unitInterval
open MeasureTheory ProbabilityTheory SciCert.General

structure Claim where
  family : AffineFamily.Claim
  statistics : BoundedIIDSource.Claim
  coordinate : Nat
  split : ℚ
  proposalMass : ℚ
  threshold : ℚ
  inputs : List (List ℚ)
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

abbrev Count (c : Claim) := Fin c.statistics.count
abbrev Coefficient (c : Claim) := AffineFamily.Coefficient c.family.model
abbrev Noise (c : Claim) := UniformBox.Noise c.family.model
abbrev Output (c : Claim) := SciCert.Scientific.Measures.Value c.family.model.outputType ℝ

def Claim.mass (c : Claim) (b : Bool) : ℚ := if b then 1-c.proposalMass else c.proposalMass
def Claim.targetMass (c : Claim) (b : Bool) : ℚ := if b then 1-c.split else c.split
def Claim.ratio (c : Claim) (b : Bool) : ℚ := c.targetMass b / c.mass b
def Claim.slope (c : Claim) (k : Coefficient c) : ℚ :=
  (c.family.model.upper k-c.family.model.lower k)*c.family.coefficient k
def Claim.offset (c : Claim) : ℚ :=
  c.family.model.qoi.offset+∑ k, c.family.model.lower k*c.family.coefficient k
def Claim.noiseLower (c : Claim) (b : Bool) (k : Coefficient c) : ℚ :=
  if k.val=c.coordinate ∧ b=true then c.split else 0
def Claim.noiseUpper (c : Claim) (b : Bool) (k : Coefficient c) : ℚ :=
  if k.val=c.coordinate ∧ b=false then c.split else 1
def Claim.stratumUpper (c : Claim) (b : Bool) : ℚ :=
  c.offset+(∑ k, max (c.noiseLower b k*c.slope k) (c.noiseUpper b k*c.slope k))+c.family.qoiRadius
def Claim.supportMass (c : Claim) : ℚ :=
  ∑ b : Bool, if c.threshold ≤ c.stratumUpper b then c.targetMass b else 0

def Claim.noise (c : Claim) (i : Count c) (k : Coefficient c) : ℚ :=
  ((c.inputs[i.val]?.getD [])[k.val]?.getD 0)
def Claim.region (c : Claim) (i : Count c) : Bool :=
  if ((c.inputs[i.val]?.getD [])[c.coordinate]?.getD 0) ≤ c.split then false else true
def Claim.predicted (c : Claim) (i : Count c) : ℚ := c.offset+∑ k, c.noise i k*c.slope k
def Claim.lowValue (c : Claim) (i : Count c) : ℚ :=
  if c.threshold ≤ c.predicted i-c.family.qoiRadius then c.ratio (c.region i) else 0
def Claim.highValue (c : Claim) (i : Count c) : ℚ :=
  if c.threshold ≤ c.predicted i+c.family.qoiRadius then c.ratio (c.region i) else 0
def Claim.computedLower (c : Claim) : ℚ := max 0 ((∑ i, c.lowValue i)/(c.statistics.count : ℚ)-c.statistics.totalRadius)
def Claim.computedUpper (c : Claim) : ℚ := min c.supportMass ((∑ i, c.highValue i)/(c.statistics.count : ℚ)+c.statistics.totalRadius)
def Claim.ambiguousCount (c : Claim) : Nat :=
  (Finset.univ.filter (fun i : Count c => c.predicted i-c.family.qoiRadius < c.threshold ∧
    c.threshold ≤ c.predicted i+c.family.qoiRadius)).card

structure Valid (c : Claim) (degree : Nat) : Prop where
  family : c.family.Valid
  coordinate : c.coordinate < c.family.model.rhs.length
  split_positive : 0 < c.split
  split_small : c.split < 1
  proposal_nonnegative : 0 ≤ c.proposalMass
  proposal_small : c.proposalMass ≤ 1
  statistics : BoundedIID.Valid (c.statistics.parameters degree)
  lower_zero : c.statistics.lower = 0
  numerical_zero : c.statistics.numericalError = 0
  support : ∀ b : Bool, c.stratumUpper b < c.threshold ∨
    (0 < c.mass b ∧ c.ratio b ≤ c.statistics.upper)
  record_count : c.inputs.length = c.statistics.count
  record_shape : ∀ row ∈ c.inputs, row.length = c.family.model.rhs.length
  record_domain : ∀ i k, 0 ≤ c.noise i k ∧ c.noise i k ≤ 1
  record_support : ∀ i, 0 < c.mass (c.region i)
  lower_eq : c.lower = c.computedLower
  upper_eq : c.upper = c.computedUpper

instance (c : Claim) (degree : Nat) : Decidable (Valid c degree) :=
  decidable_of_iff (c.family.Valid ∧ c.coordinate < c.family.model.rhs.length ∧
    0 < c.split ∧ c.split < 1 ∧ 0 ≤ c.proposalMass ∧ c.proposalMass ≤ 1 ∧
    BoundedIID.Valid (c.statistics.parameters degree) ∧ c.statistics.lower = 0 ∧
    c.statistics.numericalError = 0 ∧
    (∀ b : Bool, c.stratumUpper b < c.threshold ∨ (0 < c.mass b ∧ c.ratio b ≤ c.statistics.upper)) ∧
    c.inputs.length = c.statistics.count ∧
    (∀ row ∈ c.inputs, row.length = c.family.model.rhs.length) ∧
    (∀ i k, 0 ≤ c.noise i k ∧ c.noise i k ≤ 1) ∧
    (∀ i, 0 < c.mass (c.region i)) ∧ c.lower = c.computedLower ∧ c.upper = c.computedUpper) (by
      constructor
      · rintro ⟨a,b,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩
        exact ⟨a,b,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩
      · intro v
        exact ⟨v.family,v.coordinate,v.split_positive,v.split_small,v.proposal_nonnegative,v.proposal_small,
          v.statistics,v.lower_zero,v.numerical_zero,v.support,v.record_count,v.record_shape,
          v.record_domain,v.record_support,v.lower_eq,v.upper_eq⟩)

noncomputable def Claim.partition (c : Claim) {degree : Nat} (valid : Valid c degree) :=
  TwoStrata.partition c.family.model ⟨c.coordinate,valid.coordinate⟩ (c.split : ℝ)
    (by exact_mod_cast valid.split_positive) (by exact_mod_cast valid.split_small)

def Claim.proposalWeights (c : Claim) (b : Bool) : ℝ := (c.mass b : ℝ)
noncomputable def Claim.proposal (c : Claim) {degree : Nat} (valid : Valid c degree) : Measure (Noise c) :=
  StratifiedProposal.proposal (UniformBox.noiseLaw c.family.model) (c.partition valid) c.proposalWeights

theorem proposal_nonnegative (c : Claim) {degree : Nat} (valid : Valid c degree) :
    ∀ b, 0 ≤ c.proposalWeights b := by
  intro b; cases b
  · change (0 : ℝ) ≤ (c.proposalMass : ℝ)
    exact_mod_cast valid.proposal_nonnegative
  · have : (0 : ℚ) ≤ 1-c.proposalMass := sub_nonneg.mpr valid.proposal_small
    change (0 : ℝ) ≤ ((1-c.proposalMass : ℚ) : ℝ)
    exact_mod_cast this

theorem proposal_normalized (c : Claim) : ∑ b : Bool, c.proposalWeights b = 1 := by
  simp [Claim.proposalWeights,Claim.mass]

instance (c : Claim) {degree : Nat} (valid : Valid c degree) : IsProbabilityMeasure (c.proposal valid) :=
  StratifiedProposal.proposal_probability _ _ _ (proposal_nonnegative c valid) (proposal_normalized c)

def threshold (c : Claim) : Output c := ⟨(c.threshold : ℝ)⟩
def radius (c : Claim) : NumericalEvents.Error c.family.model.outputType := ⟨(c.family.qoiRadius : ℝ)⟩
def prediction (c : Claim) {degree : Nat} (valid : Valid c degree) (u : Noise c) : Output c :=
  c.family.report (UniformBox.input c.family.model valid.family.1 u)
noncomputable def actual (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) (u : Noise c) : Output c :=
  c.family.model.output defined (UniformBox.input c.family.model valid.family.1 u)

theorem prediction_normalized (c : Claim) {degree : Nat} (valid : Valid c degree) (u : Noise c) :
    (prediction c valid u).value = (c.offset : ℝ)+∑ k, (u k : ℝ)*(c.slope k : ℝ) := by
  simp only [prediction,AffineFamily.Claim.report,UniformBox.input,ParameterBox.Box.input_val,UniformBox.box,Claim.offset,Claim.slope,
    Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem noise_in_cell (c : Claim) {degree : Nat} (valid : Valid c degree) (b : Bool) (u : Noise c)
    (inside : u ∈ (c.partition valid).cell b) (k : Coefficient c) :
    (c.noiseLower b k : ℝ) ≤ (u k : ℝ) ∧ (u k : ℝ) ≤ (c.noiseUpper b k : ℝ) := by
  by_cases same : k.val=c.coordinate
  · have index : k = ⟨c.coordinate,valid.coordinate⟩ := Fin.ext same
    cases b
    · have bound : (u ⟨c.coordinate,valid.coordinate⟩ : ℝ) ≤ (c.split : ℝ) := inside
      have lo : (c.noiseLower false k : ℝ) = 0 := by simp [Claim.noiseLower]
      have hi : (c.noiseUpper false k : ℝ) = (c.split : ℝ) := by simp [Claim.noiseUpper,same]
      rw [lo,hi]
      exact ⟨(u k).property.1,by simpa only [index] using bound⟩
    · have bound : (c.split : ℝ) < (u ⟨c.coordinate,valid.coordinate⟩ : ℝ) := inside
      have lo : (c.noiseLower true k : ℝ) = (c.split : ℝ) := by simp [Claim.noiseLower,same]
      have hi : (c.noiseUpper true k : ℝ) = 1 := by simp [Claim.noiseUpper]
      rw [lo,hi]
      exact ⟨by simpa only [index] using bound.le,(u k).property.2⟩
  · have lo : (c.noiseLower b k : ℝ) = 0 := by simp [Claim.noiseLower,same]
    have hi : (c.noiseUpper b k : ℝ) = 1 := by simp [Claim.noiseUpper,same]
    rw [lo,hi]
    exact (u k).property

theorem stratum_upper (c : Claim) {degree : Nat} (valid : Valid c degree) (b : Bool) (u : Noise c)
    (inside : u ∈ (c.partition valid).cell b) :
    (prediction c valid u).value+(radius c).value ≤ (c.stratumUpper b : ℝ) := by
  have per := fun k => (AffineFamily.mul_interval (c.noiseLower b k : ℝ) (c.noiseUpper b k : ℝ)
    (u k : ℝ) (c.slope k : ℝ) (noise_in_cell c valid b u inside k)).2
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => per k)
  rw [prediction_normalized]
  simp only [Claim.stratumUpper, Rat.cast_add,Rat.cast_sum,Rat.cast_max,Rat.cast_mul,radius]
  linarith

noncomputable def event (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) : Set (Noise c) :=
  {u | (threshold c).value ≤ (actual c valid defined u).value}
noncomputable def targetProbability (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) : ℝ :=
  (UniformBox.noiseLaw c.family.model).real (event c valid defined)

theorem measurable_actual (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) : Measurable (fun u => (actual c valid defined u).value) :=
  (UniformBox.measurable_output _ defined).comp (UniformBox.measurable_input _ valid.family.1)
theorem measurable_event (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) : MeasurableSet (event c valid defined) :=
  measurableSet_le measurable_const (measurable_actual c valid defined)

theorem model_error (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) (u : Noise c) :
    |(actual c valid defined u).value-(prediction c valid u).value| ≤ (radius c).value :=
  AffineFamily.qoi_error c.family family defined _

theorem absent_on_stratum (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) (b : Bool)
    (below : c.stratumUpper b < c.threshold) (u : Noise c) (inside : u ∈ (c.partition valid).cell b) :
    NumericalEvents.flag (threshold c) (actual c valid defined u) = 0 := by
  apply NumericalEvents.absent _ _ _ _ (model_error c valid family defined u)
  apply (stratum_upper c valid b u inside).trans_lt
  change (c.stratumUpper b : ℝ) < (c.threshold : ℝ)
  exact_mod_cast below

theorem ratio_cast (c : Claim) {degree : Nat} (valid : Valid c degree) (b : Bool) :
    (c.ratio b : ℝ) = (c.partition valid).mass b / c.proposalWeights b := by
  cases b <;> simp [Claim.ratio,Claim.targetMass,Claim.mass,Claim.partition,TwoStrata.partition,Claim.proposalWeights]

theorem event_support (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) :
    ∀ b, c.proposalWeights b = 0 → ∀ u ∈ (c.partition valid).cell b,
      NumericalEvents.flag (threshold c) (actual c valid defined u) = 0 := by
  intro b zero u inside
  change (c.mass b : ℝ) = 0 at zero
  have absent : c.mass b = 0 := by exact_mod_cast zero
  rcases valid.support b with inactive | positive
  · exact absent_on_stratum c valid family defined b inactive u inside
  · linarith [positive.1]

theorem weighted_event_range (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) (u : Noise c) :
    StratifiedProposal.weighted (c.partition valid) c.proposalWeights
      (fun u => NumericalEvents.flag (threshold c) (actual c valid defined u)) u ∈
      Set.Icc (c.statistics.lower : ℝ) (c.statistics.upper : ℝ) := by
  rw [valid.lower_zero,Rat.cast_zero]
  apply StratifiedProposal.weighted_range
  intro b u inside
  rw [← ratio_cast]
  have nonnegative : (0 : ℝ) ≤ (c.ratio b : ℝ) := by
    rw [ratio_cast c valid b]
    exact div_nonneg ((c.partition valid).positive b).le (proposal_nonnegative c valid b)
  rcases valid.support b with inactive | positive
  · rw [absent_on_stratum c valid family defined b inactive u inside,mul_zero]
    have width : (0 : ℝ) ≤ (c.statistics.upper : ℝ) := by
      have w := valid.statistics.2.1
      change c.statistics.lower < c.statistics.upper at w
      rw [valid.lower_zero] at w
      exact_mod_cast w.le
    exact ⟨le_rfl,width⟩
  · have bounded : (c.ratio b : ℝ) ≤ (c.statistics.upper : ℝ) := by exact_mod_cast positive.2
    have range := NumericalEvents.flag_range (threshold c) (actual c valid defined u)
    exact ⟨mul_nonneg nonnegative range.1,
      (mul_le_mul_of_nonneg_left range.2 nonnegative).trans (by simpa using bounded)⟩

noncomputable def lowerValue (c : Claim) {degree : Nat} (valid : Valid c degree) (u : Noise c) : ℝ :=
  StratifiedProposal.weighted (c.partition valid) c.proposalWeights
    (fun u => NumericalEvents.certain (threshold c) (prediction c valid u) (radius c)) u
noncomputable def upperValue (c : Claim) {degree : Nat} (valid : Valid c degree) (u : Noise c) : ℝ :=
  StratifiedProposal.weighted (c.partition valid) c.proposalWeights
    (fun u => NumericalEvents.possible (threshold c) (prediction c valid u) (radius c)) u

theorem weighted_event_enclosure (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) (u : Noise c) :
    lowerValue c valid u ≤ StratifiedProposal.weighted (c.partition valid) c.proposalWeights
      (fun u => NumericalEvents.flag (threshold c) (actual c valid defined u)) u ∧
    StratifiedProposal.weighted (c.partition valid) c.proposalWeights
      (fun u => NumericalEvents.flag (threshold c) (actual c valid defined u)) u ≤ upperValue c valid u := by
  have bound := fun x => NumericalEvents.enclosure (threshold c) (actual c valid defined x)
    (prediction c valid x) (radius c) (model_error c valid family defined x)
  constructor
  · exact StratifiedProposal.weighted_mono _ _ (proposal_nonnegative c valid) _ _ (fun x => (bound x).1) u
  · exact StratifiedProposal.weighted_mono _ _ (proposal_nonnegative c valid) _ _ (fun x => (bound x).2) u

theorem integral_flag (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) :
    (∫ u, NumericalEvents.flag (threshold c) (actual c valid defined u) ∂UniformBox.noiseLaw c.family.model) =
      targetProbability c valid defined := by
  classical
  have same : (fun u => NumericalEvents.flag (threshold c) (actual c valid defined u)) =
      (event c valid defined).indicator (fun _ => (1 : ℝ)) := by
    funext u; simp [NumericalEvents.flag,event,Set.indicator]
  rw [same,integral_indicator (measurable_event c valid defined),integral_const]
  simp [targetProbability]

theorem target_support_bound (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) :
    targetProbability c valid defined ≤ (c.supportMass : ℝ) := by
  classical
  let cells : Bool → Set (Noise c) := fun b =>
    if c.threshold ≤ c.stratumUpper b then (c.partition valid).cell b else ∅
  have inclusion : event c valid defined ⊆ ⋃ b, cells b := by
    intro u happened
    have covered : u ∈ ⋃ b, (c.partition valid).cell b := by rw [(c.partition valid).covers]; trivial
    obtain ⟨b,inside⟩ := Set.mem_iUnion.mp covered
    have active : c.threshold ≤ c.stratumUpper b := by
      by_contra inactive
      have absent := absent_on_stratum c valid family defined b (lt_of_not_ge inactive) u inside
      have trueFlag : NumericalEvents.flag (threshold c) (actual c valid defined u) = 1 := by
        simp [NumericalEvents.flag,event] at happened ⊢
        exact happened
      linarith
    exact Set.mem_iUnion.mpr ⟨b,by simpa [cells,active] using inside⟩
  have masses (b : Bool) : (UniformBox.noiseLaw c.family.model).real (cells b) =
      ((if c.threshold ≤ c.stratumUpper b then c.targetMass b else 0 : ℚ) : ℝ) := by
    by_cases active : c.threshold ≤ c.stratumUpper b
    · simp only [cells,if_pos active]
      rw [(c.partition valid).mass_eq b]
      cases b <;> simp [Claim.partition,TwoStrata.partition,Claim.targetMass]
    · simp [cells,active]
  exact (measureReal_mono inclusion).trans
    ((measureReal_iUnion_fintype_le cells).trans (by simp [masses,Claim.supportMass]))

noncomputable def intervalLower (c : Claim) {degree : Nat} (valid : Valid c degree) (z : Count c → Noise c) : ℝ :=
  max 0 ((∑ i, lowerValue c valid (z i))/(c.statistics.count : ℝ)-(c.statistics.totalRadius : ℝ))
noncomputable def intervalUpper (c : Claim) {degree : Nat} (valid : Valid c degree) (z : Count c → Noise c) : ℝ :=
  min (c.supportMass : ℝ) ((∑ i, upperValue c valid (z i))/(c.statistics.count : ℝ)+(c.statistics.totalRadius : ℝ))

def CanonicalCoverage (c : Claim) {degree : Nat} (valid : Valid c degree)
    (defined : c.family.model.Defined) : Prop :=
  (Importance.samples (c.proposal valid) c.statistics.count).real
    {z | ¬ (intervalLower c valid z ≤ targetProbability c valid defined ∧
      targetProbability c valid defined ≤ intervalUpper c valid z)} ≤ (c.statistics.risk : ℝ)

theorem coverage (c : Claim) {degree : Nat} (valid : Valid c degree)
    (family : c.family.denotation) (defined : c.family.model.Defined) : CanonicalCoverage c valid defined := by
  letI : IsProbabilityMeasure (StratifiedProposal.proposal (UniformBox.noiseLaw c.family.model)
      (c.partition valid) c.proposalWeights) :=
    inferInstanceAs (IsProbabilityMeasure (c.proposal valid))
  let f := fun u => NumericalEvents.flag (threshold c) (actual c valid defined u)
  have measurable : Measurable f := NumericalEvents.flag_measurable _ _ (measurable_actual c valid defined)
  have integrable : Integrable f (UniformBox.noiseLaw c.family.model) := by
    apply (integrable_const (1 : ℝ)).mono' measurable.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro u
    rw [Real.norm_eq_abs,abs_of_nonneg (NumericalEvents.flag_range _ _).1]
    exact (NumericalEvents.flag_range _ _).2
  have base := Importance.enclosed_mean (UniformBox.noiseLaw c.family.model) (c.partition valid)
    c.proposalWeights (proposal_nonnegative c valid) (proposal_normalized c)
    f (lowerValue c valid) (upperValue c valid) measurable integrable (event_support c valid family defined)
    (c.statistics.parameters degree) valid.statistics (weighted_event_range c valid family defined)
    (weighted_event_enclosure c valid family defined)
  rw [integral_flag c valid defined] at base
  apply (measureReal_mono ?_).trans base
  intro z failed covered
  apply failed
  exact ⟨max_le measureReal_nonneg covered.1,le_min (target_support_bound c valid family defined) covered.2⟩

def RecordBinding (c : Claim) (z : Count c → Noise c) : Prop :=
  ∀ i k, (z i k : ℝ) = (c.noise i k : ℝ)

def recorded (c : Claim) {degree : Nat} (valid : Valid c degree) : Count c → Noise c :=
  fun i k => ⟨(c.noise i k : ℝ),by
    constructor
    · exact_mod_cast (valid.record_domain i k).1
    · exact_mod_cast (valid.record_domain i k).2⟩

theorem recorded_binding (c : Claim) {degree : Nat} (valid : Valid c degree) :
    RecordBinding c (recorded c valid) := by intro i k; rfl

theorem record_prediction (c : Claim) {degree : Nat} (valid : Valid c degree)
    (z : Count c → Noise c) (bound : RecordBinding c z) (i : Count c) :
    (prediction c valid (z i)).value = (c.predicted i : ℝ) := by
  rw [prediction_normalized]
  change ∀ i k, (z i k : ℝ) = (c.noise i k : ℝ) at bound
  simp [Claim.predicted,bound]

theorem record_cell (c : Claim) {degree : Nat} (valid : Valid c degree)
    (z : Count c → Noise c) (bound : RecordBinding c z) (i : Count c) :
    z i ∈ (c.partition valid).cell (c.region i) := by
  let k : Coefficient c := ⟨c.coordinate,valid.coordinate⟩
  have same := bound i k
  by_cases first : c.noise i k ≤ c.split
  · have region : c.region i = false := by simpa [Claim.region,Claim.noise,k] using first
    rw [region]
    change (z i k : ℝ) ≤ (c.split : ℝ)
    rw [same]
    exact_mod_cast first
  · have region : c.region i = true := by simp [Claim.region,Claim.noise,k] at first ⊢; exact first
    rw [region]
    change (c.split : ℝ) < (z i k : ℝ)
    rw [same]
    exact_mod_cast lt_of_not_ge first

theorem record_values (c : Claim) {degree : Nat} (valid : Valid c degree)
    (z : Count c → Noise c) (bound : RecordBinding c z) (i : Count c) :
    lowerValue c valid (z i) = (c.lowValue i : ℝ) ∧
    upperValue c valid (z i) = (c.highValue i : ℝ) := by
  have inCell := record_cell c valid z bound i
  constructor
  · rw [lowerValue,StratifiedProposal.weighted_on _ _ _ _ _ inCell,← ratio_cast c valid (c.region i)]
    by_cases yes : c.threshold ≤ c.predicted i-c.family.qoiRadius <;>
      simp [NumericalEvents.certain,threshold,radius,record_prediction c valid z bound i,
        Claim.lowValue,← Rat.cast_sub,Rat.cast_le,yes]
  · rw [upperValue,StratifiedProposal.weighted_on _ _ _ _ _ inCell,← ratio_cast c valid (c.region i)]
    by_cases yes : c.threshold ≤ c.predicted i+c.family.qoiRadius <;>
      simp [NumericalEvents.possible,threshold,radius,record_prediction c valid z bound i,
        Claim.highValue,← Rat.cast_add,Rat.cast_le,yes]

theorem record_interval (c : Claim) {degree : Nat} (valid : Valid c degree)
    (z : Count c → Noise c) (bound : RecordBinding c z) :
    intervalLower c valid z = (c.lower : ℝ) ∧ intervalUpper c valid z = (c.upper : ℝ) := by
  rw [valid.lower_eq,valid.upper_eq]
  constructor
  · simp [intervalLower,Claim.computedLower,fun i => (record_values c valid z bound i).1]
  · simp [intervalUpper,Claim.computedUpper,fun i => (record_values c valid z bound i).2]

def Claim.denotation (c : Claim) : Prop := c.family.denotation ∧
  ∃ (degree : Nat) (valid : Valid c degree) (defined : c.family.model.Defined),
    CanonicalCoverage c valid defined ∧
    (∀ z, RecordBinding c z → intervalLower c valid z = (c.lower : ℝ) ∧ intervalUpper c valid z = (c.upper : ℝ)) ∧
    Nonempty {z : Count c → Noise c // RecordBinding c z}

theorem compose (c : Claim) (degree : Nat) (valid : Valid c degree) (family : c.family.denotation) :
    c.denotation :=
  ⟨family,degree,valid,family.2.1,coverage c valid family family.2.1,record_interval c valid,
    ⟨⟨recorded c valid,recorded_binding c valid⟩⟩⟩

#print axioms proposal_nonnegative
#print axioms proposal_normalized
#print axioms prediction_normalized
#print axioms noise_in_cell
#print axioms stratum_upper
#print axioms measurable_actual
#print axioms measurable_event
#print axioms model_error
#print axioms absent_on_stratum
#print axioms ratio_cast
#print axioms event_support
#print axioms weighted_event_range
#print axioms weighted_event_enclosure
#print axioms integral_flag
#print axioms target_support_bound
#print axioms coverage
#print axioms recorded_binding
#print axioms record_prediction
#print axioms record_cell
#print axioms record_values
#print axioms record_interval
#print axioms compose

end SciCert.Statistics.ImportanceEvent
