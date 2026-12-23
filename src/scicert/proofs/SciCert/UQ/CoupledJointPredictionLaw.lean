import SciCert.UQ.CalibratedForecastInstruments
import Mathlib.Probability.Kernel.Defs

/-! A history-dependent joint noise distribution with triangular coordinate marginals.
Only the coordinates named in the finite forecast rectangle are observed. -/
namespace SciCert.UQ.CoupledJointPredictionLaw

open MeasureTheory Set
open AffinePolygonMoments (Band)
open CalibratedForecastInstruments (Instrument InstrumentValid unitBand)
open ProxyCalibration (inside)

abbrev Sample := String → ℝ

def intersectionBand (a b : Band) : Band :=
  (max 0 (a.1 + b.1 - 1), min a.2 b.2)

def frechet : List (Instrument × Band) → Band
  | [] => (1,1)
  | (_,b) :: rest =>
    let t := frechet rest
    (max 0 (b.1 + t.1 - 1), min b.2 t.2)

theorem frechet_unit (entries : List (Instrument × Band))
    (valid : ∀ p ∈ entries, unitBand p.2) : unitBand (frechet entries) := by
  induction entries with
  | nil => simp [frechet,unitBand]
  | cons p ps ih =>
    obtain ⟨a,h,b⟩ := valid p (by simp)
    obtain ⟨c,k,d⟩ := ih fun v hv => valid v (List.mem_cons_of_mem _ hv)
    change 0 ≤ max 0 (p.2.1 + (frechet ps).1 - 1) ∧
      max 0 (p.2.1 + (frechet ps).1 - 1) ≤ min p.2.2 (frechet ps).2 ∧ min p.2.2 (frechet ps).2 ≤ 1
    exact ⟨le_max_left _ _, max_le (le_min (a.trans h) (c.trans k))
      (le_min (by linarith) (by linarith)), (min_le_left _ _).trans b⟩

/-- The recursive lower endpoint is the one-sided union bound on all misses. -/
theorem frechet_lower (entries : List (Instrument × Band)) (valid : ∀ p ∈ entries, unitBand p.2) :
    (frechet entries).1 = max 0 (1 - (entries.map (fun p => 1-p.2.1)).sum) := by
  induction entries with
  | nil => norm_num [frechet]
  | cons p ps ih =>
    have h := valid p (by simp)
    have t := ih fun j hj => valid j (List.mem_cons_of_mem _ hj)
    simp only [frechet,List.map_cons,List.sum_cons,t]
    let d := (ps.map (fun q => 1-q.2.1)).sum
    change max 0 (p.2.1 + max 0 (1-d) - 1) = max 0 (1-(1-p.2.1+d))
    by_cases pos : 0 ≤ 1-d
    · rw [max_eq_right pos]
      congr 1
      ring
    · have lo : p.2.1 + 0 - 1 ≤ 0 := by linarith [h.2.1,h.2.2]
      have hi : 1-(1-p.2.1+d) ≤ 0 := by linarith [h.2.1,h.2.2]
      rw [max_eq_left (le_of_not_ge pos),max_eq_left lo,max_eq_left hi]

noncomputable section

def hit (q : Instrument) (center : String → ℝ) : Set Sample :=
  (fun e => e q.name) ⁻¹' {u | (q.interval.1 : ℝ) ≤ center q.name + u ∧ center q.name + u ≤ (q.interval.2 : ℝ)}

def rectangle (center : String → ℝ) : List Instrument → Set Sample
  | [] => univ
  | q :: qs => hit q center ∩ rectangle center qs

private theorem shifted_measurable (lo hi y : ℝ) :
    MeasurableSet {u : ℝ | lo ≤ y+u ∧ y+u ≤ hi} :=
  measurableSet_Icc.preimage (measurable_const.add measurable_id)

theorem rectangle_measurable (center : String → ℝ) (qs : List Instrument) :
    MeasurableSet (rectangle center qs) := by
  induction qs with
  | nil => exact MeasurableSet.univ
  | cons q qs ih =>
    exact ((shifted_measurable _ _ _).preimage (measurable_pi_apply q.name)).inter ih

/-- The distribution of errors may change with the fitted history. The joint
event is measurable in that history. No factorization of the law is imposed. -/
structure Coupling {Z : Type*} [MeasurableSpace Z] (qs : List Instrument) (centers : String → Z → ℝ) where
  law : Z → Measure Sample
  law_measurable : Measurable law
  normalized : ∀ z, IsProbabilityMeasure (law z)
  marginal : ∀ z q, q ∈ qs →
    Measure.map (fun e : Sample => e q.name) (law z) = TriangularReadingPrediction.noise q.width
  measured : Measurable (fun z => (law z).real (rectangle (fun k => centers k z) qs))

def Coupling.chance {Z : Type*} [MeasurableSpace Z] {qs centers} (c : Coupling (Z := Z) qs centers)
    (z : Z) : ℝ := (c.law z).real (rectangle (fun k => centers k z) qs)

def Coupling.pullback {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X] {qs centers}
    (c : Coupling (Z := Z) qs centers) (t : X → Z) (measured : Measurable t) :
    Coupling qs (fun k x => centers k (t x)) where
  law x := c.law (t x)
  law_measurable := c.law_measurable.comp measured
  normalized x := c.normalized (t x)
  marginal x := c.marginal (t x)
  measured := c.measured.comp measured

theorem Coupling.unit {Z : Type*} [MeasurableSpace Z] {qs centers} (c : Coupling (Z := Z) qs centers)
    (z : Z) : 0 ≤ c.chance z ∧ c.chance z ≤ 1 := by
  letI := c.normalized z
  exact ⟨measureReal_nonneg,(measureReal_mono (μ := c.law z) (subset_univ _)).trans (by simp)⟩

private theorem hit_probability (μ : Measure Sample) (q : Instrument) (center : String → ℝ)
    (valid : InstrumentValid q) (marginal : Measure.map (fun e : Sample => e q.name) μ =
      TriangularReadingPrediction.noise q.width) :
    μ.real (hit q center) = TriangularReadingPrediction.probability q.width q.interval.1 q.interval.2 (center q.name) := by
  have h := TriangularReadingPrediction.noise_reading_probability (by exact_mod_cast valid.1 : (0:ℝ) < q.width)
    (by exact_mod_cast valid.2 : (q.interval.1:ℝ) ≤ q.interval.2) (center q.name)
  rw [← marginal,Measure.map_apply (measurable_pi_apply q.name) (shifted_measurable _ _ _)] at h
  change (μ _).toReal = _
  rw [show μ (hit q center) = _ from h,ENNReal.toReal_ofReal
    (TriangularReadingPrediction.probability_mem_unit (by exact_mod_cast valid.1 : (0:ℝ) < q.width)
      (by exact_mod_cast valid.2 : (q.interval.1:ℝ) ≤ q.interval.2) _).1]

private theorem intersection_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : Set Ω}
    (ha : MeasurableSet a) (hb : MeasurableSet b) :
    μ.real a + μ.real b - 1 ≤ μ.real (a ∩ b) := by
  have one := measureReal_add_measureReal_compl (μ := μ) ha
  have two := measureReal_add_measureReal_compl (μ := μ) hb
  have both := measureReal_add_measureReal_compl (μ := μ) (ha.inter hb)
  rw [measureReal_univ_eq_one] at one two both
  have missing := measureReal_union_le (μ := μ) aᶜ bᶜ
  rw [Set.compl_inter] at both
  linarith

theorem intersectionBand_sound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : Set Ω} {first second : Band}
    (ha : MeasurableSet a) (hb : MeasurableSet b)
    (boundedA : inside first (μ.real a)) (boundedB : inside second (μ.real b)) :
    inside (intersectionBand first second) (μ.real (a ∩ b)) := by
  have lower := intersection_lower μ ha hb
  simp only [intersectionBand,inside,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
    Rat.cast_one,Rat.cast_sub,Rat.cast_add]
  exact ⟨max_le measureReal_nonneg ((sub_le_sub_right (add_le_add boundedA.1 boundedB.1) _).trans lower),
    le_min ((measureReal_mono (inter_subset_left : a ∩ b ⊆ a)).trans boundedA.2)
      ((measureReal_mono (inter_subset_right : a ∩ b ⊆ b)).trans boundedB.2)⟩

/-- The unit interval bounds a marginal for which no quantitative estimate is available. -/
theorem probabilityUnitBand_sound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (event : Set Ω) : inside (0,1) (μ.real event) := by
  simp only [inside, Rat.cast_zero, Rat.cast_one]
  exact ⟨measureReal_nonneg, (measureReal_mono (μ := μ) (subset_univ event)).trans (by simp)⟩

/-- Intersect a registered roster of events with a separately registered base event. -/
def intersectEvents {ι Ω : Type*} (events : ι → Set Ω) (base : Set Ω) : List ι → Set Ω
  | [] => base
  | key :: rest => events key ∩ intersectEvents events base rest

def intersectionBands {ι : Type*} (bands : ι → Band) (base : Band) : List ι → Band
  | [] => base
  | key :: rest => intersectionBand (bands key) (intersectionBands bands base rest)

private theorem intersectEvents_measurable {ι Ω : Type*} [MeasurableSpace Ω]
    (events : ι → Set Ω) (base : Set Ω) (keys : List ι) (baseMeasured : MeasurableSet base)
    (measured : ∀ k ∈ keys, MeasurableSet (events k)) : MeasurableSet (intersectEvents events base keys) := by
  induction keys with
  | nil => exact baseMeasured
  | cons key rest ih =>
    exact (measured key (by simp)).inter (ih fun k hk => measured k (List.mem_cons_of_mem _ hk))

/-- The roster bound holds for every joint probability law with the supplied marginal enclosures. -/
theorem intersectionBands_sound {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (events : ι → Set Ω) (bands : ι → Band)
    (base : Set Ω) (baseBand : Band) (keys : List ι)
    (baseMeasured : MeasurableSet base) (baseBounded : inside baseBand (μ.real base))
    (measured : ∀ k ∈ keys, MeasurableSet (events k))
    (bounded : ∀ k ∈ keys, inside (bands k) (μ.real (events k))) :
    inside (intersectionBands bands baseBand keys) (μ.real (intersectEvents events base keys)) := by
  induction keys with
  | nil => exact baseBounded
  | cons key rest ih =>
    have tailMeasured : ∀ k ∈ rest, MeasurableSet (events k) :=
      fun k hk => measured k (List.mem_cons_of_mem key hk)
    exact intersectionBand_sound μ (measured key (by simp))
      (intersectEvents_measurable events base rest baseMeasured tailMeasured) (bounded key (by simp))
      (ih tailMeasured (fun k hk => bounded k (List.mem_cons_of_mem _ hk)))

/-- Fréchet/Bonferroni bounds for the probability of the entire observed
rectangle, under every joint law with the registered marginal noise laws. -/
theorem rectangle_bounds (μ : Measure Sample) [IsProbabilityMeasure μ] (center : String → ℝ)
    (entries : List (Instrument × Band))
    (marginals : ∀ p ∈ entries, InstrumentValid p.1 ∧
      Measure.map (fun e : Sample => e p.1.name) μ = TriangularReadingPrediction.noise p.1.width)
    (covered : ∀ p ∈ entries, inside p.2 (TriangularReadingPrediction.probability
      p.1.width p.1.interval.1 p.1.interval.2 (center p.1.name))) :
    inside (frechet entries) (μ.real (rectangle center (entries.map Prod.fst))) := by
  induction entries with
  | nil => simp [frechet,rectangle,inside]
  | cons p ps ih =>
    have hm := marginals p (by simp)
    have head := covered p (by simp)
    rw [← hit_probability μ p.1 center hm.1 hm.2] at head
    have tail := ih (fun j hj => marginals j (List.mem_cons_of_mem _ hj))
      (fun j hj => covered j (List.mem_cons_of_mem _ hj))
    let a := hit p.1 center
    let b := rectangle center (ps.map Prod.fst)
    change inside (intersectionBand p.2 (frechet ps)) (μ.real (a ∩ b))
    exact intersectionBand_sound μ
      ((shifted_measurable _ _ _).preimage (measurable_pi_apply p.1.name)) (rectangle_measurable _ _) head tail

#print axioms rectangle_bounds
#print axioms intersectionBands_sound
#print axioms probabilityUnitBand_sound
end
end SciCert.UQ.CoupledJointPredictionLaw
