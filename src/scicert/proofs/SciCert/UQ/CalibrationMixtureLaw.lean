import SciCert.UQ.CalibrationMixturePosterior
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The actual posterior distribution of the single jointly drawn calibration and
physical world. Its atoms use the original fitted likelihood for each pair. -/
namespace SciCert.UQ.CalibrationMixtureLaw

open MeasureTheory
open scoped BigOperators ENNReal
open CalibratedPosteriorMixture (WorldId Prior)
open CalibratedPosteriorBounds (weightedMass)
open CalibrationMixturePosterior (Registration Row RowBounds validRows weight trueMass calibrationMass)

noncomputable def score (p : Prior) (e : WorldId → ℝ) (k : WorldId) : ℝ :=
  (((p.lookup k).getD 0 : ℚ) : ℝ) * e k

/-- On the discrete sigma algebras every subset of the original roster is measurable. -/
def DiscreteProbability (law : PMF WorldId) : Prop :=
  letI : MeasurableSpace WorldId := ⊤
  IsProbabilityMeasure law.toMeasure

def DiscretePushforward (law : PMF WorldId) : Prop :=
  letI : MeasurableSpace String := ⊤
  letI : MeasurableSpace WorldId := ⊤
  law.toMeasure.map Prod.fst = (law.map Prod.fst).toMeasure

structure Represents (q : Registration) (rows : List Row) (p : Prior) (e : WorldId → ℝ)
    (law : PMF WorldId) : Prop where
  probability : DiscreteProbability law
  total : ∑ k ∈ q.keys.toFinset, law k = 1
  atom : ∀ r ∈ rows, law r.key = ENNReal.ofReal (((weight p r : ℝ) * e r.key) / trueMass rows p e)
  outside : ∀ k ∉ q.keys, law k = 0
  zeroPrior : ∀ k, p.lookup k = some 0 → law k = 0
  pushforward : DiscretePushforward law
  marginal : ∀ cal : String, (law.map Prod.fst) cal =
    ENNReal.ofReal (calibrationMass rows p e cal / trueMass rows p e)

def Conclusions (q : Registration) (rows : List Row) (e : WorldId → ℝ) : Prop :=
  ∀ name p, (name,p) ∈ q.priors → 0 < trueMass rows p e → ∃ law : PMF WorldId, Represents q rows p e law

private theorem sum_list {κ α : Type*} [DecidableEq κ] [AddCommMonoid α]
    (keys : List κ) (unique : keys.Nodup) (f : κ → α) :
    ∑ k ∈ keys.toFinset, f k = (keys.map f).sum := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    simp [List.toFinset_cons,Finset.sum_insert,List.mem_toFinset,fresh,ih rest]

private theorem sum_roster {α : Type*} [AddCommMonoid α] (q : Registration) (rows : List Row)
    (roster : rows.map Row.key = q.keys) (unique : (rows.map Row.key).Nodup) (f : WorldId → α) :
    ∑ k ∈ q.keys.toFinset, f k = (rows.map fun r => f r.key).sum := by
  rw [← roster,sum_list _ unique]
  simp [List.map_map,Function.comp_def]

private theorem sum_label (rows : List Row) (p : Prior) (e : WorldId → ℝ) (cal : String) :
    (rows.map fun r => if cal = r.key.1 then score p e r.key else 0).sum = calibrationMass rows p e cal := by
  change _ = ((rows.filter (fun r => r.key.1 == cal)).map (fun r => score p e r.key)).sum
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases chosen : cal = r.key.1
    · have hit : (r.key.1 == cal) = true := beq_iff_eq.mpr chosen.symm
      simp [List.filter_cons,if_pos chosen,hit,ih]
    · have miss : (r.key.1 == cal) = false := by simp [Ne.symm chosen]
      simp [List.filter_cons,if_neg chosen,miss,ih]

theorem posterior_law (q : Registration) (rows : List Row) (ok : validRows q rows = true)
    (e a b : WorldId → ℝ) (bounds : RowBounds rows e a b) : Conclusions q rows e := by
  classical
  intro name p registered positive
  obtain ⟨roster,unique,_,priors⟩ := of_decide_eq_true ok
  have weights := (priors (name,p) registered).2.2
  let keys := q.keys.toFinset
  let z := trueMass rows p e
  have nonnegative (k : WorldId) (h : k ∈ keys) : 0 ≤ score p e k := by
    have member : k ∈ rows.map Row.key := by
      rw [roster]
      exact List.mem_toFinset.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
    have w : 0 ≤ weight p r := weights r hr
    have bounded := (bounds r hr).1
    have low : (0 : ℝ) ≤ (r.evidence.1 : ℝ) := by exact_mod_cast bounded.nonnegative
    exact mul_nonneg (by exact_mod_cast w) (low.trans bounded.lower)
  have normalizer : ∑ k ∈ keys, score p e k = z := sum_roster q rows roster unique (score p e)
  let f : WorldId → ℝ≥0∞ := fun k => if k ∈ keys then ENNReal.ofReal (score p e k / z) else 0
  have retained (k : WorldId) (h : k ∈ keys) : f k = ENNReal.ofReal (score p e k / z) := if_pos h
  have outside (k : WorldId) (h : k ∉ keys) : f k = 0 := if_neg h
  have norm : ∑ k ∈ keys, f k = 1 := by
    calc
      _ = ∑ k ∈ keys, ENNReal.ofReal (score p e k / z) := Finset.sum_congr rfl retained
      _ = ENNReal.ofReal (∑ k ∈ keys, score p e k / z) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k h => div_nonneg (nonnegative k h) positive.le)).symm
      _ = 1 := by rw [← Finset.sum_div,normalizer,div_self positive.ne',ENNReal.ofReal_one]
  let law := PMF.ofFinset f keys norm outside
  refine ⟨law,?_,norm,?_,?_,?_,?_,?_⟩
  · unfold DiscreteProbability
    infer_instance
  · intro r hr
    have member : r.key ∈ q.keys := roster ▸ List.mem_map.mpr ⟨r,hr,rfl⟩
    exact retained r.key (List.mem_toFinset.mpr member)
  · intro k absent
    exact outside k (fun included => absent (List.mem_toFinset.mp included))
  · intro k zero
    by_cases member : k ∈ keys
    · change f k = 0
      rw [retained k member]
      simp [score,zero]
    · exact outside k member
  · letI : MeasurableSpace String := ⊤
    letI : MeasurableSpace WorldId := ⊤
    change law.toMeasure.map Prod.fst = (law.map Prod.fst).toMeasure
    exact PMF.toMeasure_map Prod.fst law (by intro _ _; trivial)
  · intro cal
    let fiber := keys.filter (fun k : WorldId => cal = k.1)
    have selected : ∑ k ∈ fiber, score p e k = calibrationMass rows p e cal := by
      change (∑ k ∈ keys.filter (fun k : WorldId => cal = k.1), score p e k) = _
      rw [Finset.sum_filter]
      exact (sum_roster q rows roster unique (fun k => if cal = k.1 then score p e k else 0)).trans
        (sum_label rows p e cal)
    rw [PMF.map_apply]
    calc
      _ = (∑' k : WorldId, if cal = k.1 then law k else 0) := by
        apply tsum_congr
        intro k
        by_cases same : cal = k.1 <;> simp [same]
      _ =
          ∑ k ∈ keys, if cal = k.1 then law k else 0 := by
        apply tsum_eq_sum
        intro k absent
        by_cases hit : cal = k.1
        · simpa [hit] using outside k absent
        · simp [hit]
      _ = ∑ k ∈ fiber, law k := (Finset.sum_filter _ _).symm
      _ = ∑ k ∈ fiber, ENNReal.ofReal (score p e k / z) :=
        Finset.sum_congr rfl (fun k h => retained k (Finset.mem_filter.mp h).1)
      _ = ENNReal.ofReal (∑ k ∈ fiber, score p e k / z) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k h => div_nonneg (nonnegative k (Finset.mem_filter.mp h).1) positive.le)).symm
      _ = _ := by rw [← Finset.sum_div,selected]

#print axioms posterior_law
end SciCert.UQ.CalibrationMixtureLaw
