import SciCert.Statistics.Conformal

namespace SciCert.Statistics.ConformalCutoff
open SciCert.Scientific.Measures

structure Claim where
  procedure : Conformal.Claim
  values : List ℚ
  cutoff : Option ℚ
  deriving DecidableEq

def Claim.score (c : Claim) (j : Fin c.procedure.calibration) : ℚ := c.values[j.val]?.getD 0

def Valid (c : Claim) : Prop := Conformal.Valid c.procedure ∧
  c.values.length = c.procedure.calibration ∧ (∀ q ∈ c.values, 0 ≤ q) ∧
  match c.cutoff with
  | none => c.procedure.rank = c.procedure.calibration+1
  | some q => 0 ≤ q ∧ c.procedure.rank ≤ c.procedure.calibration ∧
    (Finset.univ.filter (fun j => c.score j < q)).card < c.procedure.rank ∧
    c.procedure.rank ≤ (Finset.univ.filter (fun j => c.score j ≤ q)).card
instance (c : Claim) : Decidable (Valid c) := by unfold Valid; cases c.cutoff <;> infer_instance

noncomputable def Claim.count (c : Claim) (x : ℝ) : Nat :=
  (Finset.univ.filter (fun j => (c.score j : ℝ)+c.procedure.calibrationError+c.procedure.testError < x)).card

theorem cutoff_characterization (c : Claim) (valid : Valid c) (x : ℝ) :
    (c.procedure.rank ≤ c.count x) ↔
      match c.cutoff with
      | none => False
      | some q => (q : ℝ)+c.procedure.calibrationError+c.procedure.testError < x := by
  classical
  have bound := valid.2.2.2
  cases value : c.cutoff with
  | none =>
    rw [value] at bound
    have size : c.count x ≤ c.procedure.calibration := by
      apply (Finset.card_filter_le _ _).trans
      simp
    constructor
    · intro failure
      omega
    · intro impossible
      contradiction
  | some q =>
    rw [value] at bound
    have strict : (Finset.univ.filter (fun j => (c.score j : ℝ) < (q : ℝ))).card < c.procedure.rank := by
      simpa only [Rat.cast_lt] using bound.2.2.1
    have weak : c.procedure.rank ≤ (Finset.univ.filter (fun j => (c.score j : ℝ) ≤ (q : ℝ))).card := by
      simpa only [Rat.cast_le] using bound.2.2.2
    constructor
    · intro failure
      by_contra notAbove
      have subset : (Finset.univ.filter (fun j => (c.score j : ℝ)+c.procedure.calibrationError+c.procedure.testError < x)) ⊆
          Finset.univ.filter (fun j => (c.score j : ℝ) < (q : ℝ)) := by
        intro j hj
        have h := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
      have count := Finset.card_le_card subset
      change c.count x ≤ _ at count
      omega
    · intro above
      apply weak.trans
      apply Finset.card_le_card
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩

noncomputable def Claim.vector (c : Claim) (x : ℝ) (j : Conformal.Index c.procedure) : ℝ :=
  if j.val < c.procedure.calibration then ((c.values[j.val]?.getD 0 : ℚ) : ℝ) else x

theorem vector_count (c : Claim) (x : ℝ) :
    Conformal.numericalCount (c.vector x) c.procedure.test c.procedure.calibrationError c.procedure.testError = c.count x := by
  classical
  unfold Conformal.numericalCount Claim.count
  let source := (Finset.univ.erase c.procedure.test).filter
    (fun j => c.vector x j+c.procedure.calibrationError+c.procedure.testError < c.vector x c.procedure.test)
  have small (j : Conformal.Index c.procedure) (hj : j ∈ source) : j.val < c.procedure.calibration := by
    have different := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have neq : j.val ≠ c.procedure.calibration := by
      intro same
      exact different (Fin.ext same)
    have less := j.isLt
    omega
  refine Finset.card_bij (fun j hj => (⟨j.val,small j hj⟩ : Fin c.procedure.calibration)) ?_ ?_ ?_
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa only [Claim.vector,small j hj,if_pos,Conformal.Claim.test,Fin.val_last,lt_self_iff_false,if_false,Claim.score] using h
  · intro a _ b _ same
    apply Fin.ext
    exact congrArg (fun z : Fin c.procedure.calibration => z.val) same
  · intro j hj
    refine ⟨j.castSucc,?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
      · intro same
        have := congrArg Fin.val same
        simp only [Fin.coe_castSucc,Conformal.Claim.test,Fin.val_last] at this
        exact (Nat.ne_of_lt j.isLt) this
      · have h := (Finset.mem_filter.mp hj).2
        simpa only [Claim.vector,Fin.coe_castSucc,j.isLt,if_pos,Conformal.Claim.test,Fin.val_last,
          lt_self_iff_false,if_false,Claim.score] using h
    · apply Fin.ext
      rfl

theorem vector_eq (c : Claim) (t : Conformal.Index c.procedure → ℝ)
    (record : ∀ j : Fin c.procedure.calibration, t j.castSucc = (c.score j : ℝ)) :
    c.vector (t c.procedure.test) = t := by
  funext j
  by_cases small : j.val < c.procedure.calibration
  · let index : Fin c.procedure.calibration := ⟨j.val,small⟩
    have same : index.castSucc = j := Fin.ext rfl
    have h := record index
    rw [same] at h
    simpa only [Claim.vector,small,if_pos,Claim.score,index] using h.symm
  · have same : j = c.procedure.test := by
      apply Fin.ext
      have less := j.isLt
      change j.val = c.procedure.calibration
      omega
    simp [Claim.vector,Conformal.Claim.test,same]

def Claim.ObservedRule (c : Claim) : Prop :=
  ∀ t : Conformal.Index c.procedure → ℝ,
    (∀ j : Fin c.procedure.calibration, t j.castSucc = (c.score j : ℝ)) →
    ((c.procedure.rank ≤ Conformal.numericalCount t c.procedure.test c.procedure.calibrationError c.procedure.testError) ↔
      match c.cutoff with
      | none => False
      | some q => (q : ℝ)+c.procedure.calibrationError+c.procedure.testError < t c.procedure.test)

def Claim.denotation (c : Claim) : Prop := Valid c ∧ (∀ x : ℝ,
    (c.procedure.rank ≤ Conformal.numericalCount (c.vector x) c.procedure.test
    c.procedure.calibrationError c.procedure.testError) ↔
    match c.cutoff with
    | none => False
    | some q => (q : ℝ)+c.procedure.calibrationError+c.procedure.testError < x) ∧ c.ObservedRule

theorem sound (c : Claim) (valid : Valid c) : c.denotation := by
  have characterized (x : ℝ) :
      (c.procedure.rank ≤ Conformal.numericalCount (c.vector x) c.procedure.test
        c.procedure.calibrationError c.procedure.testError) ↔
        match c.cutoff with
        | none => False
        | some q => (q : ℝ)+c.procedure.calibrationError+c.procedure.testError < x := by
    rw [vector_count]
    exact cutoff_characterization c valid x
  refine ⟨valid,characterized,?_⟩
  intro t record
  have bound := characterized (t c.procedure.test)
  rw [vector_eq c t record] at bound
  exact bound

theorem interval_characterization (c : Claim) (valid : Valid c) (q : ℚ) (finite : c.cutoff = some q)
    (center response : Value c.procedure.outputType ℝ) :
    ¬ (c.procedure.rank ≤ Conformal.numericalCount (c.vector |response.value-center.value|)
      c.procedure.test c.procedure.calibrationError c.procedure.testError) ↔
    center.value-((q : ℝ)+c.procedure.calibrationError+c.procedure.testError) ≤ response.value ∧
      response.value ≤ center.value+((q : ℝ)+c.procedure.calibrationError+c.procedure.testError) := by
  rw [(sound c valid).2.1,finite]
  simp only [not_lt,abs_le]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

#print axioms cutoff_characterization
#print axioms vector_count
#print axioms vector_eq
#print axioms sound
#print axioms interval_characterization
end SciCert.Statistics.ConformalCutoff
