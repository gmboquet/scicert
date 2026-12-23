import SciCert.UQ.CoupledPosteriorOriginals

/-! The planar integration domain represents the original coupled prior, with
a unit-width auxiliary coordinate when exactly one nuisance axis is registered. -/
namespace SciCert.UQ.CoupledPosteriorDomain

open SciCert.Statistics
open AffineFeasibility (Row Fits entry)
open ContinuousForwardOriginals (InBox Satisfies)
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open CoupledPosteriorOriginals (clocks)
open CoupledHistoryFlow (Probe)
open CoupledHistoryOriginals (World)
open scoped BigOperators

theorem clocks_continuous (n : Nat) : Continuous (clocks (n := n)) := by
  apply continuous_pi
  intro j
  by_cases atZero : j.val = 0
  · simpa [clocks,atZero] using (continuous_apply (0 : Fin 2) : Continuous (fun x : Fin 2 → ℝ => x 0))
  · simpa [clocks,atZero] using (continuous_apply (1 : Fin 2) : Continuous (fun x : Fin 2 → ℝ => x 1))

theorem probe_coefficients_length {n d l box start h steps}
    (p : @Probe n d l box start h steps) : p.response.coefficients.length = n := by
  simp [CoupledHistoryFlow.Probe.response,CoupledHistoryFlow.Plan.nominal,CoupledHistoryFlow.addScaled]

theorem probe_form_value {n d l box start h steps} (p : @Probe n d l box start h steps)
    (hn : n = 1 ∨ n = 2) (x : Fin 2 → ℝ) :
    (CalibratedPosteriorSensors.form p.response).realValue x =
      AffineProjection.value n p.response.base p.response.coefficients (clocks x) := by
  rcases hn with rfl | rfl
  · have absent : entry p.response.coefficients 1 = 0 := by
      simp only [entry,List.getElem?_eq_none (probe_coefficients_length p).le,Option.getD_none]
    simp [CalibratedPosteriorSensors.form,Form.realValue,AffineProjection.value,clocks,absent,Fin.sum_univ_one]
  · simp [CalibratedPosteriorSensors.form,Form.realValue,AffineProjection.value,clocks,Fin.sum_univ_two,add_assoc]

private theorem rect_iff (a b : Band) (x : Fin 2 → ℝ) :
    x ∈ domain (Region.rectangle a b).rows ↔
      x 0 ∈ Set.Icc (a.1 : ℝ) a.2 ∧ x 1 ∈ Set.Icc (b.1 : ℝ) b.2 := by
  simp [domain,Region.rectangle,Form.realValue,Set.mem_Icc] <;> grind

private theorem plane_iff {n} (hn : n = 1 ∨ n = 2) (r : Row) (x : Fin 2 → ℝ) :
    0 ≤ (CalibratedPosteriorStudy.plane n r).realValue x ↔ Satisfies (clocks x : Fin n → ℝ) r := by
  rcases hn with rfl | rfl
  · simp [CalibratedPosteriorStudy.plane,Form.realValue,Satisfies,clocks,Fin.sum_univ_one] <;>
      constructor <;> intro hyp <;> linarith
  · simp [CalibratedPosteriorStudy.plane,Form.realValue,Satisfies,clocks,Fin.sum_univ_two] <;>
      constructor <;> intro hyp <;> linarith

private theorem box_one (box : Fin 1 → Band) (x : Fin 2 → ℝ) :
    InBox box (clocks x) ↔ x 0 ∈ Set.Icc ((box 0).1 : ℝ) (box 0).2 := by
  constructor
  · intro ok
    simpa [clocks,Set.mem_Icc] using ok 0
  · intro ok j
    fin_cases j
    simpa [clocks,Set.mem_Icc] using ok

private theorem box_two (box : Fin 2 → Band) (x : Fin 2 → ℝ) :
    InBox box (clocks x) ↔ x 0 ∈ Set.Icc ((box 0).1 : ℝ) (box 0).2 ∧
      x 1 ∈ Set.Icc ((box 1).1 : ℝ) (box 1).2 := by
  constructor
  · intro ok
    exact ⟨by simpa [clocks,Set.mem_Icc] using ok 0, by simpa [clocks,Set.mem_Icc] using ok 1⟩
  · intro ok j
    fin_cases j
    · simpa [clocks,Set.mem_Icc] using ok.1
    · simpa [clocks,Set.mem_Icc] using ok.2

/-- The extra unit interval has no effect on original model membership. Each
named restriction is evaluated at the same original nuisance coordinates. -/
theorem domain_fits_iff {n} (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (x : Fin 2 → ℝ) : x ∈ domain base.rows ↔
      Fits n w.prior (clocks x) ∧ (n = 1 → x 1 ∈ Set.Icc 0 1) := by
  rw [World.prior,CalibratedHistoryOriginals.box_prior_iff]
  rcases hn with rfl | rfl
  · have recovered : (w.restrictions.map (CalibratedPosteriorStudy.plane 1)).foldl Region.clip
        (Region.rectangle (w.box 0) (0,1)) = base := by
      simpa [CalibratedPosteriorStudy.physicalDomain,List.ofFn_succ] using built
    rw [← recovered,Region.clips_iff,rect_iff,box_one]
    simp only [List.forall_mem_map,plane_iff (n := 1) (Or.inl rfl)]
    simp <;> tauto
  · have recovered : (w.restrictions.map (CalibratedPosteriorStudy.plane 2)).foldl Region.clip
        (Region.rectangle (w.box 0) (w.box 1)) = base := by
      simpa [CalibratedPosteriorStudy.physicalDomain,List.ofFn_succ] using built
    rw [← recovered,Region.clips_iff,rect_iff,box_two]
    simp [List.forall_mem_map,plane_iff (n := 2) (Or.inr rfl)]

theorem inside_box {n} (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (x : Fin 2 → ℝ) (hx : x ∈ domain base.rows) : InBox w.box (clocks x) :=
  w.in_box _ ((domain_fits_iff w hn built x).mp hx).1

#print axioms clocks_continuous
#print axioms probe_form_value
#print axioms domain_fits_iff
#print axioms inside_box
end SciCert.UQ.CoupledPosteriorDomain
