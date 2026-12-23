import SciCert.UQ.CoupledChronologyComponentMeasure

/-! Marginalizing the registered component draw gives the same joint measure
on original worlds and nuisance coordinates, before and after conditioning. -/
namespace SciCert.UQ.CoupledChronologyComponentMarginal

open MeasureTheory Set
open scoped BigOperators ENNReal
open CoupledHistoryOriginals (World)
open CoupledPosteriorPhysicalOrder (Clock)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Rows weight)
open CoupledChronologyPosteriorLaw (Family Point)
open CoupledChronologyComponentMeasure (Slot State Item componentWeight slotPrior slotComponent)
open LikelihoodMixtureMeasure (joint posterior)

def forget {n : Nat} {rows : Rows} (z : State n rows) : CoupledChronologyPosteriorLaw.State n rows :=
  (z.1.1,z.2)

theorem forget_measurable (n : Nat) (rows : Rows) : Measurable (forget (n := n) (rows := rows)) :=
  ((measurable_of_finite (fun j : Slot rows => j.1)).comp measurable_fst).prodMk measurable_snd

noncomputable section

variable {n : Nat} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}

private theorem density_roster (w : World n) (a b : Clock) (v : Item → CoupledChronologyPrior.Row)
    (xs : List Item) (density : Point n → ℝ≥0∞) :
    (xs.map (fun k => (CoupledChronologyPrior.partMeasure w a b (v k)).withDensity density)).sum =
      (CoupledChronologyPrior.priorMeasure w a b (xs.map v)).withDensity density := by
  induction xs with
  | nil => simp [CoupledChronologyPrior.priorMeasure]
  | cons k tail ih =>
    simp only [List.map_cons,List.sum_cons,CoupledChronologyPrior.priorMeasure,withDensity_add_measure,ih]

private theorem world_density (f : Family q lookup rows) (i : Fin rows.length) (density : Point n → ℝ≥0∞) :
    (∑ j : Fin (rows.get i).2.components.length, (slotPrior f ⟨i,j⟩).withDensity density) =
      (f i).prior.withDensity density := by
  let r := rows.get i
  let part := fun k : Item => (componentWeight q r k,k.2)
  let g := fun k : Item =>
    (CoupledChronologyPrior.partMeasure (f i).world (f i).first (f i).second (part k)).withDensity density
  have all : (r.2.components.map g).sum = ∑ j : Fin r.2.components.length, g (r.2.components.get j) :=
    ((congrArg List.sum (List.ofFn_getElem_eq_map r.2.components g)).symm).trans (Fin.sum_ofFn _)
  exact all.symm.trans (density_roster (f i).world (f i).first (f i).second part r.2.components density)

private def tag {I : Type*} (i : I) (z : Point n) := (i,z)

private theorem tag_measurable {I : Type*} [MeasurableSpace I] (i : I) : Measurable (tag (n := n) i) :=
  measurable_const.prodMk measurable_id

theorem forget_joint (f : Family q lookup rows) (p : CalibratedPosteriorMixture.Prior) :
    Measure.map forget (joint (slotComponent f p)) = CoupledChronologyPosteriorLaw.unnormalized f p := by
  classical
  let a := fun i : Fin rows.length => ENNReal.ofReal (weight p (rows.get i) : ℝ)
  let d := fun (i : Fin rows.length) (z : Point n) => ENNReal.ofReal (CoupledPosteriorMeasure.physicalLikelihood (f i).model z)
  let μ := fun j : Slot rows => (slotPrior f j).withDensity (d j.1)
  let ν := fun i : Fin rows.length => (f i).prior.withDensity (d i)
  have hf := forget_measurable n rows
  have push (j : Slot rows) :
      Measure.mapₗ forget (a j.1 • Measure.map (tag j) (μ j)) =
        a j.1 • Measure.map (tag j.1) (μ j) := by
    rw [Measure.mapₗ_apply_of_measurable hf,Measure.map_smul,Measure.map_map hf (tag_measurable j)]
    rfl
  change Measure.map forget (∑ j : Slot rows, a j.1 • Measure.map (tag j) (μ j)) =
    ∑ i : Fin rows.length, a i • Measure.map (tag i) (ν i)
  rw [← Measure.mapₗ_apply_of_measurable hf,map_sum]
  simp only [push,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin (rows.get i).2.components.length, a i • Measure.map (tag i) (μ ⟨i,j⟩)) =
    a i • Measure.map (tag i) (ν i)
  rw [← Finset.smul_sum]
  apply congrArg (a i • ·)
  simp only [← Measure.mapₗ_apply_of_measurable (tag_measurable i),← map_sum]
  exact congrArg (Measure.mapₗ (tag i)) (world_density f i (d i))

/-- Every measurable event which depends only on the world and its physical
coordinates has the same posterior probability under both registrations.
The measure equality also covers a vanishing fitted normalizer. -/
theorem forget_posterior (f : Family q lookup rows) (p : CalibratedPosteriorMixture.Prior) :
    Measure.map forget (CoupledChronologyComponentMeasure.law f p) = CoupledChronologyPosteriorLaw.law f p := by
  have push := forget_joint f p
  have total : CoupledChronologyPosteriorLaw.unnormalized f p univ = joint (slotComponent f p) univ := by
    rw [← push,Measure.map_apply (forget_measurable n rows) MeasurableSet.univ,preimage_univ]
  change Measure.map forget (((joint (slotComponent f p) univ)⁻¹) • joint (slotComponent f p)) =
    ((CoupledChronologyPosteriorLaw.unnormalized f p univ)⁻¹) • CoupledChronologyPosteriorLaw.unnormalized f p
  rw [Measure.map_smul,push,total]

def MarginalLaw (f : Family q lookup rows) (p : CalibratedPosteriorMixture.Prior) : Prop :=
  Measure.map forget (joint (slotComponent f p)) = CoupledChronologyPosteriorLaw.unnormalized f p ∧
    Measure.map forget (CoupledChronologyComponentMeasure.law f p) = CoupledChronologyPosteriorLaw.law f p

theorem marginal_law (f : Family q lookup rows) (p : CalibratedPosteriorMixture.Prior) : MarginalLaw f p :=
  ⟨forget_joint f p,forget_posterior f p⟩

#print axioms forget_joint
#print axioms forget_posterior
#print axioms marginal_law
end
end SciCert.UQ.CoupledChronologyComponentMarginal
