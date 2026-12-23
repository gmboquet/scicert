import SciCert.UQ.CoupledHistoryProductOriginals
import SciCert.UQ.CoupledHistoryAverage

/-! Full-horizon time averages of the registered driver product. The affine
estimate uses the nuisance assignment shared by the two driver histories.
Each state-specific interaction term uses its original signed coefficient. -/
namespace SciCert.UQ.CoupledHistoryProductMean

open SciCert.Statistics
open ContinuousForwardOriginals (Form)
open AffineFeasibility (Fits)
open CoupledHistoryOriginals (World bilinearFormat)

variable {n : Nat}

def mean? (w : World n) : Option (Form × ℚ) :=
  if mode : w.dynamicsFormat = bilinearFormat then
    some (w.meanCoordinate ((w.productCertificate mode).lift.indices (.inr ())))
  else none

private theorem scaled_bound (T gain nominal radius : ℝ) (product : ℝ → ℝ)
    (bound : |(∫ t in (0:ℝ)..T, product t) / T - nominal| ≤ radius) :
    |(∫ t in (0:ℝ)..T, gain * product t) / T - gain * nominal| ≤ |gain| * radius := by
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg gain)

def Certified (center : Form) (radius : ℚ) (original : Option (World n)) : Prop :=
  ∃ w, original = some w ∧ ∃ mode : w.dynamicsFormat = bilinearFormat,
    mean? w = some (center,radius) ∧
    let T := ((w.finish - w.start : ℚ) : ℝ)
    let s := (w.productCertificate mode).source
    0 < T ∧ ∀ z : Fin n → ℝ, Fits n w.prior z →
    ∀ X : ℝ → Fin w.physicalStates.length → ℝ, s.Equation T z X →
      let product := fun t => X t s.left * X t s.right
      |(∫ t in (0:ℝ)..T, product t) / T - center.value z| ≤ (radius : ℝ) ∧
      ∀ i : Fin w.physicalStates.length,
        |(∫ t in (0:ℝ)..T, (s.gain i : ℝ) * product t) / T - (s.gain i : ℝ) * center.value z| ≤
          |(s.gain i : ℝ)| * (radius : ℝ)

theorem certify {names drivers : List String} {center : Form} {radius : ℚ} {world : Option (World n)}
    (physical : CoupledHistoryProductOriginals.Certified names drivers world)
    (horizon : world.map (fun w => decide ((w.steps : ℚ)*w.h = w.finish-w.start)) = some true)
    (computed : world.bind mean? = some (center,radius)) : Certified center radius world := by
  obtain ⟨w,rfl,_,mode,_,_,_,registered⟩ := physical
  let lift := (w.productCertificate mode).lift
  let i := lift.indices (.inr ())
  have stored : w.meanCoordinate i = (center,radius) := by simpa [mean?,mode,i,lift] using computed
  have nominal : (w.meanCoordinate i).1 = center := congrArg Prod.fst stored
  have error : (w.meanCoordinate i).2 = radius := congrArg Prod.snd stored
  let T : ℝ := ((w.finish-w.start : ℚ) : ℝ)
  have elapsed : (w.steps : ℚ)*w.h = w.finish-w.start := of_decide_eq_true (Option.some.inj horizon)
  have duration : (w.steps : ℝ)*(w.h : ℝ) = T := by
    dsimp only [T]
    exact_mod_cast elapsed
  have positive : 0 < T := duration ▸ mul_pos (Nat.cast_pos.mpr w.targetProbe.horizon) (by exact_mod_cast w.positiveStep)
  refine ⟨w,rfl,mode,computed,positive,?_⟩
  intro z fits X solution
  let s := (w.productCertificate mode).source
  let product := fun t => X t s.left * X t s.right
  have original := registered z
  obtain ⟨Y,flow,same⟩ := (original.2.2.2.1 X).mp solution
  have exactProduct := ((original.2.2.2.2.2 Y).mp flow).2
  have atTime (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Y t i = product t := by
    change Y t i = X t s.left * X t s.right
    rw [← same]
    exact exactProduct t ht
  have integrated : (∫ t in (0:ℝ)..T, Y t i) = ∫ t in (0:ℝ)..T, product t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact atTime t (by simpa only [Set.uIcc_of_le positive.le] using ht)
  have bound := w.mean_coordinate_bound i z fits Y flow
  rw [duration,integrated,nominal,error] at bound
  exact ⟨bound,fun j => scaled_bound T (s.gain j) (center.value z) radius product bound⟩

#print axioms certify
end SciCert.UQ.CoupledHistoryProductMean
