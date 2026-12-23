import SciCert.UQ.CoupledHistoryHorizon
import SciCert.UQ.CoupledHistoryAverage

/-! Time-averaged net rates on the complete interval of the original experiment. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open SciCert.Statistics
open ContinuousForwardOriginals (Form)
open CoupledHistoryFlow

def rateForm (n : Nat) (first last : Form) (duration : ℚ) : Form :=
  addScaled n (constant 0) duration⁻¹ (addScaled n last (-1) first)

theorem rateForm_value {n} (first last : Form) (duration : ℚ) (z : Fin n → ℝ) :
    (rateForm n first last duration).value z = (last.value z - first.value z) / (duration : ℝ) := by
  simp only [rateForm, addScaled_value, constant_value, Rat.cast_zero, Rat.cast_inv, Rat.cast_neg,
    Rat.cast_one, zero_add, neg_one_mul, div_eq_mul_inv]
  ring

def World.meanNetRates {n} (w : World n) (cap : ℚ) : List (String × Form × ℚ) :=
  let last := w.law.nodeVector w.h w.steps
  let duration := w.finish - w.start
  List.ofFn fun i : Fin w.states.length =>
    ((w.states.get i).name, rateForm n (w.law.initial i) last[i.val] duration,
      w.law.scale i * cap / duration)

/-- The integral equation identifies the time-average of the full physical right-hand
side with the endpoint displacement divided by duration. The exact registered initial
state cancels, leaving just the endpoint error divided by the same duration. -/
theorem World.mean_net_rate_of_terminal_cap {n} (w : World n) (cap : ℚ)
    (horizon : (w.steps : ℚ) * w.h = w.finish - w.start)
    (bound : w.law.errors w.box w.h w.steps ≤ cap)
    (z : Fin n → ℝ) (hz : AffineFeasibility.Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Equation ((w.finish - w.start : ℚ) : ℝ) z Y)
    {name : String} {response : Form} {error : ℚ} (member : (name, response, error) ∈ w.meanNetRates cap) :
    ∃ i : Fin w.states.length, (w.states.get i).name = name ∧
      |(∫ t in (0:ℝ)..((w.finish - w.start : ℚ) : ℝ), w.law.physicalRhs z Y i t) /
        ((w.finish - w.start : ℚ) : ℝ) - response.value z| ≤ (error : ℝ) := by
  unfold World.meanNetRates at member
  obtain ⟨i, entry⟩ := List.mem_ofFn.mp member
  change ((w.states.get i).name,
    rateForm n (w.law.initial i) (w.law.nodes w.h w.steps i) (w.finish-w.start),
    w.law.scale i * cap / (w.finish-w.start)) = (name,response,error) at entry
  obtain ⟨named, fields⟩ := Prod.mk.inj entry
  obtain ⟨formEq, errorEq⟩ := Prod.mk.inj fields
  refine ⟨i,named,?_⟩
  rw [← formEq,← errorEq,rateForm_value]
  let T : ℝ := ((w.finish - w.start : ℚ) : ℝ)
  have elapsed : (w.steps : ℝ) * w.h = T := by
    dsimp only [T]
    exact_mod_cast horizon
  have hT : 0 < T := by
    rw [← elapsed]
    exact mul_pos (Nat.cast_pos.mpr w.targetProbe.horizon) (by exact_mod_cast w.positiveStep)
  have meshEquation : w.law.Equation ((w.steps : ℝ) * w.h) z Y := by simpa only [elapsed] using sol
  have physical := (w.law.physical_iff_equation w.h w.steps z Y w.positiveStep).mpr meshEquation
  have node := w.law.node_bound w.box w.h w.positiveStep.le w.steps w.targetProbe.stable z
    (w.in_box z hz) Y physical w.steps le_rfl i
  rw [elapsed] at node
  have endpoint : |Y T i - (w.law.nodes w.h w.steps i).value z| ≤ (w.law.scale i : ℝ) * (cap : ℝ) :=
    node.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by exact_mod_cast (w.law.scale_pos i).le))
  have balance := sol.equation i T ⟨hT.le, le_rfl⟩
  change |(∫ t in (0:ℝ)..T, w.law.physicalRhs z Y i t) / T -
    ((w.law.nodes w.h w.steps i).value z - (w.law.initial i).value z) / T| ≤
    ((w.law.scale i * cap / (w.finish-w.start) : ℚ) : ℝ)
  have displacement : (∫ t in (0:ℝ)..T, w.law.physicalRhs z Y i t) -
    ((w.law.nodes w.h w.steps i).value z - (w.law.initial i).value z) =
    Y T i - (w.law.nodes w.h w.steps i).value z := by linarith only [balance]
  rw [← sub_div, displacement, abs_div, abs_of_pos hT, Rat.cast_div, Rat.cast_mul]
  exact div_le_div_of_nonneg_right endpoint hT.le

theorem World.mean_net_rate_bound {n} (w : World n) (cap : ℚ)
    (mode : w.law.dissipative = true) (positive : 0 < w.law.margin)
    (horizon : (w.steps : ℚ) * w.h = w.finish - w.start)
    (radius : w.h * meshPeakDefect w.mesh / w.law.margin = cap)
    (z : Fin n → ℝ) (hz : AffineFeasibility.Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Equation ((w.finish - w.start : ℚ) : ℝ) z Y)
    {name : String} {response : Form} {error : ℚ} (member : (name, response, error) ∈ w.meanNetRates cap) :
    ∃ i : Fin w.states.length, (w.states.get i).name = name ∧
      |(∫ t in (0:ℝ)..((w.finish - w.start : ℚ) : ℝ), w.law.physicalRhs z Y i t) /
        ((w.finish - w.start : ℚ) : ℝ) - response.value z| ≤ (error : ℝ) :=
  w.mean_net_rate_of_terminal_cap cap horizon
    (radius ▸ w.dissipative_node_cap mode positive w.steps le_rfl) z hz Y sol member

#print axioms World.mean_net_rate_of_terminal_cap
#print axioms World.mean_net_rate_bound
end SciCert.UQ.CoupledHistoryOriginals

namespace SciCert.UQ.CoupledNonexpansiveHistory

open SciCert.Statistics
open ContinuousForwardOriginals (Form)
open CoupledHistoryOriginals (World meshPeakDefect)

private def terminalError (mesh : List (ℚ × ℚ × ℚ × ℚ × ℚ)) : ℚ :=
  mesh.foldl (fun _ row => row.2.2.2.2) 0

private theorem terminal_eq {n} (w : World n) :
    terminalError w.meshTrace = w.law.errors w.box w.h w.steps := by
  rw [w.meshTrace_eq]
  cases count : w.steps with
  | zero => simp [World.mesh,count,terminalError,CoupledHistoryFlow.Law.errors]
  | succ k => simp [World.mesh,count,terminalError,List.range_succ,List.foldl_append]

/-- Error rule, target-state mean and net transfer rates in original canonical state units. -/
structure Report where
  rule : String
  margin : ℚ
  peak : ℚ
  cap : ℚ
  state : String
  center : Form
  meanError : ℚ
  rates : List (String × Form × ℚ)
  deriving DecidableEq

def compute {n} (w : World n) : Report :=
  let mesh := w.meshTrace
  let cap := terminalError mesh
  let mean := w.meanCoordinate w.targetProbe.state
  ⟨if w.law.margin = 0 then "integrated-defect-sum/v1" else "positive-margin-defect-cap/v1",
   w.law.margin,meshPeakDefect mesh,cap,(w.states.get w.targetProbe.state).name,
   mean.1,mean.2,w.meanNetRates cap⟩

/-- The computed radius also satisfies an a priori bound in terms of the largest
step defect slope and the registered mesh. -/
def radiusBound {n} (w : World n) (report : Report) : Prop :=
  if report.margin = 0 then report.cap ≤ (w.steps : ℚ)*(w.h^2*report.peak/2)
  else report.cap ≤ w.h*report.peak/report.margin

private theorem radius_bound {n} (w : World n) (mode : w.law.dissipative = true)
    (margin : 0 ≤ w.law.margin) : radiusBound w (compute w) := by
  change (if w.law.margin = 0 then terminalError w.meshTrace ≤
    (w.steps : ℚ)*(w.h^2*meshPeakDefect w.meshTrace/2)
    else terminalError w.meshTrace ≤ w.h*meshPeakDefect w.meshTrace/w.law.margin)
  rw [terminal_eq,w.meshTrace_eq]
  by_cases zero : w.law.margin = 0
  · rw [if_pos zero]
    exact w.law.nonexpansive_prefix_bound w.box w.h _ mode zero w.steps (w.defect_le_meshPeak)
  · rw [if_neg zero]
    exact w.dissipative_node_cap mode (lt_of_le_of_ne margin (Ne.symm zero)) w.steps le_rfl

/-- All reported quantities concern the trajectory with the same nuisance coordinates,
original forcing and physical time interval as the dated readings. -/
def Certified {n} (report : Report) (original : Option (World n)) : Prop :=
  ∃ w, original = some w ∧ w.dynamicsFormat = "scicert-coupled-affine-ode/4" ∧
    w.law.dissipative = true ∧ 0 ≤ w.law.margin ∧ compute w = report ∧ radiusBound w report ∧
    let T := ((w.finish-w.start : ℚ) : ℝ)
    0 < T ∧ ∀ z : Fin n → ℝ, AffineFeasibility.Fits n w.prior z →
    ∀ Y : ℝ → Fin w.states.length → ℝ, w.law.Equation T z Y →
      (∀ t ∈ Set.Icc 0 T, ∀ i : Fin w.states.length,
        |Y t i-w.law.interpolant w.h z w.steps t i| ≤ (w.law.scale i : ℝ)*(report.cap : ℝ)) ∧
      |(∫ t in (0:ℝ)..T, Y t w.targetProbe.state) / T - report.center.value z| ≤ (report.meanError : ℝ) ∧
      ∀ name response error, (name,response,error) ∈ report.rates →
        ∃ i : Fin w.states.length, (w.states.get i).name = name ∧
          |(∫ t in (0:ℝ)..T, w.law.physicalRhs z Y i t) / T - response.value z| ≤ (error : ℝ)

theorem certify {n} {report : Report} {world : Option (World n)}
    (registered : world.map (fun w => (w.dynamicsFormat,w.law.dissipative)) =
      some ("scicert-coupled-affine-ode/4",true))
    (horizon : world.map (fun w => decide ((w.steps : ℚ)*w.h = w.finish-w.start)) = some true)
    (computed : world.map compute = some report) : Certified report world := by
  cases world with
  | none => simp at registered
  | some w =>
    obtain ⟨fmt,mode⟩ := Prod.mk.inj (Option.some.inj registered)
    have margin : 0 ≤ w.law.margin := by
      simpa [CoupledHistoryFlow.Law.admissible,mode] using w.targetProbe.stable
    have span : (w.steps : ℚ)*w.h = w.finish-w.start := of_decide_eq_true (Option.some.inj horizon)
    have elapsed : (w.steps : ℝ)*(w.h : ℝ) = ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast span
    have duration := mul_pos (Nat.cast_pos.mpr w.targetProbe.horizon : 0 < (w.steps : ℝ))
      (show 0 < (w.h : ℝ) by exact_mod_cast w.positiveStep)
    have recovers : compute w = report := Option.some.inj computed
    subst report
    refine ⟨w,rfl,fmt,mode,margin,rfl,radius_bound w mode margin,elapsed ▸ duration,?_⟩
    intro z fits Y sol
    have physical := (w.law.physical_iff_equation w.h w.steps z Y w.positiveStep).mpr
      (show w.law.Equation ((w.steps : ℝ)*w.h) z Y by simpa only [elapsed] using sol)
    have cap : w.law.errors w.box w.h w.steps ≤ (compute w).cap := (terminal_eq w).symm.le
    refine ⟨?_,?_,?_⟩
    · intro t ht i
      exact w.horizon_bound_of_terminal_cap _ cap z fits Y physical t (by rwa [elapsed]) i
    · have mean := w.mean_coordinate_bound w.targetProbe.state z fits Y physical
      rw [elapsed] at mean
      exact mean
    · intro name response error member
      exact w.mean_net_rate_of_terminal_cap _ span cap z fits Y sol member

#print axioms certify
end SciCert.UQ.CoupledNonexpansiveHistory
