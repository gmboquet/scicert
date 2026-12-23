import SciCert.Statistics.StagedContinuousStudy
import SciCert.Statistics.AffineProjection

/-! A staged response reduction whose age and forcing ranges are bound by
primal and dual certificates over the same original cell rows. -/
namespace SciCert.Statistics.StagedContinuousCell

open AffineFeasibility (Row Fits entry)
open AffineProjection (EndpointOK)
open ContinuousForwardOriginals (Form)
open StagedContinuousOriginals (Probe Stage Segment constant addScaled value_addScaled value_constant)
open StagedContinuousStudy (Band NamedRow)

structure Endpoint where
  value : ℚ
  point : List ℚ
  weights : List ℚ

inductive Support where
  | fixed
  | extrema (lower upper : Endpoint)

def Support.band (support : Support) (f : Form) : Band :=
  match support with
  | .fixed => (f.base, f.base)
  | .extrema lower upper => (lower.value, upper.value)

def FormCoefficients (d : Nat) (f : Form) : List ℚ :=
  List.ofFn fun j : Fin d => entry f.coefficients j

def Support.Checked (support : Support) (d : Nat) (rows : List Row) (f : Form) : Prop :=
  match support with
  | .fixed => ∀ j : Fin d, entry f.coefficients j = 0
  | .extrema lower upper =>
    EndpointOK d rows f.base (FormCoefficients d f) (-1) lower.value lower.point lower.weights ∧
    EndpointOK d rows f.base (FormCoefficients d f) 1 upper.value upper.point upper.weights

instance (s : Support) (d : Nat) (rows : List Row) (f : Form) : Decidable (s.Checked d rows f) := by
  cases s <;> unfold Support.Checked <;> infer_instance

private theorem projected_value {d : Nat} (f : Form) (x : Fin d → ℝ) :
    AffineProjection.value d f.base (FormCoefficients d f) x = f.value x := by
  simp only [AffineProjection.value, Form.value, FormCoefficients, entry, List.getElem?_ofFn, Fin.isLt,
    dite_true, Option.getD_some]

theorem Support.bounds {d : Nat} {rows : List Row} {f : Form} {s : Support} {x : Fin d → ℝ}
    (checked : s.Checked d rows f) (feasible : Fits d rows x) :
    ((s.band f).1 : ℝ) ≤ f.value x ∧ f.value x ≤ ((s.band f).2 : ℝ) := by
  cases s with
  | fixed =>
    change (∀ j : Fin d, entry f.coefficients j = 0) at checked
    simp [Support.band, Form.value, checked]
  | extrema lower upper =>
    obtain ⟨lo, hi⟩ := checked
    have inRange := (AffineProjection.range_exact lo hi (f.value x)).mp
      ⟨x, feasible, projected_value f x⟩
    exact inRange

def midpoint (b : Band) : ℚ := (b.1 + b.2) / 2
def halfWidth (b : Band) : ℚ := (b.2 - b.1) / 2

private theorem centered {v : ℝ} {b : Band}
    (inside : (b.1 : ℝ) ≤ v ∧ v ≤ (b.2 : ℝ)) :
    |v - (midpoint b : ℝ)| ≤ (halfWidth b : ℝ) := by
  unfold midpoint halfWidth
  push_cast
  exact abs_le.mpr ⟨by linarith [inside.1], by linarith [inside.2]⟩

structure Reduction where
  nominal : Form
  quadratic : ℚ
  interaction : ℚ
  structural : ℚ

def Reduction.radius (r : Reduction) : ℚ := r.interaction + r.quadratic + r.structural

def reduce (d : Nat) (probe : Probe) (s : Segment) (start : ℚ) (age rate : Band) : Reduction :=
  let a := midpoint age - start
  let r := midpoint rate
  let width := halfWidth age
  let elapsed := addScaled d probe.age (-1) (constant d start)
  let delta := addScaled d s.rate (-1) (constant d r)
  let offset := constant d (s.curvature * (width^2 / 2 - a^2))
  let base := addScaled d s.incoming.initial 1 probe.calibration
  let linear := addScaled d (addScaled d base (r + 2 * s.curvature * a) elapsed) a delta
  ⟨addScaled d linear 1 offset, |s.curvature| * (width^2 / 2), halfWidth rate * width, probe.structuralError⟩

theorem nominal_value {d : Nat} (probe : Probe) (s : Segment) (start : ℚ) (age rate : Band)
    (x : Fin d → ℝ) :
    let t := probe.age.value x - (start : ℝ)
    let a := (midpoint age : ℝ) - (start : ℝ)
    let r : ℝ := midpoint rate
    let width : ℝ := halfWidth age
    (reduce d probe s start age rate).nominal.value x =
      s.incoming.initial.value x + probe.calibration.value x + r * t + a * (s.rate.value x - r) +
      ((s.curvature : ℝ) * (width^2 / 2 - a^2) + 2 * s.curvature * a * t) := by
  simp only [reduce, value_addScaled, value_constant, Rat.cast_one, Rat.cast_neg, Rat.cast_sub, Rat.cast_add,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, one_mul] <;> ring

noncomputable def originalResponse {d : Nat} (probe : Probe) (s : Segment) (start : ℚ)
    (x : Fin d → ℝ) (residual : ℝ) : ℝ :=
  StagedContinuousBounds.stageState (s.incoming.initial.value x) (s.rate.value x)
    s.curvature start (probe.age.value x) + probe.calibration.value x + residual

theorem response_enclosed_on_bands {d : Nat} {probe : Probe} {s : Segment}
    {age rate : Band} {start : ℚ} {x : Fin d → ℝ} {residual : ℝ}
    (ageInside : (age.1 : ℝ) ≤ probe.age.value x ∧ probe.age.value x ≤ (age.2 : ℝ))
    (rateInside : (rate.1 : ℝ) ≤ s.rate.value x ∧ s.rate.value x ≤ (rate.2 : ℝ))
    (discrepancy : |residual| ≤ (probe.structuralError : ℝ)) :
    let enclosure := reduce d probe s start age rate
    |originalResponse probe s start x residual - enclosure.nominal.value x| ≤ (enclosure.radius : ℝ) := by
  let t := probe.age.value x - (start : ℝ)
  let a := (midpoint age : ℝ) - (start : ℝ)
  let r : ℝ := midpoint rate
  let timeWidth : ℝ := halfWidth age
  let rateWidth : ℝ := halfWidth rate
  have ageCentered : |t - a| ≤ timeWidth := by
    dsimp only [t, a, timeWidth]
    rw [show probe.age.value x - (start : ℝ) - ((midpoint age : ℝ) - start) =
      probe.age.value x - (midpoint age : ℝ) by ring]
    exact centered ageInside
  have rateCentered : |s.rate.value x - r| ≤ rateWidth := centered rateInside
  have bound := StagedContinuousBounds.staged_error_bound (s.rate.value x) (s.curvature : ℝ)
    t r a rateWidth timeWidth (probe.structuralError : ℝ) residual rateCentered ageCentered discrepancy
  dsimp only
  rw [nominal_value]
  have difference :
      originalResponse probe s start x residual -
        (s.incoming.initial.value x + probe.calibration.value x + r * t + a * (s.rate.value x - r) +
          ((s.curvature : ℝ) * (timeWidth^2 / 2 - a^2) + 2 * s.curvature * a * t)) =
      s.rate.value x * t + (s.curvature : ℝ) * t^2 + residual -
        (r * t + a * (s.rate.value x - r) +
          ((s.curvature : ℝ) * (timeWidth^2 / 2 - a^2) + 2 * s.curvature * a * t)) := by
    simp only [originalResponse, StagedContinuousBounds.stageState, t]
    ring
  rw [difference]
  simpa only [Reduction.radius, reduce, Rat.cast_add, Rat.cast_mul, Rat.cast_abs,
    Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using bound

theorem response_enclosed {d : Nat} {rows : List Row} {probe : Probe} {s : Segment}
    {age rate : Support} {start : ℚ} {x : Fin d → ℝ} {residual : ℝ}
    (ageChecked : age.Checked d rows probe.age) (rateChecked : rate.Checked d rows s.rate)
    (feasible : Fits d rows x) (discrepancy : |residual| ≤ (probe.structuralError : ℝ)) :
    let enclosure := reduce d probe s start (age.band probe.age) (rate.band s.rate)
    |originalResponse probe s start x residual - enclosure.nominal.value x| ≤ (enclosure.radius : ℝ) :=
  response_enclosed_on_bands (Support.bounds ageChecked feasible) (Support.bounds rateChecked feasible) discrepancy

def ageRows (d : Nat) (role : List String) (probe : Probe) (age : Band) : List NamedRow :=
  let a := FormCoefficients d probe.age
  [⟨role ++ ["age-upper"], ⟨a, age.2 - probe.age.base⟩⟩,
   ⟨role ++ ["age-lower"], ⟨a.map Neg.neg, probe.age.base - age.1⟩⟩]

def readingRows (name : String) (r : Reduction) (reading : Band) : List NamedRow :=
  let a := r.nominal.coefficients
  [⟨["channel", name, "reading-upper"], ⟨a, reading.2 + r.radius - r.nominal.base⟩⟩,
   ⟨["channel", name, "reading-lower"], ⟨a.map Neg.neg, r.nominal.base - reading.1 + r.radius⟩⟩]

def targetObjective (n : Nat) (reduction : Reduction) : Form :=
  ⟨reduction.nominal.base,
    List.ofFn (Fin.snoc (fun j : Fin n => entry reduction.nominal.coefficients j) reduction.radius)⟩

theorem target_objective_value {n : Nat} (r : Reduction) (x : Fin n → ℝ) (u : ℝ) :
    (targetObjective n r).value (Fin.snoc x u) =
      r.nominal.value (Fin.snoc x 0) + (r.radius : ℝ) * u := by
  simp only [targetObjective, Form.value]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [entry, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some,
    Fin.eta, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  ring

#print axioms Support.bounds
#print axioms response_enclosed
#print axioms target_objective_value
end SciCert.Statistics.StagedContinuousCell
