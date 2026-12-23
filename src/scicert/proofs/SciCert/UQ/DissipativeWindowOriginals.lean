import SciCert.UQ.CoupledHistoryOriginals
import SciCert.UQ.DissipativeWindowMean

/-! A finite affine equilibrium certificate for the true window average of the
registered target state of a dissipative coupled law. Absolute dates in the
registered clock are converted to elapsed times before applying the ODE bound. -/
namespace SciCert.UQ.DissipativeWindowOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open ContinuousForwardOriginals (Form)
open AffineFeasibility (Fits entry)
open CoupledHistoryOriginals (World)
open CoupledHistoryFlow
open ProxyCalibration (Band)
open scoped BigOperators Interval

structure Window where
  lower : ℚ
  upper : ℚ
  datum : String
  deriving DecidableEq

def readWindow (request : Value) (wrapper target : String) : Option (Nat × Window) := do
  let .object raw := request | none
  let .string format ← field? raw "format" | none
  let fields := ["format","model_digest","target_id","steps","window"]
  let q ← object? (if format == "scicert-dissipative-window-mean-request/5" then fields ++ ["intervention"] else fields) request
  guard (format == "scicert-dissipative-window-mean-request/1" ||
    format == "scicert-dissipative-window-mean-request/3" ||
    format == "scicert-dissipative-window-mean-request/5")
  literal? wrapper (← field? q "model_digest")
  literal? target (← field? q "target_id")
  let steps ← natural? 4096 (← field? q "steps")
  let dates ← object? ["lower","upper","time_unit","time_datum"] (← field? q "window")
  literal? "s" (← field? dates "time_unit")
  let .string datum ← field? dates "time_datum" | none
  let lower ← rational? 256 (← field? dates "lower")
  let upper ← rational? 256 (← field? dates "upper")
  guard (Measures.digestSyntax wrapper && Measures.digestSyntax datum)
  guard (0 < steps ∧ lower < upper)
  return (steps,⟨lower,upper,datum⟩)

def requestEdition? (request : Value) : Option String := do
  let .object fields := request | none
  let .string tag ← field? fields "format" | none
  return tag

/-- Read the actual published chart and axis labels from the same original documents as the world. -/
def stateUnit? (docs : List (String × Value)) (lawPin state : String) : Option Value := do
  let .object law ← docs.lookup lawPin | none
  let .object states ← field? law "states" | none
  field? states state

def axes? (request : Value) (docs : List (String × Value)) : Option (List String) := do
  let .object q := request | none
  let .string wrapperPin ← field? q "model_digest" | none
  let .object wrapper ← docs.lookup wrapperPin | none
  let .string modelPin ← field? wrapper "physical_model" | none
  let .object model ← docs.lookup modelPin | none
  let .object bounds ← field? model "nuisance_bounds" | none
  return (bounds.map Prod.fst).mergeSort (fun a b => a ≤ b)

def coordinate {d : Nat} (forms : List Form) (i : Fin d) : Form :=
  forms[i.val]?.getD ⟨0,[]⟩

def steady {n} (w : World n) (forms : List Form) : Prop :=
  ∀ i : Fin w.states.length, let r := w.law.rhs (coordinate forms) i
    r.base = 0 ∧ ∀ j : Fin n, entry r.coefficients j = 0

instance {n} (w : World n) (forms : List Form) : Decidable (steady w forms) := by
  unfold steady
  infer_instance

def admitted {n} (w : World n) (win : Window) (forms : List Form) : Bool :=
  decide (w.dynamicsFormat = "scicert-coupled-affine-ode/2" ∧ w.law.dissipative = true ∧
    w.datum = win.datum ∧ w.start ≤ win.lower ∧ win.lower < win.upper ∧ win.upper ≤ w.finish ∧
    0 < w.law.margin ∧ forms.length = w.states.length ∧
    forms.all (fun f => decide (f.coefficients.length = n)) = true ∧ steady w forms)

def displacement {n} (w : World n) (forms : List Form) (i : Fin w.states.length) : Form :=
  addScaled n (w.law.initial i) (-1) (coordinate forms i)

def initialRadius {n} (w : World n) (forms : List Form) : ℚ :=
  maximum (List.ofFn fun i => formBound w.box (displacement w forms i) / w.law.scale i)

def spinUp {n} (w : World n) (win : Window) : ℚ := 1 / (1 + w.law.margin * (win.lower-w.start))
def averaging {n} (w : World n) (win : Window) : ℚ := min 1 (1 / (w.law.margin * (win.upper-win.lower)))
def transient {n} (w : World n) (win : Window) (forms : List Form) : ℚ :=
  w.law.scale w.targetProbe.state * initialRadius w forms * spinUp w win * averaging w win

def enclosure {n} (w : World n) (win : Window) (forms : List Form) : Band :=
  let e := (coordinate forms w.targetProbe.state).range n w.box
  let r := transient w win forms
  (e.1-r,e.2+r)

structure Report where
  dynamicsFormat : String
  state : String
  support : String
  datum : String
  timeUnit : String
  horizon : Band
  dates : Band
  states : List String
  scales : List ℚ
  nuisanceBox : List Band
  margin : ℚ
  radius : ℚ
  spin : ℚ
  averagingFactor : ℚ
  transientError : ℚ
  solverError : ℚ
  equilibriumRange : Band
  meanEnclosure : Band
  deriving DecidableEq

def view {n} (w : World n) (win : Window) (forms : List Form) : Report :=
  let s := w.states.get w.targetProbe.state
  ⟨w.dynamicsFormat,s.name,s.support,w.datum,"s",(w.start,w.finish),(win.lower,win.upper),
   w.stateNames,w.stateScales,List.ofFn w.box,w.law.margin,initialRadius w forms,spinUp w win,
   averaging w win,transient w win forms,0,(coordinate forms w.targetProbe.state).range n w.box,
   enclosure w win forms⟩

noncomputable def actualMean {n} (w : World n) (win : Window)
    (Y : ℝ → Fin w.states.length → ℝ) : ℝ :=
  (∫ t in ((win.lower-w.start : ℚ) : ℝ)..((win.upper-w.start : ℚ) : ℝ), Y t w.targetProbe.state) /
    ((win.upper-win.lower : ℚ) : ℝ)

theorem equilibrium_identity {n} (w : World n) (forms : List Form) (valid : steady w forms)
    (z : Fin n → ℝ) (i : Fin w.states.length) :
    (∑ j, (w.law.matrix i j : ℝ) * (coordinate forms j).value z) + (w.law.forcing i).value z = 0 := by
  have hc := valid i
  have vanish : (w.law.rhs (coordinate forms) i).value z = 0 := by
    simp [Form.value,hc.1,hc.2]
  simpa only [Law.rhs,addScaled_value,linear_value,Rat.cast_one,one_mul,add_comm] using vanish

theorem initial_distance {n} (w : World n) (forms : List Form) (z : Fin n → ℝ)
    (hz : Fits n w.prior z) (i : Fin w.states.length) :
    |(w.law.initial i).value z - (coordinate forms i).value z| ≤
      (w.law.scale i : ℝ) * (initialRadius w forms : ℝ) := by
  have row : formBound w.box (displacement w forms i) / w.law.scale i ≤ initialRadius w forms :=
    le_maximum (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have scaled : formBound w.box (displacement w forms i) ≤ w.law.scale i * initialRadius w forms := by
    simpa only [mul_comm] using (div_le_iff₀ (w.law.scale_pos i)).mp row
  have bound := form_bound w.box (displacement w forms i) z (w.in_box z hz)
  simpa only [displacement,addScaled_value,Rat.cast_neg,Rat.cast_one,neg_one_mul,← sub_eq_add_neg]
    using bound.trans (show (formBound w.box (displacement w forms i) : ℝ) ≤
      (w.law.scale i : ℝ) * (initialRadius w forms : ℝ) by exact_mod_cast scaled)

theorem mean_error {n} (w : World n) (win : Window) (forms : List Form)
    (ok : admitted w win forms = true) (z : Fin n → ℝ) (hz : Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) :
    |actualMean w win Y - (coordinate forms w.targetProbe.state).value z| ≤
      (transient w win forms : ℝ) := by
  unfold admitted at ok
  obtain ⟨_,_,_,lo,lt,hi,positive,_,_,balance⟩ := of_decide_eq_true ok
  have startBound : (0:ℝ) ≤ ((win.lower-w.start : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr lo
  have ordered : ((win.lower-w.start : ℚ) : ℝ) < ((win.upper-w.start : ℚ) : ℝ) := by
    exact_mod_cast sub_lt_sub_right lt w.start
  have finishBound : ((win.upper-w.start : ℚ) : ℝ) ≤ ((w.finish-w.start : ℚ) : ℝ) := by
    exact_mod_cast sub_le_sub_right hi w.start
  have duration : ((win.upper-w.start : ℚ) : ℝ) - ((win.lower-w.start : ℚ) : ℝ) =
      ((win.upper-win.lower : ℚ) : ℝ) := by push_cast; ring
  have radius : (0:ℝ) ≤ (initialRadius w forms : ℝ) := by exact_mod_cast (max_nonneg _ :
    0 ≤ initialRadius w forms)
  have estimate := DissipativeWindowMean.window_mean w.law z Y (fun i => (coordinate forms i).value z)
    ((w.finish-w.start : ℚ) : ℝ) (initialRadius w forms : ℝ) sol positive radius
    (equilibrium_identity w forms balance z) (initial_distance w forms z hz) w.targetProbe.state
    ((win.lower-w.start : ℚ) : ℝ) ((win.upper-w.start : ℚ) : ℝ) startBound ordered finishBound
  simp only [duration] at estimate
  simpa only [actualMean,transient,spinUp,averaging,Rat.cast_mul,Rat.cast_div,Rat.cast_add,
    Rat.cast_one,Rat.cast_min,Rat.cast_inv,div_eq_mul_inv,one_mul] using estimate

theorem mean_enclosed {n} (w : World n) (win : Window) (forms : List Form)
    (ok : admitted w win forms = true) (z : Fin n → ℝ) (hz : Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) :
    ProxyCalibration.inside (enclosure w win forms) (actualMean w win Y) := by
  obtain ⟨lo,hi⟩ := ContinuousForwardOriginals.affine_age_bounds (coordinate forms w.targetProbe.state)
    w.box z (w.in_box z hz)
  obtain ⟨left,right⟩ := abs_le.mp (mean_error w win forms ok z hz Y sol)
  simp only [ProxyCalibration.inside,enclosure,Rat.cast_sub,Rat.cast_add]
  constructor <;> linarith

#print axioms equilibrium_identity
#print axioms initial_distance
#print axioms mean_error
#print axioms mean_enclosed

end SciCert.UQ.DissipativeWindowOriginals
