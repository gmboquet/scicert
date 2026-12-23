import SciCert.UQ.DissipativeWindowProjection
import SciCert.UQ.CoupledHistoryExistence

/-! A controlled change to one original forcing intercept. The fitted
nuisance assignment and the state at intervention are shared by both paths. -/
namespace SciCert.UQ.DissipativeForcingIntervention

open MeasureTheory Filter SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open scoped BigOperators Interval
open CoupledHistoryOriginals (World State dissipativeFormat trendFormat)
open CoupledHistoryFlow
open CoupledHistoryForcingTrend (Source zeroForm zeroForm_value)
open ContinuousForwardOriginals (Form)
open AffineFeasibility (Fits entry)
open DissipativeWindowOriginals (Window coordinate)

structure Registration where
  state : String
  start : ℚ
  multiplier : ℚ
  stop : Option ℚ
  deriving DecidableEq

def read? (req : Value) : Option Registration := do
  let fields ← object? ["format","model_digest","target_id","steps","window","intervention"] req
  literal? "scicert-dissipative-window-mean-request/5" (← field? fields "format")
  let rawChange ← field? fields "intervention"
  let .object entries := rawChange | none
  let change ← object? (if (field? entries "stop").isSome then ["state","start","forcing_multiplier","stop"]
    else ["state","start","forcing_multiplier"]) rawChange
  let state ← AffineMeasurementOriginals.label? (← field? change "state")
  let start ← rational? 256 (← field? change "start")
  let multiplier ← rational? 256 (← field? change "forcing_multiplier")
  let stop ← match field? change "stop" with
    | none => some none
    | some raw => some <$> rational? 256 raw
  return ⟨state,start,multiplier,stop⟩

def response {n} (w : World n) (q : Registration) (source : Nat) : Law n w.physicalStates.length where
  initial := fun _ => zeroForm
  forcing := fun i => if i.val = source then addScaled n zeroForm (q.multiplier-1) (w.trendSource.forcing i)
    else zeroForm
  matrix := w.trendSource.matrix
  scale := fun i => (w.physicalStates.get i).scale
  scale_pos := fun i => (w.physicalStates.get i).positive
  dissipative := true

def steady {n} (w : World n) (q : Registration) (source : Nat) (forms : List Form) : Prop :=
  ∀ i : Fin w.physicalStates.length, let r := (response w q source).rhs (coordinate forms) i
    r.base = 0 ∧ ∀ j : Fin n, entry r.coefficients j = 0

instance {n} (w : World n) (q : Registration) (source : Nat) (forms : List Form) :
    Decidable (steady w q source forms) := by
  unfold steady
  infer_instance

def factualAligned {n} (w : World n) (target : Nat) : Bool :=
  if mode : w.originalFormat = trendFormat then
    decide (∃ i : Fin w.physicalStates.length,
      i.val = target ∧ (w.trendLift mode).indices (.inl i) = w.targetProbe.state)
  else if size : w.physicalStates.length = w.states.length then
    let e := finCongr size
    decide ((∃ i : Fin w.physicalStates.length, i.val = target ∧ e i = w.targetProbe.state) ∧
      (∀ i, w.law.initial (e i) = w.trendSource.initial i ∧
        w.law.forcing (e i) = w.trendSource.forcing i ∧ w.trendSource.trend i = zeroForm) ∧
      ∀ i j, w.law.matrix (e i) (e j) = w.trendSource.matrix i j)
  else false

def FactualPath {n} (w : World n) (target : Nat) (z : Fin n → ℝ)
    (Y : ℝ → Fin w.states.length → ℝ) : Prop :=
  ∃ X, w.trendSource.Equation ((w.finish-w.start : ℚ) : ℝ) z X ∧
    ∀ (i : Fin w.physicalStates.length), i.val = target → ∀ t, X t i = Y t w.targetProbe.state

theorem factual_path {n} (w : World n) (target : Nat) (ok : factualAligned w target = true)
    (horizon : w.start ≤ w.finish) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) : FactualPath w target z Y := by
  unfold factualAligned at ok
  split at ok
  · rename_i mode
    obtain ⟨j,index,targetIndex⟩ := of_decide_eq_true ok
    let q := w.trendLift mode
    have span : (0:ℝ) ≤ ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr horizon
    refine ⟨q.project Y,((q.equation_iff _ z Y span).mp sol).1,?_⟩
    intro i name t
    have eq : i = j := Fin.ext (name.trans index.symm)
    subst i
    exact congrArg (Y t) targetIndex
  · split at ok
    · rename_i size
      let e := finCongr size
      obtain ⟨⟨j,index,targetIndex⟩,fields,matrix⟩ := of_decide_eq_true ok
      let X := fun t i => Y t (e i)
      have rhs (i : Fin w.physicalStates.length) (t : ℝ) :
          w.law.physicalRhs z Y (e i) t = w.trendSource.rhs z X i t := by
        unfold Law.physicalRhs Source.rhs
        rw [← e.sum_comp (fun k => (w.law.matrix (e i) k : ℝ) * Y t k), (fields i).2.1, (fields i).2.2]
        simp only [matrix,zeroForm_value,mul_zero,add_zero,X]
      refine ⟨X,⟨?_,fun i => sol.continuous (e i),?_⟩,?_⟩
      · intro i
        simpa only [X,(fields i).1] using sol.initial (e i)
      · intro i t time
        simpa only [X,(fields i).1,rhs] using sol.equation (e i) t time
      · intro i name t
        have eq : i = j := Fin.ext (name.trans index.symm)
        subst i
        exact congrArg (Y t) targetIndex
    · simp at ok

private def stepAdmitted {n} (w : World n) (q : Registration) (win : Window)
    (source target : Nat) (forms : List Form) : Bool :=
  decide ((w.originalFormat = dissipativeFormat ∨ w.originalFormat = trendFormat) ∧ w.datum = win.datum ∧ w.start ≤ q.start ∧ q.start ≤ win.lower ∧ win.lower < win.upper ∧
    win.upper ≤ w.finish ∧ (w.physicalStates[source]?.map State.name) = some q.state ∧
    (w.physicalStates[target]?.map State.name) = some (w.states.get w.targetProbe.state).name ∧
    factualAligned w target = true ∧ 0 < (response w q source).margin ∧ forms.length = w.physicalStates.length ∧
    forms.all (fun f => decide (f.coefficients.length = n)) = true ∧ steady w q source forms)

def stopAdmitted {n} (w : World n) (q : Registration) : Bool :=
  match q.stop with
  | none => true
  | some stop => decide (q.start < stop ∧ stop ≤ w.finish)

def admitted {n} (w : World n) (q : Registration) (win : Window) (source target : Nat) (forms : List Form) : Bool :=
  stepAdmitted w q win source target forms && stopAdmitted w q

def radius {n} (w : World n) (q : Registration) (source : Nat) (forms : List Form) : ℚ :=
  maximum (List.ofFn fun i => formBound w.box (coordinate forms i) / (response w q source).scale i)

private def steadyCenter (forms : List Form) (target : Nat) : Form := forms[target]?.getD zeroForm

private def stepTransient {n} (w : World n) (q : Registration) (win : Window)
    (source target : Nat) (forms : List Form) : ℚ :=
  let s := (w.physicalStates[target]?.map State.scale).getD 0
  let δ := (response w q source).margin
  s * radius w q source forms * (1 / (1+δ*(win.lower-q.start))) *
    min 1 (1/(δ*(win.upper-win.lower)))

private noncomputable def stepMean {n} (w : World n) (q : Registration) (win : Window)
    (source target : Nat) (z : Fin n → ℝ) : ℝ :=
  if h : target < w.physicalStates.length then
    (∫ t in ((win.lower-q.start : ℚ) : ℝ)..((win.upper-q.start : ℚ) : ℝ),
      (response w q source).trajectory z t ⟨target,h⟩) / ((win.upper-win.lower : ℚ) : ℝ)
  else 0

private def afterStop (win : Window) (stop : ℚ) : Window :=
  {win with lower := max win.lower stop}

private def overlap (win late : Window) : ℚ :=
  (late.upper-late.lower)/(win.upper-win.lower)

private def stopWindow (q : Registration) (win : Window) : Option (ℚ × Window) := do
  let stop ← q.stop
  if stop < win.upper then some (stop,afterStop win stop) else none

def center (n : Nat) (q : Registration) (win : Window) (forms : List Form) (target : Nat) : Form :=
  let stationary := steadyCenter forms target
  match stopWindow q win with
  | none => stationary
  | some (_,late) => addScaled n zeroForm (1-overlap win late) stationary

def transient {n} (w : World n) (q : Registration) (win : Window) (source target : Nat) (forms : List Form) : ℚ :=
  let on := stepTransient w q win source target forms
  match stopWindow q win with
  | none => on
  | some (stop,late) => on + overlap win late * stepTransient w {q with start := stop} late source target forms

noncomputable def actualEffect {n} (w : World n) (q : Registration) (win : Window)
    (source target : Nat) (z : Fin n → ℝ) : ℝ :=
  let on := stepMean w q win source target z
  match stopWindow q win with
  | none => on
  | some (stop,late) => on - (overlap win late : ℝ) * stepMean w {q with start := stop} late source target z

abbrev possible {n} (sourceWorld : Option (World n)) (win : Window) (q : Registration)
    (source target : Nat) (fit : Bool) (v : ℝ) : Prop :=
  DissipativeWindowProjection.possibleObservable sourceWorld fit
    (fun w z _ => actualEffect w q win source target z) v

private theorem steady_value {n} (w : World n) (q : Registration) (source : Nat) (forms : List Form)
    (ok : steady w q source forms) (z : Fin n → ℝ) (i : Fin w.physicalStates.length) :
    (∑ j, ((response w q source).matrix i j : ℝ) * (coordinate forms j).value z) +
      ((response w q source).forcing i).value z = 0 := by
  have coeff := ok i
  have identity : ((response w q source).rhs (coordinate forms) i).value z = 0 := by
    simp [Form.value,coeff.1,coeff.2]
  simpa only [Law.rhs,addScaled_value,linear_value,Rat.cast_one,one_mul,add_comm] using identity

private theorem step_bound {n} (w : World n) (q : Registration) (win : Window) (source target : Nat)
    (forms : List Form) (ok : stepAdmitted w q win source target forms = true) (z : Fin n → ℝ)
    (hz : Fits n w.prior z) :
    |stepMean w q win source target z - (steadyCenter forms target).value z| ≤
      (stepTransient w q win source target forms : ℝ) := by
  unfold stepAdmitted at ok
  obtain ⟨_,_,_,hs,ordered,horizon,_,named,_,positive,_,_,balance⟩ := of_decide_eq_true ok
  by_cases targetPresent : target < w.physicalStates.length
  · let i : Fin w.physicalStates.length := ⟨target,targetPresent⟩
    let l := response w q source
    have start : (0:ℝ) ≤ ((win.lower-q.start : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hs
    have within : ((win.upper-q.start : ℚ) : ℝ) ≤ ((w.finish-q.start : ℚ) : ℝ) := by
      exact_mod_cast sub_le_sub_right horizon q.start
    have order : ((win.lower-q.start : ℚ) : ℝ) < ((win.upper-q.start : ℚ) : ℝ) := by
      exact_mod_cast sub_lt_sub_right ordered q.start
    have length : ((win.upper-q.start : ℚ) : ℝ) - ((win.lower-q.start : ℚ) : ℝ) =
        ((win.upper-win.lower : ℚ) : ℝ) := by push_cast; ring
    have nonnegative : (0:ℝ) ≤ (radius w q source forms : ℝ) := by exact_mod_cast (max_nonneg _ :
      0 ≤ radius w q source forms)
    have initial (j : Fin w.physicalStates.length) :
        |(l.initial j).value z - (coordinate forms j).value z| ≤ (l.scale j : ℝ)*(radius w q source forms : ℝ) := by
      have le : formBound w.box (coordinate forms j) / l.scale j ≤ radius w q source forms :=
        le_maximum (List.mem_ofFn.mpr ⟨j,rfl⟩)
      have scaled : formBound w.box (coordinate forms j) ≤ l.scale j * radius w q source forms := by
        simpa only [mul_comm] using (div_le_iff₀ (l.scale_pos j)).mp le
      simpa only [l,response,zeroForm_value,zero_sub,abs_neg] using
        (form_bound w.box (coordinate forms j) z (w.in_box z hz)).trans (by exact_mod_cast scaled)
    have mean := DissipativeWindowMean.window_mean l z (l.trajectory z) (fun j => (coordinate forms j).value z)
      _ _ (l.trajectory_equation _ z) positive nonnegative (steady_value w q source forms balance z)
      initial i _ _ start order within
    rw [length] at mean
    have scale : (w.physicalStates[target]?.map State.scale).getD 0 = l.scale i := by
      simp [List.getElem?_eq_getElem targetPresent,l,response,i]
    rw [stepMean,dif_pos targetPresent]
    simpa only [steadyCenter,coordinate,i,stepTransient,scale,l,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_min,
      Rat.cast_one,div_eq_mul_inv,one_mul] using mean
  · have absent : w.physicalStates[target]? = none := List.getElem?_eq_none (Nat.le_of_not_gt targetPresent)
    simp [absent] at named

theorem bound {n} (w : World n) (q : Registration) (win : Window) (source target : Nat) (forms : List Form)
    (ok : admitted w q win source target forms = true) (z : Fin n → ℝ) (hz : Fits n w.prior z) :
    |actualEffect w q win source target z - (center n q win forms target).value z| ≤
      (transient w q win source target forms : ℝ) := by
  obtain ⟨step,stopCheck⟩ := Bool.and_eq_true.mp ok
  have first := step_bound w q win source target forms step z hz
  cases hstop : q.stop with
  | none =>
    simpa [actualEffect,center,transient,stopWindow,hstop] using first
  | some stop =>
    by_cases active : stop < win.upper
    · let late := afterStop win stop
      have overlapWindow : stopWindow q win = some (stop,late) := by simp [stopWindow,hstop,active,late]
      have ⟨afterStart,_⟩ : q.start < stop ∧ stop ≤ w.finish :=
        of_decide_eq_true (by simpa only [stopAdmitted,hstop] using stopCheck)
      unfold stepAdmitted at step
      obtain ⟨mode,datum,start,_,order,horizon,src,dst,align,margin,count,dense,balance⟩ :=
        of_decide_eq_true step
      have lateOrder : late.lower < late.upper := max_lt order active
      have later : stepAdmitted w {q with start := stop} late source target forms = true :=
        decide_eq_true ⟨mode,datum,start.trans afterStart.le,le_max_right _ _,lateOrder,horizon,
          src,dst,align,margin,count,dense,balance⟩
      have second := step_bound w {q with start := stop} late source target forms later z hz
      have weight : (0:ℝ) ≤ (overlap win late : ℝ) := by
        have h : 0 ≤ overlap win late := div_nonneg (sub_nonneg.mpr lateOrder.le) (sub_nonneg.mpr order.le)
        exact_mod_cast h
      rw [actualEffect,center,transient,overlapWindow]
      simp only [addScaled_value,zeroForm_value,zero_add,Rat.cast_sub,Rat.cast_one,Rat.cast_add,Rat.cast_mul]
      let a := stepMean w q win source target z
      let b := stepMean w {q with start := stop} late source target z
      let e := (steadyCenter forms target).value z
      let k := (overlap win late : ℝ)
      change |a-k*b-(1-k)*e| ≤ _ + k * _
      have regroup : a-k*b-(1-k)*e = (a-e) + -(k*(b-e)) := by ring
      rw [regroup]
      calc
        _ ≤ |a-e| + |-(k*(b-e))| := abs_add_le _ _
        _ = |a-e| + k*|b-e| := by rw [abs_neg,abs_mul,abs_of_nonneg weight]
        _ ≤ _ := add_le_add first (mul_le_mul_of_nonneg_left second weight)
    · simpa [actualEffect,center,transient,stopWindow,hstop,active] using first

private noncomputable def stepTreated {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (X : ℝ → Fin w.physicalStates.length → ℝ) (u : ℝ) (i : Fin w.physicalStates.length) : ℝ :=
  X (((q.start-w.start : ℚ) : ℝ)+u) i + (response w q source).trajectory z u i

private def StepMeaning {n} (w : World n) (q : Registration) (source : Nat) : Prop :=
  ∀ z X, w.trendSource.Equation ((w.finish-w.start : ℚ) : ℝ) z X →
    (∀ i, stepTreated w q source z X 0 i = X ((q.start-w.start : ℚ) : ℝ) i) ∧
    ∀ i u, u ∈ Set.Ioo 0 (((w.finish-q.start : ℚ) : ℝ)) →
      HasDerivAt (fun t => stepTreated w q source z X t i)
        ((∑ j, (w.trendSource.matrix i j : ℝ) * stepTreated w q source z X u j) +
          (w.trendSource.forcing i).value z +
          (((q.start-w.start : ℚ) : ℝ)+u)*(w.trendSource.trend i).value z +
          ((response w q source).forcing i).value z) u

private theorem step_meaning {n} (w : World n) (q : Registration) (source : Nat) (start : w.start ≤ q.start) :
    StepMeaning w q source := by
  intro z X sol
  let s := ((q.start-w.start : ℚ) : ℝ)
  let l := response w q source
  let D := l.trajectory z
  let T := ((w.finish-q.start : ℚ) : ℝ)
  have motion := l.trajectory_equation T z
  constructor
  · intro i
    change X (s+0) i + D 0 i = X s i
    rw [add_zero,motion.initial]
    simp [l,response]
  · intro i u hu
    have s₀ : 0 ≤ s := by exact_mod_cast sub_nonneg.mpr start
    have before : s+u < ((w.finish-w.start : ℚ) : ℝ) := by
      have length : s+T = ((w.finish-w.start : ℚ) : ℝ) := by dsimp [s,T]; push_cast; ring
      rw [← length]
      exact add_lt_add_left hu.2 s
    have after : 0 < s+u := add_pos_of_nonneg_of_pos s₀ hu.1
    have factual := (sol.derivative i (s+u) ⟨after.le,before.le⟩).hasDerivAt (Icc_mem_nhds after before)
    have shifted : HasDerivAt (fun t => X (s+t) i) (w.trendSource.rhs z X i (s+u)) u := by
      simpa only [Function.comp_apply,mul_one] using factual.comp u ((hasDerivAt_id u).const_add s)
    have change := DissipativeWindowMean.interior_derivative l z D T motion i u hu
    have direct := shifted.add change
    convert direct using 1
    simp only [stepTreated,Source.rhs,Law.physicalRhs,l,response,D,s,mul_add,Finset.sum_add_distrib]
    ring

private noncomputable def stopOffset (q : Registration) : Option ℝ :=
  q.stop.map fun stop => ((stop-q.start : ℚ) : ℝ)

private noncomputable def correction {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (u : ℝ) (i : Fin w.physicalStates.length) : ℝ :=
  match stopOffset q with
  | none => 0
  | some stop => (response w q source).trajectory z (max 0 (u-stop)) i

noncomputable def treated {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (X : ℝ → Fin w.physicalStates.length → ℝ) (u : ℝ) (i : Fin w.physicalStates.length) : ℝ :=
  stepTreated w q source z X u i - correction w q source z u i

private noncomputable def increment {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (u : ℝ) (i : Fin w.physicalStates.length) : ℝ :=
  let change := ((response w q source).forcing i).value z
  match stopOffset q with
  | none => change
  | some stop => if u < stop then change else 0

private theorem response_zero {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (i : Fin w.physicalStates.length) :
    (response w q source).trajectory z 0 i = 0 := by
  simpa only [response,zeroForm_value] using ((response w q source).trajectory_equation 0 z).initial i

private theorem response_continuous {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (i : Fin w.physicalStates.length) :
    Continuous (fun u => (response w q source).trajectory z u i) :=
  (continuous_apply i).comp
    ((response w q source).trajectory_continuous.comp (continuous_const.prodMk continuous_id))

private theorem correction_continuous {n} (w : World n) (q : Registration) (source : Nat)
    (z : Fin n → ℝ) (i : Fin w.physicalStates.length) :
    Continuous (fun u => correction w q source z u i) := by
  unfold correction
  split
  · exact continuous_const
  · exact (response_continuous w q source z i).comp
      (continuous_const.max (continuous_id.sub continuous_const))

/-- Both paths share their initial state and nuisance assignment. The treated
path stays continuous, and follows the original equation with the registered
increment only between the two switching times. -/
def PairMeaning {n} (w : World n) (q : Registration) (source : Nat) : Prop :=
  ∀ z X, w.trendSource.Equation ((w.finish-w.start : ℚ) : ℝ) z X →
    (∀ i, treated w q source z X 0 i = X ((q.start-w.start : ℚ) : ℝ) i) ∧
    (∀ i, ContinuousOn (fun u => treated w q source z X u i) (Set.Icc 0 (((w.finish-q.start : ℚ) : ℝ)))) ∧
    ∀ i u, u ∈ Set.Ioo 0 (((w.finish-q.start : ℚ) : ℝ)) → stopOffset q ≠ some u →
      HasDerivAt (fun t => treated w q source z X t i)
        ((∑ j, (w.trendSource.matrix i j : ℝ) * treated w q source z X u j) +
          (w.trendSource.forcing i).value z +
          (((q.start-w.start : ℚ) : ℝ)+u)*(w.trendSource.trend i).value z +
          increment w q source z u i) u

theorem paired_meaning {n} (w : World n) (q : Registration) (source : Nat)
    (start : w.start ≤ q.start) (stopCheck : stopAdmitted w q = true) : PairMeaning w q source := by
  intro z X sol
  obtain ⟨initial,flow⟩ := step_meaning w q source start z X sol
  let s := ((q.start-w.start : ℚ) : ℝ)
  let T := ((w.finish-q.start : ℚ) : ℝ)
  have s₀ : 0 ≤ s := by exact_mod_cast sub_nonneg.mpr start
  have length : s+T = ((w.finish-w.start : ℚ) : ℝ) := by dsimp [s,T]; push_cast; ring
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [treated,initial]
    cases hstop : q.stop with
    | none => simp [correction,stopOffset,hstop]
    | some stop =>
      have order : q.start < stop ∧ stop ≤ w.finish :=
        of_decide_eq_true (by simpa only [stopAdmitted,hstop] using stopCheck)
      have positive : (0:ℝ) ≤ ((stop-q.start : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr order.1.le
      simp [correction,stopOffset,hstop,max_eq_left (sub_nonpos.mpr positive),response_zero]
  · intro i
    have shifted : ContinuousOn (fun u => X (s+u) i) (Set.Icc 0 T) :=
      (sol.continuous i).comp' (continuous_const.add continuous_id).continuousOn (fun u hu =>
        ⟨add_nonneg s₀ hu.1,by rw [← length]; exact add_le_add_left hu.2 s⟩)
    exact (shifted.add (response_continuous w q source z i).continuousOn).sub
      (correction_continuous w q source z i).continuousOn
  · intro i u hu away
    cases hstop : q.stop with
    | none => simpa [treated,correction,increment,stopOffset,hstop] using flow i u hu
    | some stop =>
      let d := ((stop-q.start : ℚ) : ℝ)
      have offset : stopOffset q = some d := by simp [stopOffset,hstop,d]
      have distinct : d ≠ u := by simpa only [offset,ne_eq,Option.some.injEq] using away
      rcases lt_or_gt_of_ne distinct with after | before
      · let l := response w q source
        let D := l.trajectory z
        have order : (u-d) ∈ Set.Ioo 0 (((w.finish-stop : ℚ) : ℝ)) := by
          have span : T-d = ((w.finish-stop : ℚ) : ℝ) := by dsimp [T,d]; push_cast; ring
          exact ⟨sub_pos.mpr after,by rw [← span]; exact sub_lt_sub_right hu.2 d⟩
        have deriv := DissipativeWindowMean.interior_derivative l z D _
          (l.trajectory_equation _ z) i (u-d) order
        have shifted : HasDerivAt (fun t => D (t-d) i) (l.physicalRhs z D i (u-d)) u := by
          simpa only [Function.comp_apply,mul_one] using deriv.comp u ((hasDerivAt_id u).sub_const d)
        have equality : (fun t => treated w q source z X t i) =ᶠ[𝓝 u]
            (fun t => stepTreated w q source z X t i - D (t-d) i) := by
          filter_upwards [Ioi_mem_nhds after] with t ht
          have elapsed : d < t := ht
          simp only [treated,correction,offset,max_eq_right (sub_nonneg.mpr elapsed.le),D,l]
        have deriv := ((flow i u hu).sub shifted).congr_of_eventuallyEq equality
        convert deriv using 1
        have sameMatrix (j : Fin w.physicalStates.length) :
            (response w q source).matrix i j = w.trendSource.matrix i j := rfl
        simp only [treated,correction,increment,offset,if_neg (not_lt_of_ge after.le),
          max_eq_right (sub_nonneg.mpr after.le),Law.physicalRhs,sameMatrix,D,l,mul_sub,Finset.sum_sub_distrib]
        ring
      · have agrees (t : ℝ) (ht : t ≤ d) (j : Fin w.physicalStates.length) :
            treated w q source z X t j = stepTreated w q source z X t j := by
          simp [treated,correction,offset,max_eq_left (sub_nonpos.mpr ht),response_zero]
        have equality : (fun t => treated w q source z X t i) =ᶠ[𝓝 u]
            (fun t => stepTreated w q source z X t i) := by
          filter_upwards [Iio_mem_nhds before] with t ht
          have elapsed : t < d := ht
          exact agrees t elapsed.le i
        simpa only [agrees u before.le,increment,offset,if_pos before] using
          (flow i u hu).congr_of_eventuallyEq equality

private theorem integral_clipped (g : ℝ → ℝ) (cont : Continuous g) (zero : g 0 = 0)
    (a b d : ℝ) (order : a ≤ b) :
    (∫ t in a..b, g (max 0 (t-d))) =
      if d < b then ∫ t in (max a d-d)..(b-d), g t else 0 := by
  have before (v : ℝ) (lower : a ≤ v) (upper : v ≤ d) :
      (∫ t in a..v, g (max 0 (t-d))) = 0 := by
    calc
      _ = (∫ _ in a..v, (0:ℝ)) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le lower]
        intro t ht
        rw [max_eq_left (sub_nonpos.mpr (ht.2.trans upper)),zero]
      _ = 0 := intervalIntegral.integral_zero
  have after (v : ℝ) (lower : d ≤ v) (upper : v ≤ b) :
      (∫ t in v..b, g (max 0 (t-d))) = ∫ t in (v-d)..(b-d), g t := by
    calc
      _ = (∫ t in v..b, g (t-d)) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le upper]
        intro t ht
        rw [max_eq_right (sub_nonneg.mpr (lower.trans ht.1))]
      _ = _ := intervalIntegral.integral_comp_sub_right d
  by_cases active : d < b
  · rw [if_pos active]
    by_cases earlier : d ≤ a
    · rw [max_eq_left earlier]
      exact after a earlier order
    · have aBefore : a ≤ d := le_of_not_ge earlier
      have path : Continuous (fun t => g (max 0 (t-d))) :=
        cont.comp (continuous_const.max (continuous_id.sub continuous_const))
      rw [max_eq_right aBefore,← intervalIntegral.integral_add_adjacent_intervals
        (path.intervalIntegrable a d) (path.intervalIntegrable d b),before d aBefore le_rfl,
        zero_add,after d le_rfl active.le]
  · rw [if_neg active]
    exact before b order (le_of_not_gt active)

theorem mean_of_pair {n} (w : World n) (q : Registration) (win : Window) (source target : Nat)
    (h : target < w.physicalStates.length) (order : win.lower < win.upper)
    (z : Fin n → ℝ) (X : ℝ → Fin w.physicalStates.length → ℝ) :
    actualEffect w q win source target z =
      (∫ t in ((win.lower-q.start : ℚ) : ℝ)..((win.upper-q.start : ℚ) : ℝ),
        treated w q source z X t ⟨target,h⟩ - X (((q.start-w.start : ℚ) : ℝ)+t) ⟨target,h⟩) /
          ((win.upper-win.lower : ℚ) : ℝ) := by
  let i : Fin w.physicalStates.length := ⟨target,h⟩
  let a := ((win.lower-q.start : ℚ) : ℝ)
  let b := ((win.upper-q.start : ℚ) : ℝ)
  let width := ((win.upper-win.lower : ℚ) : ℝ)
  let g := fun t => (response w q source).trajectory z t i
  let c := fun t => correction w q source z t i
  have decompose : (∫ t in a..b, treated w q source z X t i - X (((q.start-w.start : ℚ) : ℝ)+t) i) =
      (∫ t in a..b, g t) - (∫ t in a..b, c t) := by
    rw [← intervalIntegral.integral_sub ((response_continuous w q source z i).intervalIntegrable a b)
      ((correction_continuous w q source z i).intervalIntegrable a b)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [treated,stepTreated,g,c]
    ring
  change actualEffect w q win source target z = _ / width
  rw [decompose]
  cases hstop : q.stop with
  | none =>
    simp [actualEffect,stepMean,stopWindow,hstop,h,a,b,width,g,i,c,correction,stopOffset]
  | some stop =>
    let d := ((stop-q.start : ℚ) : ℝ)
    have offset : stopOffset q = some d := by simp [stopOffset,hstop,d]
    have timeOrder : a ≤ b := by exact_mod_cast sub_le_sub_right order.le q.start
    have clipped : (∫ t in a..b, c t) =
        if d < b then ∫ t in (max a d-d)..(b-d), g t else 0 := by
      simpa only [c,correction,offset,g] using
        integral_clipped g (response_continuous w q source z i) (response_zero w q source z i) a b d timeOrder
    rw [clipped]
    by_cases active : stop < win.upper
    · let late := afterStop win stop
      have left : max a d-d = ((late.lower-stop : ℚ) : ℝ) := by
        simp only [a,d,late,afterStop,Rat.cast_sub,Rat.cast_max,max_sub_sub_right]
        ring
      have right : b-d = ((late.upper-stop : ℚ) : ℝ) := by
        dsimp [b,d,late,afterStop]
        push_cast
        ring
      have ends : d < b := by exact_mod_cast sub_lt_sub_right active q.start
      have overlapWindow : stopWindow q win = some (stop,late) := by simp [stopWindow,hstop,active,late]
      have lateOrder : late.lower < late.upper := max_lt order active
      have span : (0:ℝ) < ((late.upper-late.lower : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr lateOrder
      have width_pos : 0 < width := by exact_mod_cast sub_pos.mpr order
      rw [if_pos ends,left,right,actualEffect,overlapWindow]
      simp only [stepMean,dif_pos h,overlap,Rat.cast_div]
      change (∫ t in a..b, g t) / width -
        (((late.upper-late.lower : ℚ) : ℝ) / width) *
          ((∫ t in ((late.lower-stop : ℚ) : ℝ)..((late.upper-stop : ℚ) : ℝ), g t) /
            ((late.upper-late.lower : ℚ) : ℝ)) = _
      field_simp [ne_of_gt span,ne_of_gt width_pos] <;> ring
    · have ends : ¬d < b := by
        have hle : b ≤ d := by exact_mod_cast sub_le_sub_right (le_of_not_gt active) q.start
        exact not_lt_of_ge hle
      simp [actualEffect,stepMean,stopWindow,hstop,active,ends,h,a,b,width,g,i]

/-- The rate change is tied to the named original physical source, and the
reported observable is the average treated-minus-factual physical response. -/
def RegisteredPair {n} (sourceWorld : Option (World n)) (q : Registration) (win : Window)
    (source target : Nat) : Prop :=
  ∀ w, sourceWorld = some w →
    (w.physicalStates[source]?.map State.name) = some q.state ∧ PairMeaning w q source ∧
    ∃ h : target < w.physicalStates.length,
      (w.physicalStates[target]?.map State.name) = some (w.states.get w.targetProbe.state).name ∧
      (∀ z Y, w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y → FactualPath w target z Y) ∧
      ∀ z (X : ℝ → Fin w.physicalStates.length → ℝ),
        actualEffect w q win source target z =
          (∫ t in ((win.lower-q.start : ℚ) : ℝ)..((win.upper-q.start : ℚ) : ℝ),
            treated w q source z X t ⟨target,h⟩ - X (((q.start-w.start : ℚ) : ℝ)+t) ⟨target,h⟩) /
              ((win.upper-win.lower : ℚ) : ℝ)

theorem registered_pair {n} {original : Option (World n)} (q : Registration) (win : Window)
    (source target : Nat) (forms : List Form)
    (checked : original.map (fun w => admitted w q win source target forms) = some true) :
    RegisteredPair original q win source target := by
  intro w hw
  rw [hw,Option.map_some] at checked
  obtain ⟨ok,stopCheck⟩ := Bool.and_eq_true.mp (Option.some.inj checked)
  unfold stepAdmitted at ok
  obtain ⟨_,_,start,window,ordered,horizon,sourceName,targetName,aligned,_,_,_,_⟩ := of_decide_eq_true ok
  have targetPresent : target < w.physicalStates.length := by
    by_contra absent
    rw [List.getElem?_eq_none (Nat.le_of_not_gt absent)] at targetName
    simp at targetName
  exact ⟨sourceName,paired_meaning w q source start stopCheck,targetPresent,targetName,
    factual_path w target aligned (start.trans (window.trans (ordered.le.trans horizon))),
    mean_of_pair w q win source target targetPresent ordered⟩

#print axioms bound
#print axioms paired_meaning
#print axioms mean_of_pair
#print axioms registered_pair
end SciCert.UQ.DissipativeForcingIntervention
