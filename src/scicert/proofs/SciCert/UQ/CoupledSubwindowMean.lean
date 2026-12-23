import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SciCert.UQ.CoupledHistoryWindowAverage
import SciCert.UQ.CoupledHistoryPriorAttainment
import SciCert.UQ.DissipativeWindowOriginals

/-! Identified sets for the time mean of an original state on an adopted
subwindow. At each possible value the fitted sensors and the mean share the
nuisance assignment and the continuous original trajectory. -/
namespace SciCert.UQ.CoupledSubwindowMean

open Set MeasureTheory SciCert.Statistics
open AffineFeasibility (Fits)
open AffineProjection (Interval covers inside)
open ContinuousForwardOriginals (Form)
open CoupledHistoryOriginals (World Channel signal trendFormat bilinearFormat)
open CoupledHistoryAttainment (branchPointOK branch_point_sound branchFits branch_convex branch_compatible)
open CoupledHistoryConflict (assignment)
open CoupledHistoryAttainedRange (Branch intervals)
open CoupledHistoryPriorAttainment (priorWorld)
open DissipativeWindowOriginals (Window)

private def selected {n} (w : World n) (indices : Fin w.physicalStates.length → Fin w.states.length) : Prop :=
  ∃ j, indices j = w.targetProbe.state ∧ (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name

private instance {n} (w : World n) (indices : Fin w.physicalStates.length → Fin w.states.length) :
    Decidable (selected w indices) := by unfold selected; infer_instance

private def windowOK {n} (w : World n) (win : Window) : Prop :=
  w.start ≤ win.lower ∧ win.lower < win.upper ∧ win.upper ≤ w.finish ∧ win.datum = w.datum ∧
    (w.steps : ℚ)*w.h = w.finish-w.start ∧ (w.states.get w.targetProbe.state).name ∈ w.originalStateNames

private instance {n} (w : World n) (win : Window) : Decidable (windowOK w win) := by unfold windowOK; infer_instance

def admitted {n} (w : World n) (win : Window) : Bool :=
  decide (windowOK w win) &&
    ((if mode : w.originalFormat = trendFormat then
      decide (selected w fun j => (w.trendLift mode).indices (.inl j)) else true) &&
     (if mode : w.originalFormat = bilinearFormat then
      decide (selected w fun j => (w.productCertificate mode).lift.indices (.inl j)) else true))

private theorem dates {n} {w : World n} {win : Window} (ok : admitted w win = true) : windowOK w win :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

def response {n} (w : World n) (win : Window) : Form × ℚ :=
  w.meanCoordinateBetween w.targetProbe.state (win.lower-w.start) (win.upper-w.start)

noncomputable abbrev actualMean {n} (w : World n) (win : Window) (Y : ℝ → Fin w.states.length → ℝ) : ℝ :=
  DissipativeWindowOriginals.actualMean w win Y

theorem mean_error {n} (w : World n) (win : Window) (ok : admitted w win = true)
    (z : Fin n → ℝ) (hz : Fits n w.prior z) (Y : ℝ → Fin w.states.length → ℝ)
    (flow : w.law.Physical w.h w.steps z Y) :
    |actualMean w win Y - (response w win).1.value z| ≤ ((response w win).2 : ℝ) := by
  obtain ⟨lo,ordered,hi,_,duration,_⟩ := dates ok
  have full := w.mean_coordinate_between_bound w.targetProbe.state (win.lower-w.start) (win.upper-w.start)
    (sub_nonneg.mpr lo) (sub_lt_sub_right ordered _) (by rw [duration]; exact sub_le_sub_right hi _) z hz Y flow
  have width : win.upper-w.start-(win.lower-w.start) = win.upper-win.lower := by ring
  simpa only [actualMean,DissipativeWindowOriginals.actualMean,response,width] using full

noncomputable def coordinateMean {d} (startTime : ℚ) (win : Window) (X : ℝ → Fin d → ℝ) (i : Fin d) : ℝ :=
  (∫ t in ((win.lower-startTime : ℚ) : ℝ)..((win.upper-startTime : ℚ) : ℝ), X t i) /
    ((win.upper-win.lower : ℚ) : ℝ)

def SourceMeans {n} (w : World n) (win : Window) : Prop :=
  let T := ((w.finish-w.start : ℚ) : ℝ)
  (w.states.get w.targetProbe.state).name ∈ w.originalStateNames ∧
  (∀ mode : w.originalFormat = trendFormat, ∃ j : Fin w.physicalStates.length,
    (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name ∧
    ∀ z Y, w.law.Physical w.h w.steps z Y →
      w.trendSource.Equation T z ((w.trendLift mode).project Y) ∧
      actualMean w win Y = coordinateMean w.start win ((w.trendLift mode).project Y) j) ∧
  (∀ mode : w.originalFormat = bilinearFormat, ∃ j : Fin w.physicalStates.length,
    (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name ∧
    ∀ z Y, w.law.Physical w.h w.steps z Y →
      (w.productCertificate mode).source.Equation T z ((w.productCertificate mode).lift.project Y) ∧
      actualMean w win Y = coordinateMean w.start win ((w.productCertificate mode).lift.project Y) j)

theorem source_means {n} (w : World n) (win : Window) (ok : admitted w win = true) : SourceMeans w win := by
  obtain ⟨_,_,_,_,elapsed,named⟩ := dates ok
  have duration : (w.steps : ℝ)*(w.h : ℝ) = ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast elapsed
  have bind := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  refine ⟨named,?_,?_⟩
  · intro mode
    have check : selected w (fun j => (w.trendLift mode).indices (.inl j)) := by
      simpa only [dif_pos mode,decide_eq_true_eq] using bind.1
    obtain ⟨j,index,label⟩ := check
    refine ⟨j,label,?_⟩
    intro z Y flow
    have original := ((w.trendLift mode).physical_iff w.h w.steps z Y w.positiveStep).mp flow
    rw [← duration]
    exact ⟨original.1,by simp only [actualMean,DissipativeWindowOriginals.actualMean,coordinateMean,
      CoupledHistoryForcingTrend.Lift.project,index]⟩
  · intro mode
    have check : selected w (fun j => (w.productCertificate mode).lift.indices (.inl j)) := by
      simpa only [dif_pos mode,decide_eq_true_eq] using bind.2
    obtain ⟨j,index,label⟩ := check
    refine ⟨j,label,?_⟩
    intro z Y flow
    have original := ((w.productCertificate mode).lift.physical_iff w.h w.steps z Y w.positiveStep).mp flow
    rw [← duration]
    exact ⟨original.1,by simp only [actualMean,DissipativeWindowOriginals.actualMean,coordinateMean,
      CoupledHistoryBilinear.Lift.project,index]⟩

def possible {n} (w : World n) (win : Window) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ z Y, Fits n w.prior z ∧ w.law.Physical w.h w.steps z Y ∧
    (conditioned = true → ∀ c ∈ w.channels, c.originalCompatible z Y) ∧ y = actualMean w win Y

def originalPossible {n} (w : World n) (win : Window) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ z Y, Fits n w.prior z ∧ w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y ∧
    (conditioned = true → ∀ c ∈ w.channels, c.originalCompatible z Y) ∧ y = actualMean w win Y

theorem possible_original_iff {n} (w : World n) (win : Window) (ok : admitted w win = true)
    (conditioned : Bool) (y : ℝ) : possible w win conditioned y ↔ originalPossible w win conditioned y := by
  have duration : (w.steps : ℝ)*(w.h : ℝ) = ((w.finish-w.start : ℚ) : ℝ) := by
    exact_mod_cast (dates ok).2.2.2.2.1
  have equation (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) :=
    w.law.physical_iff_equation w.h w.steps z Y w.positiveStep
  simp only [possible,originalPossible,equation,duration]

theorem inhabited_iff {n} (w : World n) (win : Window) (conditioned : Bool) :
    (∃ y, possible w win conditioned y) ↔ ∃ y, w.realizable conditioned y := by
  constructor
  · rintro ⟨_,z,Y,prior,flow,observations,_⟩
    refine ⟨signal w.targetProbe z Y 0,(w.realizable_iff_original conditioned _).mpr
      ⟨z,Y,prior,flow,observations,0,?_,rfl⟩⟩
    rw [abs_zero]
    exact_mod_cast w.targetStructuralNonnegative
  · rintro ⟨y,hy⟩
    obtain ⟨z,Y,prior,flow,observations,_⟩ := (w.realizable_iff_original conditioned y).mp hy
    exact ⟨actualMean w win Y,z,Y,prior,flow,observations,rfl⟩

def project {n} (w : World n) (win : Window) (conditioned : Bool) (tree : CalibratedProjection.Tree) :
    Option (List Interval) :=
  let p := response w win
  CalibratedProjection.check n w.prior p.1.base p.1.coefficients p.2 (if conditioned then w.sensors else []) tree

theorem outer_sound {n} (w : World n) (win : Window) (adopted : admitted w win = true) (conditioned : Bool)
    (tree : CalibratedProjection.Tree) (ranges : List Interval) (ok : project w win conditioned tree = some ranges)
    (y : ℝ) : possible w win conditioned y → covers y ranges := by
  rintro ⟨z,Y,prior,flow,observations,rfl⟩
  have bound := mean_error w win adopted z prior Y flow
  have hr : 0 ≤ (response w win).2 := by exact_mod_cast (abs_nonneg _).trans bound
  apply (CalibratedProjection.check_iff (n := n) (prior := w.prior) (offset := (response w win).1.base)
    (coeffs := (response w win).1.coefficients) (radius := (response w win).2)
    (channels := if conditioned then w.sensors else []) (tree := tree) ok hr _).mpr
  refine ⟨z,⟨prior,?_⟩,bound⟩
  cases conditioned with
  | false => simp
  | true =>
    intro s member
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show s ∈ w.channels.map Channel.sensor from member)
    exact c.enclosed z Y (w.in_box z prior) flow ((c.compatible_iff_original z Y).mpr (observations rfl c hc))

theorem canonical_mean_continuous {n} (w : World n) (win : Window) :
    Continuous (fun z => actualMean w win (w.law.trajectory z)) := by
  let f := fun (z : Fin n → ℝ) (t : ℝ) => w.law.trajectory z t w.targetProbe.state
  have continuous : Continuous f.uncurry := (continuous_apply w.targetProbe.state).comp w.law.trajectory_continuous
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) continuous
    ((win.lower-w.start : ℚ) : ℝ) ((win.upper-w.start : ℚ) : ℝ)).div_const _

private def inner? (p : Interval) (r : ℚ) : Option Interval :=
  if p.1+r ≤ p.2-r then some (p.1+r,p.2-r) else none

private def fitBranchOK {n} (w : World n) (win : Window) (b : Branch) : Bool :=
  let f := (response w win).1
  (branchPointOK w b.indices b.lowerPoint && branchPointOK w b.indices b.upperPoint) &&
    decide (WindowEvent.atPoint n f.base f.coefficients b.lowerPoint = b.nominal.1 ∧
      WindowEvent.atPoint n f.base f.coefficients b.upperPoint = b.nominal.2 ∧
      b.nominal.1 ≤ b.nominal.2 ∧ b.attained = inner? b.nominal (response w win).2)

def branchOK {n} (w : World n) (win : Window) (conditioned : Bool) (b : Branch) : Bool :=
  if conditioned then fitBranchOK w win b else fitBranchOK (priorWorld w) win b

private theorem points {n} (w : World n) (win : Window) (b : Branch) (ok : fitBranchOK w win b = true) :
    branchFits w b.indices (assignment n b.lowerPoint) ∧ branchFits w b.indices (assignment n b.upperPoint) ∧
      (response w win).1.value (assignment n b.lowerPoint) = (b.nominal.1 : ℝ) ∧
      (response w win).1.value (assignment n b.upperPoint) = (b.nominal.2 : ℝ) ∧
      b.attained = inner? b.nominal (response w win).2 := by
  simp only [fitBranchOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨left,right⟩,lo,hi,_,result⟩ := ok
  refine ⟨branch_point_sound w b.indices _ left,branch_point_sound w b.indices _ right,?_,?_,result⟩
  · exact (WindowEvent.atPoint_real n _ _ _).trans (congrArg (fun q : ℚ => (q : ℝ)) lo)
  · exact (WindowEvent.atPoint_real n _ _ _).trans (congrArg (fun q : ℚ => (q : ℝ)) hi)

private theorem on_branch {n} (w : World n) (win : Window) (indices : List Nat) (z : Fin n → ℝ)
    (fit : branchFits w indices z) : possible w win true (actualMean w win (w.law.trajectory z)) := by
  obtain ⟨prior,flow,observations⟩ := branch_compatible w indices z fit
  exact ⟨z,w.law.trajectory z,prior,flow,fun _ c hc => (c.compatible_iff_original _ _).mp (observations c hc),rfl⟩

private theorem fit_attained {n} (w : World n) (win : Window) (adopted : admitted w win = true) (b : Branch) (ok : fitBranchOK w win b = true)
    {band : Interval} (selected : b.attained = some band) (y : ℝ) (member : inside y band) : possible w win true y := by
  obtain ⟨fitA,fitB,atA,atB,record⟩ := points w win b ok
  let A := assignment n b.lowerPoint
  let B := assignment n b.upperPoint
  let z := fun t : ℝ => (1-t) • A + t • B
  let F := fun t : ℝ => actualMean w win (w.law.trajectory (z t))
  have fits (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : branchFits w b.indices (z t) :=
    branch_convex w b.indices fitA fitB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have cz : Continuous z := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have continuous : Continuous F := (canonical_mean_continuous w win).comp cz
  have atEndpoint (Z : Fin n → ℝ) (hz : branchFits w b.indices Z) :
      |actualMean w win (w.law.trajectory Z) - (response w win).1.value Z| ≤ ((response w win).2 : ℝ) :=
    mean_error w win adopted Z hz.1 _ (branch_compatible w b.indices Z hz).2.1
  have ba := atEndpoint A fitA
  have bb := atEndpoint B fitB
  rw [atA] at ba
  rw [atB] at bb
  have chosen : inner? b.nominal (response w win).2 = some band := record.symm.trans selected
  unfold inner? at chosen
  split at chosen
  · have eq := Option.some.inj chosen
    rw [← eq] at member
    have lo : (b.nominal.1 : ℝ) + ((response w win).2 : ℝ) ≤ y := by exact_mod_cast member.1
    have hi : y ≤ (b.nominal.2 : ℝ) - ((response w win).2 : ℝ) := by exact_mod_cast member.2
    have f0 : F 0 = actualMean w win (w.law.trajectory A) := by simp [F,z]
    have f1 : F 1 = actualMean w win (w.law.trajectory B) := by simp [F,z]
    have between : y ∈ Icc (F 0) (F 1) := by
      rw [f0,f1]
      exact ⟨by linarith [(abs_le.mp ba).2],by linarith [(abs_le.mp bb).1]⟩
    obtain ⟨t,ht,found⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) continuous.continuousOn between
    rw [← found]
    exact on_branch w win b.indices (z t) (fits t ht)
  · contradiction

private theorem prior_possible {n} (w : World n) (win : Window) (y : ℝ) :
    possible (priorWorld w) win true y ↔ possible w win false y := by
  simp [possible,priorWorld,World.prior,actualMean,DissipativeWindowOriginals.actualMean]

theorem branch_attained {n} (w : World n) (win : Window) (adopted : admitted w win = true) (conditioned : Bool) (b : Branch)
    (ok : branchOK w win conditioned b = true) {band : Interval} (selected : b.attained = some band)
    (y : ℝ) (member : inside y band) : possible w win conditioned y := by
  cases conditioned with
  | true => exact fit_attained w win adopted b ok selected y member
  | false => exact (prior_possible w win y).mp (fit_attained (priorWorld w) win adopted b ok selected y member)

theorem branch_inhabited {n} (w : World n) (win : Window) (conditioned : Bool) (b : Branch)
    (ok : branchOK w win conditioned b = true) : ∃ y, possible w win conditioned y := by
  have certified {v : World n} (ok : fitBranchOK v win b = true) : ∃ y, possible v win true y :=
    ⟨_,on_branch v win b.indices _ (points v win b ok).1⟩
  cases conditioned with
  | true => exact certified (v := w) ok
  | false =>
    obtain ⟨y,hy⟩ := certified (v := priorWorld w) ok
    exact ⟨y,(prior_possible w win y).mp hy⟩

theorem lower_sound {n} (w : World n) (win : Window) (adopted : admitted w win = true) (conditioned : Bool) (branches : List Branch)
    (checked : branches.all (branchOK w win conditioned) = true) (y : ℝ) (covered : covers y (intervals branches)) :
    possible w win conditioned y := by
  have raw := (AffineProjection.covers_normalize y (branches.filterMap Branch.attained)).mp covered
  obtain ⟨band,member,hit⟩ := (ProxyPrediction.covers_iff y _).mp raw
  obtain ⟨b,used,pick⟩ := List.mem_filterMap.mp member
  exact branch_attained w win adopted conditioned b (List.all_eq_true.mp checked b used) pick y hit

#print axioms source_means
#print axioms possible_original_iff
#print axioms mean_error
#print axioms inhabited_iff
#print axioms outer_sound
#print axioms canonical_mean_continuous
#print axioms branch_attained
#print axioms branch_inhabited
#print axioms lower_sound

end SciCert.UQ.CoupledSubwindowMean
