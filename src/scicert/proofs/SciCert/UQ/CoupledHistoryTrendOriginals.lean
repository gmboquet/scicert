import SciCert.UQ.CoupledHistoryOriginals

/-! Bind the original forcing trend, physical state names and dated probes to the continuous equation. -/
namespace SciCert.UQ.CoupledHistoryTrendOriginals

open CoupledHistoryOriginals (World signal trendFormat)
open CoupledHistoryFlow (Probe)
variable {n : Nat}

private def indexOK (w : World n) (mode : w.originalFormat = trendFormat) (i : Fin w.states.length) : Bool :=
  decide (∃ j : Fin w.physicalStates.length, (w.trendLift mode).indices (.inl j) = i ∧
    (w.physicalStates.get j).name = (w.states.get i).name)

def probesOK (w : World n) : Bool :=
  if mode : w.originalFormat = trendFormat then
    indexOK w mode w.targetProbe.state && w.channels.all (fun c => indexOK w mode c.probe.state)
  else false

/-- Every dated probe samples its named original state on the projected trajectory. -/
def ProbeSource (w : World n) (mode : w.originalFormat = trendFormat)
    (p : Probe w.law w.box w.start w.h w.steps) : Prop :=
  ∃ j : Fin w.physicalStates.length, (w.physicalStates.get j).name = (w.states.get p.state).name ∧
    ∀ (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (d : ℝ),
      signal p z Y d = (w.trendLift mode).project Y (p.age.value z - (w.start : ℝ)) j + p.calibration.value z + d

private theorem probe_source (w : World n) (mode : w.originalFormat = trendFormat)
    (p : Probe w.law w.box w.start w.h w.steps) (ok : indexOK w mode p.state = true) : ProbeSource w mode p := by
  obtain ⟨j,atIndex,named⟩ := of_decide_eq_true ok
  refine ⟨j,named,?_⟩
  intro z Y d
  change Y _ p.state + _ + d = Y _ ((w.trendLift mode).indices (.inl j)) + _ + d
  rw [atIndex]

/-- The physical initial values, generator, forcing intercept and trend all come from the original law.
The auxiliary coordinates are determined by elapsed time and the same nuisance assignment. -/
def Certified (names : List String) (original : Option (World n)) : Prop :=
  ∃ w, original = some w ∧ w.originalStateNames = names ∧ ∃ mode : w.originalFormat = trendFormat,
    ProbeSource w mode w.targetProbe ∧ (∀ c ∈ w.channels, ProbeSource w mode c.probe) ∧
    ∀ z : Fin n → ℝ,
      let T := ((w.finish-w.start : ℚ) : ℝ)
      let q := w.trendLift mode
      let X := q.project (w.law.trajectory z)
      w.trendSource.Equation T z X ∧
      (∀ j t, t ∈ Set.Icc 0 T → HasDerivWithinAt (fun v => X v j)
        (w.trendSource.rhs z X j t) (Set.Icc 0 T) t) ∧
      (∀ path, w.trendSource.Equation T z path ↔ ∃ Y, w.law.Physical w.h w.steps z Y ∧ q.project Y = path) ∧
      (∀ other, w.trendSource.Equation T z other → Set.EqOn other X (Set.Icc 0 T)) ∧
      (∀ Y, w.law.Physical w.h w.steps z Y ↔ w.trendSource.Equation T z (q.project Y) ∧
        ∀ j t, t ∈ Set.Icc 0 T → Y t (q.indices (.inr j)) = t * (w.trendSource.trend j).value z)

theorem certify {names : List String} {original : Option (World n)}
    (registered : original.map (fun w => (w.dynamicsFormat,w.originalStateNames)) = some (trendFormat,names))
    (horizon : original.map (fun w => decide ((w.steps : ℚ)*w.h = w.finish-w.start)) = some true)
    (probes : original.map probesOK = some true) : Certified names original := by
  cases original with
  | none => simp at registered
  | some w =>
    have head := Option.some.inj registered
    have mode : w.originalFormat = trendFormat := congrArg Prod.fst head
    refine ⟨w,rfl,congrArg Prod.snd head,mode,?_⟩
    have checked := Bool.and_eq_true_iff.mp (show (indexOK w mode w.targetProbe.state &&
        w.channels.all (fun c => indexOK w mode c.probe.state)) = true by
      simpa only [Option.map_some,Option.some.injEq,probesOK,dif_pos mode] using probes)
    refine ⟨probe_source w mode w.targetProbe checked.1,fun c hc =>
      probe_source w mode c.probe (List.all_eq_true.mp checked.2 c hc),?_⟩
    intro z
    have elapsed : (w.steps : ℚ)*w.h = w.finish-w.start := of_decide_eq_true (Option.some.inj horizon)
    have duration : (w.steps : ℝ)*(w.h : ℝ) = ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast elapsed
    dsimp only
    rw [← duration]
    let q := w.trendLift mode
    have canonical := q.canonical w.h w.steps z w.positiveStep
    exact ⟨canonical,canonical.derivative,fun path => q.source_iff_lifted w.h w.steps z path w.positiveStep,
      fun other sol => q.unique w.h w.steps z other _ w.positiveStep w.targetProbe.stable sol canonical,
      fun Y => q.physical_iff w.h w.steps z Y w.positiveStep⟩

#print axioms certify
end SciCert.UQ.CoupledHistoryTrendOriginals
