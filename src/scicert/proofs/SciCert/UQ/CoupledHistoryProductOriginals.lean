import SciCert.UQ.CoupledHistoryOriginals

/-! Source correspondence for the autonomous-driver product interaction. All
original target and sensor readings refer to physical coordinates of the unique
original bilinear solution. The additional coordinate is their drivers' product
at every elapsed time, for each shared nuisance assignment. -/
namespace SciCert.UQ.CoupledHistoryProductOriginals

open CoupledHistoryOriginals (World signal bilinearFormat)
open CoupledHistoryFlow (Probe)

variable {n : Nat}

def metadata (w : World n) : Option (List String × List String) :=
  if mode : w.dynamicsFormat = bilinearFormat then some (w.originalStateNames,w.interactionDrivers mode) else none

private def indexOK (w : World n) (mode : w.dynamicsFormat = bilinearFormat) (i : Fin w.states.length) : Bool :=
  decide (∃ j : Fin w.physicalStates.length, (w.productCertificate mode).lift.indices (.inl j) = i ∧
    (w.physicalStates.get j).name = (w.states.get i).name)

def probesOK (w : World n) : Bool :=
  if mode : w.dynamicsFormat = bilinearFormat then
    indexOK w mode w.targetProbe.state && w.channels.all (fun c => indexOK w mode c.probe.state)
  else false

def ProbeSource (w : World n) (mode : w.dynamicsFormat = bilinearFormat)
    (p : Probe w.law w.box w.start w.h w.steps) : Prop :=
  ∃ j : Fin w.physicalStates.length, (w.physicalStates.get j).name = (w.states.get p.state).name ∧
    ∀ (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (d : ℝ),
      signal p z Y d = (w.productCertificate mode).lift.project Y (p.age.value z - (w.start : ℝ)) j +
        p.calibration.value z + d

private theorem probe_source (w : World n) (mode : w.dynamicsFormat = bilinearFormat)
    (p : Probe w.law w.box w.start w.h w.steps) (h : indexOK w mode p.state = true) : ProbeSource w mode p := by
  obtain ⟨j,selected,name⟩ := of_decide_eq_true h
  refine ⟨j,name,?_⟩
  intro z Y d
  change Y _ p.state + _ + d = Y _ ((w.productCertificate mode).lift.indices (.inl j)) + _ + d
  rw [selected]

def Certified (names drivers : List String) (original : Option (World n)) : Prop :=
  ∃ w, original = some w ∧ w.originalStateNames = names ∧ ∃ mode : w.dynamicsFormat = bilinearFormat,
    w.interactionDrivers mode = drivers ∧ ProbeSource w mode w.targetProbe ∧
    (∀ c ∈ w.channels, ProbeSource w mode c.probe) ∧
    ∀ z : Fin n → ℝ,
      let T := ((w.finish - w.start : ℚ) : ℝ)
      let entry := w.productCertificate mode
      let s := entry.source
      let lift := entry.lift
      let X := lift.project (w.law.trajectory z)
      s.Equation T z X ∧
      (∀ i t, t ∈ Set.Icc 0 T → HasDerivWithinAt (fun v => X v i) (s.rhs z X i t) (Set.Icc 0 T) t) ∧
      (∀ i t, t ∈ Set.Icc 0 T → X t i = (s.initial i).value z + ∫ u in (0 : ℝ)..t, s.rhs z X i u) ∧
      (∀ path, s.Equation T z path ↔ ∃ Y, w.law.Physical w.h w.steps z Y ∧ lift.project Y = path) ∧
      (∀ path, s.Equation T z path → Set.EqOn path X (Set.Icc 0 T)) ∧
      (∀ Y, w.law.Physical w.h w.steps z Y ↔ s.Equation T z (lift.project Y) ∧
        ∀ t, t ∈ Set.Icc 0 T → Y t (lift.indices (.inr ())) = lift.project Y t s.left * lift.project Y t s.right)

theorem certify {names drivers : List String} {world : Option (World n)}
    (registration : world.bind metadata = some (names,drivers))
    (horizon : world.map (fun w => decide ((w.steps : ℚ)*w.h = w.finish-w.start)) = some true)
    (probes : world.map probesOK = some true) : Certified names drivers world := by
  cases world with
  | none => simp at registration
  | some w =>
    by_cases mode : w.dynamicsFormat = bilinearFormat
    · have same : (w.originalStateNames,w.interactionDrivers mode) = (names,drivers) := by
        simpa [metadata,mode] using registration
      have good := Bool.and_eq_true_iff.mp (show (indexOK w mode w.targetProbe.state &&
          w.channels.all (fun c => indexOK w mode c.probe.state)) = true by
        simpa [probesOK,mode] using probes)
      refine ⟨w,rfl,congrArg Prod.fst same,mode,congrArg Prod.snd same,probe_source w mode w.targetProbe good.1,
        fun c hc => probe_source w mode c.probe (List.all_eq_true.mp good.2 c hc),?_⟩
      intro z
      have elapsed : (w.steps : ℚ)*w.h = w.finish-w.start := of_decide_eq_true (Option.some.inj horizon)
      have duration : (w.steps : ℝ)*(w.h : ℝ) = ((w.finish-w.start : ℚ) : ℝ) := by exact_mod_cast elapsed
      dsimp only
      rw [← duration]
      let lift := (w.productCertificate mode).lift
      have physical := lift.canonical w.h w.steps z w.positiveStep
      exact ⟨physical,physical.derivative,physical.equation,fun path => lift.source_iff_lifted w.h w.steps z path w.positiveStep,
        fun other equation => lift.unique w.h w.steps z other _ w.positiveStep w.targetProbe.stable equation physical,
        fun Y => lift.physical_iff w.h w.steps z Y w.positiveStep⟩
    · simp [metadata,mode] at registration

#print axioms certify
end SciCert.UQ.CoupledHistoryProductOriginals
