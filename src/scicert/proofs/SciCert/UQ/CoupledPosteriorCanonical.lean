import SciCert.UQ.CoupledPosteriorMeasure

/-! A concrete physical realization of the registered coupled instruments.
All channels use the same original trajectory at the same nuisance assignment;
the admissible structural offsets and calibration discrepancies are chosen zero. -/
namespace SciCert.UQ.CoupledPosteriorCanonical

open MeasureTheory Set SciCert.Statistics
open AffineFeasibility (Fits)
open AffinePolygonMoments (Band)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open CoupledHistoryOriginals (World Channel signal canonical_signal_continuous canonical_signal_enclosed)
open CoupledPosteriorOriginals (clocks sensorOf)
open CoupledPosteriorMeasure (WorldModel ReadingAt)
open CalibratedPolygonPosterior (prepareCurve PreparedCurve)
open ProxyCurveTransport (curveValue lastKnot)

private abbrev Instrument {n} (w : World n) := Channel w.law w.box w.start w.h w.steps

/-- Check names and curve coverage on the full constrained original prior.
Curve preparation verifies the affine inequalities for the whole region. -/
def ready {n} (w : World n) : Bool :=
  match CalibratedPosteriorStudy.physicalDomain w.box w.restrictions with
  | none => false
  | some base => decide (w.channels.map (·.name)).Nodup && w.channels.all fun c =>
      decide (2 ≤ c.calibration.knots.length) && (prepareCurve base (sensorOf c true)).isSome

noncomputable section

def transfer (knots : List Band) : ℝ → ℝ :=
  match knots with
  | [] => fun _ => 0
  | first :: rest => curveValue first rest

private theorem curve_measurable (first : Band) (rest : List Band) : Measurable (curveValue first rest) := by
  induction rest generalizing first with
  | nil => exact measurable_const
  | cons b tail ih =>
    let s := ProxyCurveTransport.between first b
    have linear : Measurable s.value :=
      measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) linear (ih b)

theorem transfer_measurable (knots : List Band) : Measurable (transfer knots) := by
  cases knots with
  | nil => exact measurable_const
  | cons a tail => exact curve_measurable a tail

def calibratedInput {n} (w : World n) (c : Instrument w) (z : Fin n → ℝ) : ℝ :=
  transfer c.calibration.knots (signal c.probe z (w.law.trajectory z) 0)

theorem calibratedInput_measurable {n} (w : World n) (c : Instrument w) : Measurable (calibratedInput w c) :=
  (transfer_measurable c.calibration.knots).comp (canonical_signal_continuous c.probe).measurable

private theorem names {n} {w : World n} (ok : ready w = true) : (w.channels.map (·.name)).Nodup := by
  unfold ready at ok
  split at ok
  · contradiction
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

private theorem lookup_original {n} {w : World n} (c : Instrument w) (cs : List (Instrument w))
    (unique : (cs.map (·.name)).Nodup) (member : c ∈ cs) :
    cs.find? (fun d => d.name == c.name) = some c := by
  induction cs with
  | nil => simp at member
  | cons d rest ih =>
    have distinct := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have ne : d.name ≠ c.name := by
        intro eq
        apply distinct.1
        change d.name ∈ rest.map (fun v : Instrument w => v.name)
        rw [eq]
        exact List.mem_map_of_mem (f := fun v : Instrument w => v.name) later
      simpa [ne] using ih distinct.2 later

def byName {n} (w : World n) (name : String) : (Fin n → ℝ) → ℝ :=
  match w.channels.find? (fun c => c.name == name) with
  | none => fun _ => 0
  | some c => calibratedInput w c

theorem named_input {n} {w : World n} (ok : ready w = true) (c : Instrument w) (mem : c ∈ w.channels) :
    byName w c.name = calibratedInput w c := by
  simp [byName,lookup_original c w.channels (names ok) mem]

private theorem prepared {n} {w : World n} (ok : ready w = true) (c : Instrument w) (mem : c ∈ w.channels) :
    ∃ base, CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base ∧
      2 ≤ c.calibration.knots.length ∧ Nonempty (PreparedCurve base (sensorOf c true)) := by
  cases built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions with
  | none => simp [ready,built] at ok
  | some base =>
    have allGood : (w.channels.all fun c =>
        decide (2 ≤ c.calibration.knots.length) && (prepareCurve base (sensorOf c true)).isSome) = true :=
      (Bool.and_eq_true_iff.mp (by simpa only [ready,built] using ok)).2
    obtain ⟨enough,success⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allGood c mem)
    cases hp : prepareCurve base (sensorOf c true) with
    | none => simp [hp] at success
    | some p => exact ⟨base,by first | exact built | rfl,of_decide_eq_true enough,⟨p.val⟩⟩

private theorem lift_point {n} (hn : n = 1 ∨ n = 2) (z : Fin n → ℝ) :
    ∃ x : Fin 2 → ℝ, clocks x = z ∧ (n = 1 → x 1 ∈ Icc 0 1) := by
  rcases hn with rfl | rfl
  · refine ⟨![z 0,0],?_,?_⟩
    · funext i
      fin_cases i
      rfl
    · intro _
      change (0 : ℝ) ∈ Icc 0 1
      norm_num [Set.mem_Icc]
  · refine ⟨z,?_,by omega⟩
    funext i
    fin_cases i <;> rfl

/-- The admitted spline agrees with an actual original segment, including at
a shared knot. Both the physical and output discrepancies vanish in this witness. -/
theorem calibratedInput_originalGraph {n} (w : World n) (hn : n = 1 ∨ n = 2) (ok : ready w = true)
    (c : Instrument w) (mem : c ∈ w.channels) (z : Fin n → ℝ) (fits : Fits n w.prior z) :
    c.calibration.originalGraph (signal c.probe z (w.law.trajectory z) 0) (calibratedInput w c z) := by
  obtain ⟨base,built,length,⟨p⟩⟩ := prepared ok c mem
  obtain ⟨x,hx,extra⟩ := lift_point hn z
  have position : x ∈ domain base.rows := (CoupledPosteriorDomain.domain_fits_iff w hn built x).mpr
    ⟨hx.symm ▸ fits,extra⟩
  let nominal := CalibratedPosteriorSensors.form c.response
  let value := signal c.probe z (w.law.trajectory z) 0
  have zero : |(0 : ℝ)| ≤ (c.probe.structural : ℝ) := by
    rw [abs_zero]; exact_mod_cast c.structuralNonnegative
  have error : |value - nominal.realValue x| ≤ (c.response.radius : ℝ) := by
    change |value - (CalibratedPosteriorSensors.form c.probe.response).realValue x| ≤ _
    rw [CoupledPosteriorDomain.probe_form_value c.probe hn x,hx]
    exact canonical_signal_enclosed c.probe z (w.in_box z fits) 0 zero
  let limits := ProxyCalibration.widen (base.extent nominal) c.response.radius
  have extent : ProxyCalibration.inside (base.extent nominal) (nominal.realValue x) :=
    AffineRegionBounds.bounds_sound p.nominalProof position
  have band : ProxyCalibration.inside limits value := ProxyCalibration.target_enclosed extent error
  have low : (p.first.1 : ℝ) ≤ value :=
    (by exact_mod_cast p.domainLower : (p.first.1 : ℝ) ≤ (limits.1 : ℝ)).trans band.1
  have high : value ≤ ((lastKnot p.first p.rest).1 : ℝ) :=
    band.2.trans (by exact_mod_cast p.domainUpper : (limits.2 : ℝ) ≤ ((lastKnot p.first p.rest).1 : ℝ))
  have knots : c.calibration.knots = p.first :: p.rest := p.original
  cases tail : p.rest with
  | nil => simp [knots,tail] at length
  | cons q qs =>
    have right : value ≤ ((lastKnot q qs).1 : ℝ) := by simpa [tail,lastKnot] using high
    obtain ⟨s,hs,located⟩ := ProxyCurveTransport.covered_segment p.first q qs value low right
    have member : s ∈ c.calibration.segments := by simpa [ProxyCalibrationOriginals.Result.segments,knots,tail] using hs
    have same : calibratedInput w c z = s.value value := by
      unfold calibratedInput
      rw [knots,tail]
      exact ProxyCurveTransport.value_on_segment (by simpa only [tail] using p.valid) hs located
    exact (c.calibration.graph_iff_original _ _).mp ⟨s,member,located,same.symm⟩

theorem calibratedInput_physical {n} (w : World n) (hn : n = 1 ∨ n = 2) (ok : ready w = true)
    (c : Instrument w) (mem : c ∈ w.channels) (z : Fin n → ℝ) (fits : Fits n w.prior z) :
    ReadingAt w c z (calibratedInput w c z) := by
  apply (CoupledPosteriorMeasure.readingAt_iff_original w c z _).mpr
  refine ⟨0, ?_, _, calibratedInput_originalGraph w hn ok c mem z fits, ?_⟩
  · rw [abs_zero]
    exact_mod_cast c.structuralNonnegative
  · rw [sub_self, abs_zero]
    exact_mod_cast c.calibration.nonnegative

def worldModel {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String) (ok : ready w = true) :
    WorldModel w withheld where
  targetOffset := fun _ => 0
  targetMeasurable := measurable_const
  targetBound := fun _ _ => by rw [abs_zero]; exact_mod_cast w.targetStructuralNonnegative
  calibrated := byName w
  calibratedMeasurable := fun c mem _ => (named_input ok c mem).symm ▸ calibratedInput_measurable w c
  calibratedPhysical := fun c mem _ z fits =>
    (named_input ok c mem).symm ▸ calibratedInput_physical w hn ok c mem z fits

def IsCanonical {n} (w : World n) (withheld : List String) (m : WorldModel w withheld) : Prop :=
  (∀ z, m.targetOffset z = 0) ∧ ∀ c ∈ w.channels, m.calibrated c.name = calibratedInput w c

theorem exists_canonical {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String) (ok : ready w = true) :
    ∃ m : WorldModel w withheld, IsCanonical w withheld m :=
  ⟨worldModel w hn withheld ok,fun _ => rfl,fun c mem => named_input ok c mem⟩

theorem exists_worldModel {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String) (ok : ready w = true) :
    Nonempty (WorldModel w withheld) := ⟨worldModel w hn withheld ok⟩

#print axioms transfer_measurable
#print axioms calibratedInput_originalGraph
#print axioms calibratedInput_physical
#print axioms exists_canonical
#print axioms exists_worldModel
end
end SciCert.UQ.CoupledPosteriorCanonical
