import SciCert.UQ.CoupledPosteriorCanonical
import SciCert.UQ.CalibratedPosteriorBounds

/-! Unweighted likelihood masses for one original calibration and history.
The fitted instruments, target and complement use the same physical model
and the same normalized nuisance prior. -/
namespace SciCert.UQ.CalibrationMixtureCells

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals integrateWorld clocks)
open CoupledPosteriorMeasure (WorldModel)

/-- An actual triple of integrals for one joint calibration/history cell. -/
def Original {n} (source : Option (World n)) (name pin : String) (event : Band) (withheld : List String)
    (e a b : ℝ) : Prop :=
  ∃ w, source = some w ∧ ∃ row, integrateWorld name pin w event withheld none = some row ∧
    ∃ m : WorldModel w withheld, e = m.evidence row.base ∧
      a = m.eventMass row.base event ∧ b = m.complementMass row.base event

def checked {n} (source : Option (World n)) (name pin : String) (event : Band) (withheld : List String)
    (evidence part other : Band) : Bool :=
  match source with
  | none => false
  | some w =>
    match integrateWorld name pin w event withheld none with
    | none => false
    | some row => CoupledPosteriorCanonical.ready w && (row.integral.geometry && decide
      (row.integral.masses.evidence = evidence ∧ row.integral.masses.event = part ∧
       row.integral.masses.complement = other ∧ 0 ≤ evidence.1 ∧ 0 ≤ part.1 ∧ 0 ≤ other.1))

structure Certified {n} (source : Option (World n)) (name pin : String) (event : Band)
    (withheld : List String) (evidence part other : Band) : Prop where
  canonical : ∃ w, source = some w ∧ ∃ row, integrateWorld name pin w event withheld none = some row ∧
    ∃ m : WorldModel w withheld, CoupledPosteriorCanonical.IsCanonical w withheld m
  prior : ∀ w, source = some w → ∀ row, integrateWorld name pin w event withheld none = some row →
    CalibratedPosteriorMeasure.uniformPrior row.base Set.univ = 1 ∧
    MeasureTheory.Measure.map (clocks (n := n)) (CalibratedPosteriorMeasure.uniformPrior row.base) =
      CoupledPosteriorPrior.originalPrior w
  bounds : ∀ e a b, Original source name pin event withheld e a b →
    MassBound evidence e ∧ MassBound part a ∧ MassBound other b ∧ e = a + b

theorem Certified.exists_original {n} {source : Option (World n)} {name pin event withheld evidence part other}
    (h : Certified source name pin event withheld evidence part other) :
    ∃ e a b, Original source name pin event withheld e a b := by
  obtain ⟨w,hw,row,run,m,_⟩ := h.canonical
  exact ⟨_,_,_,w,hw,row,run,m,rfl,rfl,rfl⟩

/-- Recover the original physical integral and all three reported bands from
a single original-world replay, before applying any calibration/history weights. -/
theorem certify {n} (source : Option (World n)) (hn : n = 1 ∨ n = 2)
    (name pin : String) (event : Band) (withheld : List String) (evidence part other : Band)
    (ok : checked source name pin event withheld evidence part other = true) :
    Certified source name pin event withheld evidence part other := by
  cases source with
  | none => simp [checked] at ok
  | some w =>
    cases run : integrateWorld name pin w event withheld none with
    | none => simp [checked,run] at ok
    | some row =>
      simp only [checked,run,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨ready,geometry,eqE,eqA,eqB,lowerE,lowerA,lowerB⟩ := ok
      have eventEq := (CoupledPosteriorMeasure.replay_inputs name pin event none run).2.1
      constructor
      · exact ⟨w,rfl,row,run,CoupledPosteriorCanonical.exists_canonical w hn withheld ready⟩
      · intro source hw recovered same
        have hs : source = w := (Option.some.inj hw).symm
        subst source
        have hr : recovered = row := Option.some.inj (same.symm.trans run)
        subst recovered
        exact ⟨CoupledPosteriorMeasure.original_prior_probability w name pin event withheld none run geometry,
          CoupledPosteriorMeasure.original_prior_map w hn name pin event withheld none run⟩
      · rintro e a b ⟨source,hw,recovered,same,m,he,ha,hb⟩
        have hs : source = w := (Option.some.inj hw).symm
        subst source
        have hr : recovered = row := Option.some.inj (same.symm.trans run)
        subst recovered
        have enclosed := CoupledPosteriorMeasure.original_world_masses w hn name pin event withheld none m run geometry
        have combined := CoupledPosteriorMeasure.original_evidence_partition w hn name pin event withheld none m run geometry
        have eIn : ProxyCalibration.inside evidence (m.evidence row.base) := by
          simpa only [eqE] using enclosed.1
        have aIn : ProxyCalibration.inside part (m.eventMass row.base event) := by
          simpa only [eqA,eventEq] using enclosed.2.1
        have bIn : ProxyCalibration.inside other (m.complementMass row.base event) := by
          simpa only [eqB,eventEq] using enclosed.2.2
        rw [he,ha,hb]
        exact ⟨⟨lowerE,eIn.1,eIn.2⟩,⟨lowerA,aIn.1,aIn.2⟩,⟨lowerB,bIn.1,bIn.2⟩,
          by simpa only [eventEq] using combined⟩

#print axioms certify
#print axioms Certified.exists_original
end SciCert.UQ.CalibrationMixtureCells
