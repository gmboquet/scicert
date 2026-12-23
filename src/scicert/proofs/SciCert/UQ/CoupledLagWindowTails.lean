import SciCert.UQ.CoupledLagWindowMeasure

/-! Independently integrate both strict tails of the registered clock difference
under the original fitted likelihood and the original prior density. -/
namespace SciCert.UQ.CoupledLagWindowTails

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain shift_value reverse_value)
open AffineEventIntegral (Plan strictPlan strictDomain strict_selected)
open CalibratedPosteriorMeasure (datedSupport)
open CalibratedPolygonPosterior (integrate)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (ageLag clocks orderLag?)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorMeasure (WorldModel registeredSensors)
open CoupledLagWindowMeasure (Bands MassesOn lagSet lagSet_measurable regional_masses)

private def integrationRegions (base : Region) : Plan → List Region
  | .zero => []
  | .whole => [base]
  | .clipped cut => [cut]

private def tailRegions (base : Region) (lag : Form) (window : Band) : List Region :=
  integrationRegions base (strictPlan base (lag.reverse.shift window.1)) ++
    integrationRegions base (strictPlan base (lag.shift (-window.2)))

private def replay {n} (w : World n) (base : Region) (lag : Form) (withheld : List String)
    (event window : Band) :=
  integrate (tailRegions base lag window) (base.integral []) (CalibratedPosteriorSensors.response w.target)
    event (registeredSensors w withheld) none

def worldMasses {n} (w : World n) (withheld : List String) (event : Band)
    (first second : String) (window : Band) : Option Bands := do
  let base ← CalibratedPosteriorStudy.physicalDomain w.box w.restrictions
  let lag ← (orderLag? w (some (first,second))).bind id
  let names := w.channels.map (·.name)
  if base.verified = true ∧ window.1 ≤ window.2 ∧ event.1 ≤ event.2 ∧
      withheld.Nodup ∧ ∀ name ∈ withheld, name ∈ names then
    let out ← replay w base lag withheld event window
    if out.geometry then return ⟨out.masses.evidence,out.masses.event,out.masses.complement⟩ else none
  else none

noncomputable section

private theorem plan_support (base : Region) (p : Plan) :
    datedSupport (integrationRegions base p) = p.selected base := by
  cases p <;> simp [integrationRegions,datedSupport,Plan.selected]

private theorem support_append (xs ys : List Region) :
    datedSupport (xs ++ ys) = datedSupport xs ∪ datedSupport ys := by
  induction xs with
  | nil => simp [datedSupport]
  | cons d ds ih => simp [datedSupport,ih,union_assoc]

private theorem plan_contained (base : Region) (f : Form) :
    ∀ d ∈ integrationRegions base (strictPlan base f), domain d.rows ⊆ domain base.rows := by
  dsimp only [strictPlan]
  split
  · simp [integrationRegions]
  · split
    · simp [integrationRegions]
    · simp [integrationRegions,Region.clip_subset]

private theorem plan_pairwise (base : Region) (p : Plan) :
    (integrationRegions base p).Pairwise (fun a b => AEDisjoint volume (domain a.rows) (domain b.rows)) := by
  cases p <;> simp [integrationRegions]

private theorem replay_sound {n} {w : World n} {withheld base out} (m : WorldModel w withheld)
    (hn : n = 1 ∨ n = 2) (a b : Clock) (event window : Band)
    (ordered : window.1 ≤ window.2)
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (verified : base.verified = true)
    (run : replay w base (ageLag n a b) withheld event window = some out)
    (geometry : out.geometry = true) :
    MassesOn m event (lagSet a b window)ᶜ ⟨out.masses.evidence,out.masses.event,out.masses.complement⟩ := by
  let lag := ageLag n a b
  let lower := lag.reverse.shift window.1
  let upper := lag.shift (-window.2)
  let left := integrationRegions base (strictPlan base lower)
  let right := integrationRegions base (strictPlan base upper)
  have hleft : datedSupport left =ᵐ[volume] strictDomain base lower := by
    rw [show left = integrationRegions base (strictPlan base lower) by rfl,plan_support]
    exact strict_selected base lower verified
  have hright : datedSupport right =ᵐ[volume] strictDomain base upper := by
    rw [show right = integrationRegions base (strictPlan base upper) by rfl,plan_support]
    exact strict_selected base upper verified
  have below (x : Fin 2 → ℝ) : 0 < lower.realValue x ↔ lag.realValue x < (window.1 : ℝ) := by
    change 0 < (lag.reverse.shift window.1).realValue x ↔ _
    rw [shift_value,reverse_value]
    exact ⟨by intro h; linarith,by intro h; linarith⟩
  have above (x : Fin 2 → ℝ) : 0 < upper.realValue x ↔ (window.2 : ℝ) < lag.realValue x := by
    change 0 < (lag.shift (-window.2)).realValue x ↔ _
    rw [shift_value,Rat.cast_neg]
    exact ⟨by intro h; linarith,by intro h; linarith⟩
  have sub : ∀ d ∈ left ++ right, domain d.rows ⊆ domain base.rows := by
    intro d used
    rcases List.mem_append.mp used with l | r
    · exact plan_contained base lower d l
    · exact plan_contained base upper d r
  have disjoint : (left ++ right).Pairwise (fun a b => AEDisjoint volume (domain a.rows) (domain b.rows)) := by
    refine List.pairwise_append.mpr ⟨plan_pairwise base _,plan_pairwise base _,?_⟩
    intro d hd e he
    change volume (domain d.rows ∩ domain e.rows) = 0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Filter.eventuallyEq_set.mp hleft,Filter.eventuallyEq_set.mp hright] with x hl hr
    rintro ⟨xd,xe⟩
    have low := (below x).mp (hl.mp ((CalibratedPosteriorMeasure.mem_datedSupport left x).mpr ⟨d,hd,xd⟩)).2
    have high := (above x).mp (hr.mp ((CalibratedPosteriorMeasure.mem_datedSupport right x).mpr ⟨e,he,xe⟩)).2
    exact (not_lt_of_ge (show (window.1 : ℝ) ≤ (window.2 : ℝ) by exact_mod_cast ordered)) (high.trans low)
  have source : datedSupport (left ++ right) =ᵐ[volume] (domain base.rows ∩ (clocks (n := n) ⁻¹' (lagSet a b window)ᶜ) : Set (Fin 2 → ℝ)) := by
    rw [support_append,Filter.eventuallyEq_set]
    filter_upwards [Filter.eventuallyEq_set.mp hleft,Filter.eventuallyEq_set.mp hright] with x hl hr
    change (x ∈ datedSupport left ∨ x ∈ datedSupport right) ↔ _
    rw [hl,hr]
    change ((x ∈ domain base.rows ∧ 0 < lower.realValue x) ∨
      (x ∈ domain base.rows ∧ 0 < upper.realValue x)) ↔
      (x ∈ domain base.rows ∧ ¬((window.1 : ℝ) ≤ b.value (clocks x : Fin n → ℝ) - a.value (clocks x : Fin n → ℝ) ∧
        b.value (clocks x : Fin n → ℝ) - a.value (clocks x : Fin n → ℝ) ≤ (window.2 : ℝ)))
    rw [below x,above x,show lag.realValue x = _ from CoupledPosteriorOriginals.original_lag_value hn a b x]
    constructor
    · rintro (⟨inside,low⟩ | ⟨inside,high⟩)
      · exact ⟨inside,fun band => not_lt_of_ge band.1 low⟩
      · exact ⟨inside,fun band => not_lt_of_ge band.2 high⟩
    · rintro ⟨inside,outside⟩
      by_cases reachesWindow : (window.1 : ℝ) ≤ b.value (clocks x : Fin n → ℝ) - a.value (clocks x : Fin n → ℝ)
      · exact Or.inr ⟨inside,lt_of_not_ge fun keepsWindow => outside ⟨reachesWindow,keepsWindow⟩⟩
      · exact Or.inl ⟨inside,lt_of_not_ge reachesWindow⟩
  exact regional_masses m hn event _ (lagSet_measurable n a b window).compl
    built verified (cuts := left ++ right) run geometry sub disjoint source

theorem named_world_masses {n} {w : World n} {withheld event first second window result}
    (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) (a b : Clock)
    (named : NamedClocks w first second a b)
    (run : worldMasses w withheld event first second window = some result) :
    MassesOn m event (lagSet a b window)ᶜ result := by
  unfold worldMasses at run
  obtain ⟨base,built,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨lag,selected,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨s,found,same⟩ := Option.bind_eq_some_iff.mp selected
  have hs : s = some lag := same
  rw [hs] at found
  obtain ⟨_,a',b',named',rfl⟩ := CoupledPosteriorPhysicalOrder.clock_pair found
  obtain ⟨c,d,hc,hd,_,_,rfl,rfl⟩ := named
  obtain ⟨e,f,he,hf,_,_,rfl,rfl⟩ := named'
  rw [hc] at he
  rw [hd] at hf
  cases Option.some.inj he
  cases Option.some.inj hf
  dsimp only at run
  split at run
  · rename_i valid
    obtain ⟨out,accepted,finish⟩ := Option.bind_eq_some_iff.mp run
    by_cases geom : out.geometry = true
    · have equal : Bands.mk out.masses.evidence out.masses.event out.masses.complement = result := by
        simpa [geom] using finish
      rw [← equal]
      exact replay_sound m hn _ _ event window valid.2.1 built valid.1 accepted geom
    · simp [geom] at finish
  · cases run

#print axioms named_world_masses

end
end SciCert.UQ.CoupledLagWindowTails
