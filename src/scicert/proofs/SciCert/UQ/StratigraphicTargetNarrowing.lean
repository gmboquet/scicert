import SciCert.UQ.StratigraphicClosedTarget
import SciCert.UQ.CalibratedWorldUnion

/-! Compare closed targets before and after a signed reading on one dated
phase. A strict contraction needs a baseline attainable value outside the
entire updated outer union. -/
namespace SciCert.UQ.StratigraphicTargetNarrowing

open AffinePolygonMoments (Band)
open SciCert.Statistics.AffineProjection (covers)
open StratigraphicClosedReadingSupport (sensors)
open StratigraphicClosedTarget (Bracket Reports Point Readings Admissible Attainable Encloses FamilyEncloses aggregate)
open StratigraphicPosteriorOriginals (Reconstruction)
open StratigraphicReadingUpdate (Replay roster)

def baseline (r : Replay) : Replay := {r with samples := []}

private theorem baseline_sensor {r : Replay} {s} (member : s ∈ sensors (baseline r)) :
    s ∈ sensors r := by
  have fitted : s ∈ r.world.registered.filter CalibratedPolygonPosterior.Sensor.fitted := by
    simpa [sensors,baseline,roster] using member
  exact List.mem_append.mpr (Or.inr fitted)

theorem baseline_admissible {r : Replay} {readings : Readings} {target : Point → ℝ}
    (admissible : Admissible r readings target) : Admissible (baseline r) readings target := by
  intro region member x dated
  obtain ⟨physical,targetError⟩ := admissible region member x dated
  exact ⟨fun s used => physical s (baseline_sensor used),targetError⟩

theorem subset {r : Replay} {readings : Readings} {target : Point → ℝ} {y : ℝ}
    (retained : Attainable r readings target y) : Attainable (baseline r) readings target y := by
  obtain ⟨region,member,x,dated,fits,value⟩ := retained
  exact ⟨region,member,x,dated,fun s used => fits s (baseline_sensor used),value⟩

private def contains (bands : List Band) (value : ℚ) : Bool :=
  bands.any fun band => decide (band.1 ≤ value ∧ value ≤ band.2)

private theorem contains_iff (bands : List Band) (value : ℚ) :
    contains bands value = true ↔ covers (value : ℝ) bands := by
  rw [ProxyPrediction.covers_iff]
  constructor
  · intro checked
    obtain ⟨band,member,within⟩ := List.any_eq_true.mp checked
    obtain ⟨lo,hi⟩ : band.1 ≤ value ∧ value ≤ band.2 := of_decide_eq_true within
    exact ⟨band,member,by exact_mod_cast lo,by exact_mod_cast hi⟩
  · rintro ⟨band,member,lo,hi⟩
    exact List.any_eq_true.mpr ⟨band,member,decide_eq_true ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩⟩

inductive Decision where
  | baselineEmpty
  | narrowed (excluded : ℚ)
  | unchanged
  | unresolved

def Decision.checked (before after : Bracket) : Decision → Bool
  | .baselineEmpty => before.upper.isEmpty
  | .narrowed excluded => contains before.lower excluded && !contains after.upper excluded
  | .unchanged => CalibratedWorldUnion.contained before.upper after.lower
  | .unresolved => true

def Decision.Meaning (before after : ℝ → Prop) : Decision → Prop
  | .baselineEmpty => ∀ y, ¬ before y
  | .narrowed excluded => before (excluded : ℝ) ∧ ¬ after (excluded : ℝ)
  | .unchanged => ∀ y, before y ↔ after y
  | .unresolved => True

theorem decision_sound {before after : Bracket} {old new : ℝ → Prop} {d : Decision}
    (checked : d.checked before after = true) (fitted : Encloses before old) (updated : Encloses after new)
    (narrowing : ∀ y, new y → old y) : d.Meaning old new := by
  cases d with
  | unresolved => trivial
  | baselineEmpty =>
    intro y h
    have empty : before.upper = [] := by simpa [Decision.checked] using checked
    simpa [empty,covers] using fitted.2 y h
  | narrowed excluded =>
    obtain ⟨prior,outside⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨fitted.1 _ ((contains_iff _ _).mp prior),?_⟩
    intro h
    have covered := (contains_iff _ _).mpr (updated.2 _ h)
    simp [covered] at outside
  | unchanged =>
    intro y
    exact ⟨fun h => updated.1 y (CalibratedWorldUnion.contained_sound _ _ checked y (fitted.2 y h)),narrowing y⟩

def Sound (s : Reconstruction) (released : StratigraphicReadingScore.Readings) (phase : Bool)
    (rows : List Replay) (before after : Reports) (decision : Decision) : Prop :=
  (∀ r ∈ rows, r.Original s released phase) ∧
  ∀ (readings : Replay → Readings) (targets : Replay → Point → ℝ),
    (∀ r ∈ rows, Admissible r (readings r) (targets r)) →
    let old := fun y => ∃ r ∈ rows, Attainable (baseline r) (readings r) (targets r) y
    let new := fun y => ∃ r ∈ rows, Attainable r (readings r) (targets r) y
    FamilyEncloses baseline rows before readings targets ∧
    FamilyEncloses id rows after readings targets ∧
    (∀ y, new y → old y) ∧ decision.Meaning old new

theorem sound {s released phase rows before after decision}
    (opened : StratigraphicReadingUpdate.replay s released phase = some rows)
    (fitted : StratigraphicClosedTarget.checked (rows.map baseline) before = true)
    (updated : StratigraphicClosedTarget.checked rows after = true)
    (checked : decision.checked (aggregate before) (aggregate after) = true) :
    Sound s released phase rows before after decision := by
  refine ⟨fun _ used => StratigraphicReadingUpdate.original opened used,?_⟩
  intro readings targets actual
  have old := StratigraphicClosedTarget.mapped_encloses baseline fitted readings targets
    (fun r used => baseline_admissible (actual r used))
  have new := StratigraphicClosedTarget.mapped_encloses id (by simpa using updated) readings targets actual
  have inclusion (y : ℝ) (used : ∃ r ∈ rows, Attainable r (readings r) (targets r) y) :
      ∃ r ∈ rows, Attainable (baseline r) (readings r) (targets r) y := by
    obtain ⟨r,member,retained⟩ := used
    exact ⟨r,member,subset retained⟩
  exact ⟨old,new,inclusion,decision_sound checked old.2 new.2 inclusion⟩

#print axioms subset
#print axioms decision_sound
#print axioms sound
end SciCert.UQ.StratigraphicTargetNarrowing
