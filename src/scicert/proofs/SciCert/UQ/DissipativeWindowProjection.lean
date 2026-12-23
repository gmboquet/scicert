import SciCert.UQ.CoupledHistoryErrors
import SciCert.UQ.DissipativeWindowOriginals
import SciCert.UQ.CalibratedWorldUnion

/-! Project a finite-window observable through the original shared instrument
constraints and convert its outer hull into the registered display chart. -/
namespace SciCert.UQ.DissipativeWindowProjection

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineProjection (Interval covers inside)
open CoupledHistoryOriginals (World Channel)
open DissipativeWindowOriginals (Window actualMean)
open ContinuousForwardOriginals (Form)

def fitRequest (pin target : String) (steps : Nat) : Value :=
  .object [("format",.string "scicert-coupled-history-set-request/2"),("model_digest",.string pin),
    ("steps",.integer (Int.ofNat steps)),("target_id",.string target)]

def displayChart (docs : List (String × Value)) (pin target : String) : Option (String × ℚ × ℚ) := do
  let .object model ← docs.lookup pin | none
  literal? target (← field? model "target_id")
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? model "target_coordinate")
  let label ← AffineMeasurementOriginals.label? (← field? coord "display_unit")
  let u ← MeasureSource.unit? 256 (← field? coord "chart")
  return (label,u.scale,u.offset)

abbrev ReadingError := CoupledHistoryErrors.ReadingError
abbrev readingErrors {n} (w : World n) := CoupledHistoryErrors.readingErrors w

def possibleObservable {n} (source : Option (World n)) (fit : Bool)
    (observable : (w : World n) → (Fin n → ℝ) → (ℝ → Fin w.states.length → ℝ) → ℝ) (v : ℝ) : Prop :=
  ∃ w, source = some w ∧ ∃ z Y y, w.realizableAt fit z Y y ∧ v = observable w z Y

abbrev possible {n} (source : Option (World n)) (win : Window) (fit : Bool) (v : ℝ) : Prop :=
  possibleObservable source fit (fun w _ Y => actualMean w win Y) v

def project {n} (w : World n) (fit : Bool) (form : Form) (radius : ℚ) (tree : CalibratedProjection.Tree) :=
  CalibratedProjection.check n w.prior form.base form.coefficients radius (if fit then w.sensors else []) tree

theorem project_observable {n} (source : Option (World n)) (fit : Bool)
    (observable : (w : World n) → (Fin n → ℝ) → (ℝ → Fin w.states.length → ℝ) → ℝ)
    (form : Form) (radius : ℚ) (tree : CalibratedProjection.Tree) (bands : List Interval)
    (positive : 0 ≤ radius)
    (computed : source.bind (fun w => project w fit form radius tree) = some bands)
    (estimate : ∀ w, source = some w → ∀ z Y y, w.realizableAt fit z Y y →
      |observable w z Y - form.value z| ≤ (radius : ℝ))
    (v : ℝ) : possibleObservable source fit observable v → covers v bands := by
  rintro ⟨w, hw, z, Y, y, real, rfl⟩
  have checked : project w fit form radius tree = some bands := by simpa only [hw,Option.bind_some] using computed
  apply (CalibratedProjection.check_iff checked positive _).mpr
  refine ⟨z,⟨real.1,?_⟩,estimate w hw z Y y real⟩
  cases fit with
  | false => simp
  | true =>
    intro s hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show s ∈ w.channels.map Channel.sensor from hs)
    exact c.enclosed z Y (w.in_box z real.1) real.2.1 (real.2.2.1 rfl c hc)

theorem project_mean {n} (source : Option (World n)) (win : Window) (fit : Bool)
    (form : Form) (radius : ℚ) (tree : CalibratedProjection.Tree) (bands : List Interval)
    (positive : 0 ≤ radius)
    (computed : source.bind (fun w => project w fit form radius tree) = some bands)
    (estimate : ∀ w, source = some w → ∀ z Y y, w.realizableAt fit z Y y →
      |actualMean w win Y - form.value z| ≤ (radius : ℝ))
    (v : ℝ) : possible source win fit v → covers v bands :=
  project_observable source fit (fun w _ Y => actualMean w win Y) form radius tree bands positive computed estimate v

/-- Hull is undefined for an empty family. Disconnected components are kept separately. -/
def hull : List Interval → Option Interval
  | [] => none
  | b :: rest => some (match hull rest with
    | none => b
    | some r => (min b.1 r.1,max b.2 r.2))

private theorem hull_contains (bs : List Interval) (v : ℝ) (hv : covers v bs) :
    ∃ h, hull bs = some h ∧ inside v h := by
  induction bs with
  | nil => cases hv
  | cons b rest ih =>
    rcases hv with first | later
    · cases h : hull rest with
      | none => exact ⟨b,by simp [hull,h],first⟩
      | some r =>
        refine ⟨(min b.1 r.1,max b.2 r.2),by simp [hull,h],?_,?_⟩
        · exact (by exact_mod_cast min_le_left b.1 r.1 : ((min b.1 r.1 : ℚ) : ℝ) ≤ b.1).trans first.1
        · exact first.2.trans (by exact_mod_cast le_max_left b.2 r.2)
    · obtain ⟨r,hr,lower,upper⟩ := ih later
      refine ⟨(min b.1 r.1,max b.2 r.2),by simp [hull,hr],?_,?_⟩
      · exact (by exact_mod_cast min_le_right b.1 r.1 : ((min b.1 r.1 : ℚ) : ℝ) ≤ r.1).trans lower
      · exact upper.trans (by exact_mod_cast le_max_right b.2 r.2)

def displayHull (scale offset : ℚ) (bs : List Interval) : Option Interval :=
  (hull bs).map fun h => ((h.1-offset)/scale,(h.2-offset)/scale)

theorem display_encloses (scale offset : ℚ) (positive : 0 < scale) (bs : List Interval)
    (v : ℝ) (hv : covers v bs) :
    ∃ band, displayHull scale offset bs = some band ∧ inside ((v-offset)/scale) band := by
  obtain ⟨b,hb,lo,hi⟩ := hull_contains bs v hv
  refine ⟨((b.1-offset)/scale,(b.2-offset)/scale), by simp [displayHull,hb], ?_⟩
  have hs : 0 ≤ (scale : ℝ) := by exact_mod_cast positive.le
  simp only [inside,Rat.cast_div,Rat.cast_sub]
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right lo _) hs,
         div_le_div_of_nonneg_right (sub_le_sub_right hi _) hs⟩

#print axioms project_observable
#print axioms project_mean
#print axioms display_encloses
end SciCert.UQ.DissipativeWindowProjection
