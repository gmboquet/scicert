import SciCert.UQ.CoupledFirstHit
import SciCert.UQ.CoupledSubwindowOriginals
import SciCert.UQ.DissipativeWindowProjection

/-! Original dated threshold registration and zero-radius endpoint projection
through the common calibrated physical fit. -/
namespace SciCert.UQ.CoupledThresholdOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open CoupledHistoryOriginals (World Channel)
open ContinuousForwardOriginals (Form)
open CoupledFirstHit (Row Paths endpoint NominalBounds)
open DissipativeWindowOriginals (Window)

structure Guard where
  above : Bool
  threshold : ℚ
  unit : String
  deriving DecidableEq

private def packet (request : Value) : Option (Value × Guard) := do
  let f ← object? ["format","model_digest","target_id","steps","window","guard"] request
  literal? "scicert-coupled-threshold-passage-request/1" (← field? f "format")
  let g ← object? ["direction","threshold","unit"] (← field? f "guard")
  let .string direction ← field? g "direction" | none
  guard (direction = "at-or-above" ∨ direction = "at-or-below")
  let value ← rational? 256 (← field? g "threshold")
  let label ← AffineMeasurementOriginals.label? (← field? g "unit")
  let base := Value.object [("format",.string "scicert-coupled-horizon-mean-request/2"),
    ("model_digest",← field? f "model_digest"),("steps",← field? f "steps"),
    ("target_id",← field? f "target_id"),("window",← field? f "window")]
  return (base,⟨direction == "at-or-above",value,label⟩)

def readWindow (req : Value) (wrapper target : String) : Option (Nat × Window) := do
  CoupledSubwindowOriginals.readWindow (← packet req).1 wrapper target

def setRequest? (req : Value) : Option Value := do
  CoupledSubwindowOriginals.setRequest? (← packet req).1

def readGuard (req : Value) (chart : String × ℚ × ℚ) : Option (Guard × ℚ) := do
  let g := (← packet req).2
  guard (g.unit = chart.1 ∧ 0 < chart.2.1)
  return (g,chart.2.1*g.threshold + chart.2.2)

def projection {n} (w : World n) (f : Form) (tree : CalibratedProjection.Tree) :
    Option (ℚ × ℚ) := do
  let ranges ← CalibratedProjection.check n w.prior f.base f.coefficients 0 w.sensors tree
  DissipativeWindowProjection.displayHull 1 0 ranges

def Bounded {n} (w : World n) (f : Form) (band : ℚ × ℚ) : Prop :=
  ∀ z Y, Paths w true z Y → ProxyCalibration.inside band (f.value z)

theorem projected {n} (w : World n) (f : Form) (tree : CalibratedProjection.Tree)
    (band : ℚ × ℚ) (checked : projection w f tree = some band) : Bounded w f band := by
  intro z Y path
  obtain ⟨prior,flow,readings⟩ := path
  have fits : CalibratedProjection.nominalFits n w.prior w.sensors z := by
    refine ⟨prior,?_⟩
    intro s hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show s ∈ w.channels.map Channel.sensor from hs)
    exact c.enclosed z Y (w.in_box z prior) flow ((c.compatible_iff_original z Y).mpr (readings rfl c hc))
  cases result : CalibratedProjection.check n w.prior f.base f.coefficients 0 w.sensors tree with
  | none => simp [projection,result] at checked
  | some ranges =>
    have extent : DissipativeWindowProjection.displayHull 1 0 ranges = some band := by
      simpa only [projection,result,Option.bind_some] using checked
    have cov := (CalibratedProjection.check_iff result (by norm_num) (f.value z)).mpr
      ⟨z,fits,by simp [Form.value, AffineProjection.value]⟩
    obtain ⟨v,hv,contained⟩ := DissipativeWindowProjection.display_encloses 1 0 (by norm_num) ranges _ cov
    have eq : v = band := Option.some.inj (hv.symm.trans extent)
    subst v
    simpa [ProxyCalibration.inside,AffineProjection.inside] using contained

def RowBounds {n} (w : World n) (r : Row) : Prop :=
  Bounded w (endpoint w r r.start) r.nominalStart ∧ Bounded w (endpoint w r r.finish) r.nominalEnd

def Every {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a ∧ Every P as

theorem every_mem {α : Type} {P : α → Prop} {as : List α} (each : Every P as) :
    ∀ a ∈ as, P a := by
  induction as with
  | nil => simp
  | cons a rest ih =>
    intro b member
    rcases List.mem_cons.mp member with rfl | h
    · exact each.1
    · exact ih each.2 _ h

theorem nominal_bounds {n} (w : World n) (rows : List Row) (h : Every (RowBounds w) rows) :
    NominalBounds w true rows := by
  intro row member z Y fit
  have bounds := every_mem h row member
  exact ⟨bounds.1 z Y fit,bounds.2 z Y fit⟩

structure Point where
  form : Form
  band : ℚ × ℚ
  tree : CalibratedProjection.Tree

private def attached {n} (w : World n) (r : Row) (p q : Point) : Prop :=
  endpoint w r r.start = p.form ∧ r.nominalStart = p.band ∧
    endpoint w r r.finish = q.form ∧ r.nominalEnd = q.band

private instance {n} (w : World n) (r : Row) (p q : Point) : Decidable (attached w r p q) := by
  unfold attached
  infer_instance

private def links {n} (w : World n) : List Row → List Point → Bool
  | [], [_] => true
  | r :: rs, p :: q :: ps => decide (attached w r p q) && links w rs (q :: ps)
  | _, _ => false

def checkedEndpoints {n} (w : World n) (rs : List Row) (ps : List Point) : Bool :=
  ps.all (fun p => decide (projection w p.form p.tree = some p.band)) && links w rs ps

-- A shared mesh node uses the same projection certificate on its two adjacent rows.
theorem endpoints_sound {n} (w : World n) (rs : List Row) (ps : List Point)
    (checked : checkedEndpoints w rs ps = true) : NominalBounds w true rs := by
  obtain ⟨points,connected⟩ := Bool.and_eq_true_iff.mp checked
  apply nominal_bounds
  have bounds (p : Point) (hp : p ∈ ps) : Bounded w p.form p.band :=
    projected w p.form p.tree p.band (of_decide_eq_true ((List.all_eq_true.mp points) p hp))
  clear points checked
  induction rs generalizing ps with
  | nil => trivial
  | cons r rs ih =>
    cases ps with
    | nil => simp [links] at connected
    | cons p rest =>
      cases rest with
      | nil => simp [links] at connected
      | cons q ps =>
        obtain ⟨link,tail⟩ := Bool.and_eq_true_iff.mp connected
        obtain ⟨left,leftBand,right,rightBand⟩ := of_decide_eq_true link
        refine ⟨⟨?_,?_⟩,ih (q :: ps) tail (fun a ha => bounds a (List.mem_cons_of_mem _ ha))⟩
        · simpa only [left,leftBand] using bounds p (List.Mem.head _)
        · simpa only [right,rightBand] using bounds q (List.mem_cons_of_mem _ (List.Mem.head _))

#print axioms projected
#print axioms nominal_bounds
#print axioms endpoints_sound
end SciCert.UQ.CoupledThresholdOriginals
