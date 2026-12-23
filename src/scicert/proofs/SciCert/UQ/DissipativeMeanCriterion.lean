import SciCert.UQ.DissipativeWindowOriginals

/-! A registered accuracy criterion for the physical window mean in its
display unit. Strict separation is checked component by component, so a gap
between two allowed ranges can separate a criterion from the fitted set. -/
namespace SciCert.UQ.DissipativeMeanCriterion

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineProjection (Interval inside covers)

structure Criterion where
  unit : String
  acceptable : Interval
  maximumWidth : ℚ
  deriving DecidableEq

private def decode (req : Value) : Option (Value × Criterion) := do
  let .object raw := req | none
  let .string edition ← field? raw "format" | none
  let fixed := ["format","model_digest","target_id","steps","window","criterion"]
  let isIntervention := edition == "scicert-dissipative-window-mean-request/6"
  let fields ← object? (if isIntervention then fixed ++ ["intervention"] else fixed) req
  let baseEdition ←
    if edition == "scicert-dissipative-window-mean-request/2" then
      some "scicert-dissipative-window-mean-request/1"
    else if edition == "scicert-dissipative-window-mean-request/4" then
      some "scicert-dissipative-window-mean-request/3"
    else if isIntervention then
      some "scicert-dissipative-window-mean-request/5"
    else none
  let .string wrapper ← field? fields "model_digest" | none
  let target ← AffineMeasurementOriginals.label? (← field? fields "target_id")
  let steps ← field? fields "steps"
  let dates ← object? ["lower","time_datum","time_unit","upper"] (← field? fields "window")
  let window : Value := .object [("lower",← field? dates "lower"),("time_datum",← field? dates "time_datum"),
    ("time_unit",← field? dates "time_unit"),("upper",← field? dates "upper")]
  let change ←
    if isIntervention then do
      let v ← field? fields "intervention"
      pure [("intervention",v)]
    else pure []
  let base : Value := .object ([("format",.string baseEdition)] ++ change ++
    [("model_digest",.string wrapper),("steps",steps),("target_id",.string target),("window",window)])
  let _ ← DissipativeWindowOriginals.readWindow base wrapper target
  let c ← object? ["unit","acceptable","maximum_width"] (← field? fields "criterion")
  let unit ← AffineMeasurementOriginals.label? (← field? c "unit")
  let .array [lower,upper] ← field? c "acceptable" | none
  let lo ← rational? 256 lower
  let hi ← rational? 256 upper
  let width ← rational? 256 (← field? c "maximum_width")
  guard (lo ≤ hi ∧ 0 ≤ width)
  return (base,⟨unit,(lo,hi),width⟩)

/-- Preserve the original model, target, steps, clock, and date literals in the
canonical field order of the independently replayed window request. -/
def baseRequest (req : Value) : Option Value := (decode req).map Prod.fst

def readCriterion (req : Value) (unit : String) : Option Criterion := do
  let (_,c) ← decode req
  guard (c.unit = unit)
  return c

/-- An inclusive acceptable range and inclusive maximum displayed width. -/
def fits (c : Criterion) (display : Interval) : Bool :=
  decide (c.acceptable.1 ≤ display.1 ∧ display.2 ≤ c.acceptable.2 ∧
          display.2 - display.1 ≤ c.maximumWidth)

private def apart (c : Criterion) (scale offset : ℚ) (b : Interval) : Bool :=
  decide ((b.2-offset)/scale < c.acceptable.1 ∨ c.acceptable.2 < (b.1-offset)/scale)

def separated (c : Criterion) (scale offset : ℚ) (bands : List Interval) : Bool :=
  bands.all (apart c scale offset)

theorem fits_sound (c : Criterion) (display : Interval) (ok : fits c display = true)
    (v : ℝ) (hv : inside v display) :
    inside v c.acceptable ∧ display.2-display.1 ≤ c.maximumWidth := by
  unfold fits at ok
  obtain ⟨lo,hi,width⟩ := of_decide_eq_true ok
  have lower : (c.acceptable.1 : ℝ) ≤ display.1 := by exact_mod_cast lo
  have upper : (display.2 : ℝ) ≤ c.acceptable.2 := by exact_mod_cast hi
  exact ⟨⟨lower.trans hv.1,hv.2.trans upper⟩,width⟩

private theorem apart_sound (c : Criterion) (scale offset : ℚ) (b : Interval)
    (hs : 0 < scale) (ok : apart c scale offset b = true) (v : ℝ) (hv : inside v b) :
    ¬ inside ((v-(offset : ℝ))/(scale : ℝ)) c.acceptable := by
  have positive : (0:ℝ) < scale := by exact_mod_cast hs
  unfold apart at ok
  intro acceptable
  rcases of_decide_eq_true ok with before | after
  · have upper : ((b.2:ℝ)-offset)/(scale:ℝ) < c.acceptable.1 := by exact_mod_cast before
    have le := div_le_div_of_nonneg_right (sub_le_sub_right hv.2 (offset:ℝ)) positive.le
    exact (not_lt_of_ge acceptable.1) (le.trans_lt upper)
  · have lower : (c.acceptable.2:ℝ) < ((b.1:ℝ)-offset)/(scale:ℝ) := by exact_mod_cast after
    have le := div_le_div_of_nonneg_right (sub_le_sub_right hv.1 (offset:ℝ)) positive.le
    exact (not_lt_of_ge acceptable.2) (lower.trans_le le)

theorem separated_sound (c : Criterion) (scale offset : ℚ) (bands : List Interval)
    (hs : 0 < scale) (ok : separated c scale offset bands = true) (v : ℝ) (hv : covers v bands) :
    ¬ inside ((v-(offset : ℝ))/(scale : ℝ)) c.acceptable := by
  revert ok hv
  induction bands with
  | nil => intro _ impossible; exact False.elim impossible
  | cons b rest ih =>
    intro ok hv
    change (apart c scale offset b && separated c scale offset rest) = true at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    rcases hv with here | later
    · exact apart_sound c scale offset b hs head v here
    · exact ih tail later

#print axioms fits_sound
#print axioms separated_sound

end SciCert.UQ.DissipativeMeanCriterion
