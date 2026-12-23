import SciCert.Statistics.StagedContinuousPhases

/-! Checked affine outputs of a staged branch. Sparse wire weights are
resolved against the derived row roles before an endpoint or contradiction
can describe the cell. -/
namespace SciCert.Statistics.StagedContinuousProjection

open SciCert.Wire SciCert.Wire.Fields
open AffineFeasibility (DualOK dual_sound entry)
open ContinuousForwardOriginals (Form)
open StagedContinuousStudy (Band NamedRow)
open StagedContinuousCell (Endpoint Support FormCoefficients)
open StagedContinuousPhases (FitsNamed fits_named_iff)
open scoped BigOperators

private def certificateNumber := rational? 32768

private def text? : Value → Option String
  | .string s => some s
  | _ => none

def readPoint (axes : List String) (raw : Value) : Option (List ℚ) := do
  let fields ← object? axes raw
  axes.mapM fun axis => do
    certificateNumber (← field? fields axis)

def readWeights (rows : List NamedRow) (raw : Value) : Option (List ℚ) := do
  let roles := rows.map NamedRow.role
  guard roles.Nodup
  let supplied ← array? (fun value => do
    let item ← object? ["constraint", "weight"] value
    let role ← array? text? (← field? item "constraint")
    guard (roles.contains role)
    let weight ← certificateNumber (← field? item "weight")
    guard (0 < weight)
    return (role, weight)) raw
  guard ((supplied.map Prod.fst).Nodup)
  return roles.map fun role => (supplied.lookup role).getD 0

private def endpoint? (axes : List String) (rows : List NamedRow) (raw : Value) : Option Endpoint := do
  let fields ← object? ["value", "nuisance", "multipliers"] raw
  let value ← certificateNumber (← field? fields "value")
  let point ← readPoint axes (← field? fields "nuisance")
  let weights ← readWeights rows (← field? fields "multipliers")
  return ⟨value, point, weights⟩

private def extrema? (axes : List String) (rows : List NamedRow) (raw : Value) :
    Option (Endpoint × Endpoint) := do
  let fields ← object? ["lower", "upper"] raw
  let lower ← endpoint? axes rows (← field? fields "lower")
  let upper ← endpoint? axes rows (← field? fields "upper")
  guard (lower.value ≤ upper.value)
  return (lower, upper)

def readSupport (axes : List String) (rows : List NamedRow) (raw : Value) : Option Support :=
  match raw with
  | .null => some .fixed
  | other => do
    let (lower, upper) ← extrema? axes rows other
    return .extrema lower upper

inductive Projection where
  | excluded (weights : List ℚ)
  | image (lower upper : Endpoint)

def readProjection (axes : List String) (rows : List NamedRow) (target contradiction : Value) :
    Option Projection := do
  match target, contradiction with
  | .null, .array terms => return .excluded (← readWeights rows (.array terms))
  | .object fields, .null =>
    let (lower, upper) ← extrema? axes rows (.object fields)
    return .image lower upper
  | _, _ => none

def Projection.intervals : Projection → List Band
  | .excluded _ => []
  | .image lo hi => [(lo.value, hi.value)]

def Projection.Checked (projection : Projection) (d : Nat) (rows : List NamedRow) (objective : Form) : Prop :=
  match projection with
  | .excluded weights => DualOK d (rows.map NamedRow.row) weights
  | .image lo hi =>
    (Support.extrema lo hi).Checked d (rows.map NamedRow.row) objective

instance (c : Projection) (d : Nat) (rows : List NamedRow) (f : Form) : Decidable (c.Checked d rows f) := by
  cases c <;> unfold Projection.Checked <;> infer_instance

def Attains {d : Nat} (rows : List NamedRow) (objective : Form) (y : ℝ) : Prop :=
  ∃ x : Fin d → ℝ, FitsNamed rows x ∧ objective.value x = y

theorem projection_iff {d : Nat} {rows : List NamedRow} {objective : Form} {c : Projection}
    (h : c.Checked d rows objective) (y : ℝ) :
    Attains (d := d) rows objective y ↔ AffineProjection.covers y c.intervals := by
  cases c with
  | excluded weights =>
    change DualOK d (rows.map NamedRow.row) weights at h
    constructor
    · rintro ⟨x, feasible, _⟩
      exact (dual_sound h ⟨x, (fits_named_iff rows x).mpr feasible⟩).elim
    · exact False.elim
  | image lo hi =>
    obtain ⟨a, b⟩ := h
    have same (x : Fin d → ℝ) :
        AffineProjection.value d objective.base (FormCoefficients d objective) x = objective.value x := by
      simp only [AffineProjection.value, Form.value, FormCoefficients, entry,
        List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]
    simpa only [Attains, same, fits_named_iff, Projection.intervals, AffineProjection.covers,
      AffineProjection.inside, or_false] using AffineProjection.range_exact a b y

structure CellReport where
  prior : List NamedRow
  conditioned : List NamedRow
  objective : Form
  priorProjection : Projection
  conditionedProjection : Projection

def CellReport.rows (c : CellReport) (conditioned : Bool) : List NamedRow :=
  if conditioned then c.conditioned else c.prior

def CellReport.projection (c : CellReport) (conditioned : Bool) : Projection :=
  if conditioned then c.conditionedProjection else c.priorProjection

def intervals (cells : List CellReport) (conditioned : Bool) : List Band :=
  AffineProjection.normalize (cells.flatMap fun cell => (cell.projection conditioned).intervals)

theorem intervals_iff {d : Nat} (cells : List CellReport) (conditioned : Bool)
    (checked : ∀ c ∈ cells, (c.projection conditioned).Checked d (c.rows conditioned) c.objective) (y : ℝ) :
    (∃ c ∈ cells, Attains (d := d) (c.rows conditioned) c.objective y) ↔
      AffineProjection.covers y (intervals cells conditioned) := by
  unfold intervals
  rw [AffineProjection.covers_normalize, AffineProjection.covers_iff_member]
  constructor
  · rintro ⟨cell, member, value⟩
    obtain ⟨band, inCell, inside⟩ := (AffineProjection.covers_iff_member _ _).mp
      ((projection_iff (checked cell member) y).mp value)
    exact ⟨band, List.mem_flatMap.mpr ⟨cell, member, inCell⟩, inside⟩
  · rintro ⟨band, inUnion, inside⟩
    obtain ⟨cell, member, inCell⟩ := List.mem_flatMap.mp inUnion
    exact ⟨cell, member, (projection_iff (checked cell member) y).mpr
      ((AffineProjection.covers_iff_member _ _).mpr ⟨band, inCell, inside⟩)⟩

#print axioms projection_iff
#print axioms intervals_iff
end SciCert.Statistics.StagedContinuousProjection
