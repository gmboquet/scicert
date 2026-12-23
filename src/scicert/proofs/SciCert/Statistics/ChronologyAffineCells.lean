import SciCert.Statistics.ContinuousForwardOriginals
import Mathlib.Tactic.Linarith

/-! Stratigraphic time and calibration within one closed calibration cell.
The two chronological variables remain coordinates of the physical nuisance
vector. Clipped vertices are unnecessary for the cell's real semantics. -/
namespace SciCert.Statistics.ChronologyAffineCells

open AffineFeasibility (Row entry)
open ContinuousForwardOriginals (CheckedStudy Satisfies Projection referencePossible projectedPossible)
open scoped BigOperators

structure Plane where
  calibration : ℚ
  deposition : ℚ
  upper : ℚ
  deriving DecidableEq

def Plane.Holds (p : Plane) (x y : ℝ) : Prop :=
  (p.calibration : ℝ) * x + (p.deposition : ℝ) * y ≤ (p.upper : ℝ)

structure DateBand where
  ageBase : ℚ
  ageSlope : ℚ
  offsetBase : ℚ
  offsetSlope : ℚ
  lower : ℚ
  upper : ℚ

noncomputable def DateBand.reading (b : DateBand) (x y : ℝ) : ℝ :=
  (b.ageBase : ℝ) + (b.ageSlope : ℝ) * y - ((b.offsetBase : ℝ) + (b.offsetSlope : ℝ) * x)

def DateBand.rows (b : DateBand) : List Plane :=
  [⟨b.offsetSlope, -b.ageSlope, b.ageBase - b.offsetBase - b.lower⟩,
   ⟨-b.offsetSlope, b.ageSlope, b.upper + b.offsetBase - b.ageBase⟩]

/-- A fitted or withheld date contributes the two sides of its original
physical reading band evaluated at the same calibration and deposition. -/
theorem date_rows_iff (b : DateBand) (x y : ℝ) :
    (∀ p ∈ b.rows, p.Holds x y) ↔ (b.lower : ℝ) ≤ b.reading x y ∧ b.reading x y ≤ (b.upper : ℝ) := by
  simp only [DateBand.rows, List.forall_mem_cons,
    Plane.Holds, DateBand.reading, Rat.cast_neg, Rat.cast_sub, Rat.cast_add, neg_mul]
  constructor
  · rintro ⟨left, right, _⟩
    constructor <;> linarith
  · rintro ⟨left, right⟩
    exact ⟨by linarith, by linarith, by simp⟩

def rectangle (x0 x1 y0 y1 : ℚ) : List Plane :=
  [⟨1, 0, x1⟩, ⟨-1, 0, -x0⟩, ⟨0, 1, y1⟩, ⟨0, -1, -y0⟩]

theorem rectangle_rows_iff (x0 x1 y0 y1 : ℚ) (x y : ℝ) :
    (∀ p ∈ rectangle x0 x1 y0 y1, p.Holds x y) ↔
      (x0 : ℝ) ≤ x ∧ x ≤ (x1 : ℝ) ∧ (y0 : ℝ) ≤ y ∧ y ≤ (y1 : ℝ) := by
  simp only [rectangle, List.forall_mem_cons,
    Plane.Holds, Rat.cast_neg, Rat.cast_one, Rat.cast_zero, one_mul, neg_mul, zero_mul, add_zero, zero_add]
  constructor
  · rintro ⟨xu, xl, yu, yl, _⟩
    exact ⟨by linarith, xu, by linarith, yu⟩
  · rintro ⟨xl,xu,yl,yu⟩
    exact ⟨xu, by linarith, yu, by linarith, by simp⟩

def cellRows (x0 x1 y0 y1 : ℚ) (bands : List DateBand) : List Plane :=
  rectangle x0 x1 y0 y1 ++ bands.flatMap DateBand.rows

theorem cell_rows_iff (x0 x1 y0 y1 : ℚ) (bands : List DateBand) (x y : ℝ) :
    (∀ p ∈ cellRows x0 x1 y0 y1 bands, p.Holds x y) ↔
      ((x0 : ℝ) ≤ x ∧ x ≤ (x1 : ℝ) ∧ (y0 : ℝ) ≤ y ∧ y ≤ (y1 : ℝ)) ∧
      (∀ b ∈ bands, (b.lower : ℝ) ≤ b.reading x y ∧ b.reading x y ≤ (b.upper : ℝ)) := by
  simp only [cellRows, List.forall_mem_append, List.forall_mem_flatMap, rectangle_rows_iff, date_rows_iff]

def Plane.lift {n : Nat} (p : Plane) (calibration deposition : Fin n) : Row :=
  ⟨List.ofFn fun j =>
      (if j = calibration then p.calibration else 0) + (if j = deposition then p.deposition else 0),
   p.upper⟩

theorem lifted_plane_iff {n : Nat} (p : Plane) (calibration deposition : Fin n) (z : Fin n → ℝ) :
    Satisfies z (p.lift calibration deposition) ↔ p.Holds (z calibration) (z deposition) := by
  have coefficient (j : Fin n) : entry (p.lift calibration deposition).coeffs j =
      (if j = calibration then p.calibration else 0) + (if j = deposition then p.deposition else 0) := by
    simp only [Plane.lift, entry, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some, Fin.eta]
  have weighted (i j : Fin n) (a : ℚ) :
      ((if j = i then a else 0 : ℚ) : ℝ) * z j = if j = i then (a : ℝ) * z j else 0 := by
    by_cases h : j = i <;> simp [h]
  change (∑ j : Fin n, (entry (p.lift calibration deposition).coeffs j : ℝ) * z j) ≤ (p.upper : ℝ) ↔
    (p.calibration : ℝ) * z calibration + (p.deposition : ℝ) * z deposition ≤ (p.upper : ℝ)
  simp_rw [coefficient, Rat.cast_add, add_mul, Finset.sum_add_distrib, weighted]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Add the chronology restrictions to the existing physical coordinates of a
checked continuous study. Its structural and reduction radii stay unchanged. -/
def restrict {n : Nat} (study : CheckedStudy n) (calibration deposition : Fin n) (rows : List Plane) :
    CheckedStudy n :=
  { study with restrictions := study.restrictions ++ rows.map (fun p => p.lift calibration deposition) }

theorem common_restrictions_iff {n : Nat} (study : CheckedStudy n) (calibration deposition : Fin n)
    (rows : List Plane) (z : Fin n → ℝ) :
    (∀ r ∈ (restrict study calibration deposition rows).restrictions, Satisfies z r) ↔
      (∀ r ∈ study.restrictions, Satisfies z r) ∧ (∀ p ∈ rows, p.Holds (z calibration) (z deposition)) := by
  simp only [restrict, List.forall_mem_append, List.forall_mem_map, lifted_plane_iff]

def cellProjection {n : Nat} (study : CheckedStudy n) (calibration deposition : Fin n)
    (rows : List Plane) : Projection :=
  (restrict study calibration deposition rows).summary.projection

theorem cell_enclosure {n : Nat} (study : CheckedStudy n) (calibration deposition : Fin n)
    (rows : List Plane) (prior : Bool) (target : ℝ) :
    referencePossible prior target (some (restrict study calibration deposition rows)) →
      projectedPossible (n := n) prior target (some (cellProjection study calibration deposition rows)) :=
  ContinuousForwardOriginals.reference_possible_enclosed (some (restrict study calibration deposition rows)) prior target

theorem exact_cell_iff {n : Nat} (study : CheckedStudy n) (calibration deposition : Fin n)
    (rows : List Plane) (prior : Bool) (target : ℝ) (hExact : study.allExact = true) :
    referencePossible prior target (some (restrict study calibration deposition rows)) ↔
      projectedPossible (n := n) prior target (some (cellProjection study calibration deposition rows)) := by
  refine ContinuousForwardOriginals.exact_reference_possible_iff
    (some (restrict study calibration deposition rows)) prior target ?_
  change some study.allExact = some true
  rw [hExact]

#print axioms date_rows_iff
#print axioms cell_rows_iff
#print axioms common_restrictions_iff
#print axioms cell_enclosure
#print axioms exact_cell_iff
end SciCert.Statistics.ChronologyAffineCells
