import SciCert.General.ScientificTypeSource
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-! Closed named coordinate faces and the topological frontier of a rectangle. -/
namespace SciCert.Scientific.RectangularBoundary

open Set SciCert.Wire SciCert.General.ScientificTypeSource

def rectangle {n : Nat} (lo hi : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun axis => Icc (lo axis) (hi axis))

theorem mem_frontier_rectangle {n : Nat} (lo hi : Fin n → ℝ) (point : Fin n → ℝ) :
    point ∈ frontier (rectangle lo hi) ↔
      point ∈ rectangle lo hi ∧ ∃ axis, point axis = lo axis ∨ point axis = hi axis := by
  classical
  have closed : IsClosed (rectangle lo hi) := isClosed_set_pi fun _ _ => isClosed_Icc
  rw [frontier, closed.closure_eq]
  simp only [rectangle, interior_pi_set Set.finite_univ, interior_Icc,
    Set.mem_diff, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨bounds, notInterior⟩
    refine ⟨bounds, ?_⟩
    by_contra noEndpoint
    apply notInterior
    intro axis
    by_contra notOpen
    have endpoint : point axis ∈ Icc (lo axis) (hi axis) \ Ioo (lo axis) (hi axis) :=
      ⟨bounds axis, notOpen⟩
    rw [Icc_diff_Ioo_same ((bounds axis).1.trans (bounds axis).2)] at endpoint
    exact noEndpoint ⟨axis, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using endpoint⟩
  · rintro ⟨bounds, axis, endpoint⟩
    refine ⟨bounds, fun inside => ?_⟩
    rcases endpoint with lowest | highest
    · exact (ne_of_lt (inside axis).1) lowest.symm
    · exact (ne_of_lt (inside axis).2) highest

structure Slot where
  axis : Nat
  upper : Bool
  deriving DecidableEq

structure Region where
  label : String
  faces : List Slot
  deriving DecidableEq

structure Layout where
  intervals : List (Rat × Rat)
  regions : List Region
  full : Bool
  deriving DecidableEq

def Layout.lo (layout : Layout) (axis : Fin layout.intervals.length) : ℝ :=
  (layout.intervals.get axis).1

def Layout.hi (layout : Layout) (axis : Fin layout.intervals.length) : ℝ :=
  (layout.intervals.get axis).2

def Layout.domain (layout : Layout) := rectangle layout.lo layout.hi

def Layout.face (layout : Layout) (slot : Slot) : Set (Fin layout.intervals.length → ℝ) :=
  {point | ∃ axis : Fin layout.intervals.length, axis.val = slot.axis ∧ point ∈ layout.domain ∧
    point axis = if slot.upper then layout.hi axis else layout.lo axis}

def Layout.region (layout : Layout) (label : String) : Set (Fin layout.intervals.length → ℝ) :=
  {point | ∃ region ∈ layout.regions, region.label = label ∧ ∃ face ∈ region.faces, point ∈ layout.face face}

theorem Layout.region_subset_frontier (layout : Layout) (label : String) :
    layout.region label ⊆ frontier layout.domain := by
  rintro point ⟨_, _, _, slot, _, axis, _, inside, endpoint⟩
  apply (mem_frontier_rectangle layout.lo layout.hi point).mpr
  refine ⟨inside, axis, ?_⟩
  cases direction : slot.upper with
  | false => exact Or.inl (by simpa [direction] using endpoint)
  | true => exact Or.inr (by simpa [direction] using endpoint)

theorem Layout.frontier_eq_regions (layout : Layout)
    (covers : ∀ axis : Fin layout.intervals.length, ∀ upper : Bool,
      Slot.mk axis.val upper ∈ layout.regions.flatMap Region.faces) :
    frontier layout.domain = {point | ∃ label, point ∈ layout.region label} := by
  ext point
  constructor
  · intro onFrontier
    obtain ⟨inside, axis, endpoint⟩ := (mem_frontier_rectangle layout.lo layout.hi point).mp onFrontier
    rcases endpoint with lower | upper
    · obtain ⟨region, member, face⟩ := List.mem_flatMap.mp (covers axis false)
      exact ⟨region.label, region, member, rfl, ⟨axis.val, false⟩, face, axis, rfl, inside, lower⟩
    · obtain ⟨region, member, face⟩ := List.mem_flatMap.mp (covers axis true)
      exact ⟨region.label, region, member, rfl, ⟨axis.val, true⟩, face, axis, rfl, inside, upper⟩
  · rintro ⟨label, member⟩
    exact layout.region_subset_frontier label member

def domainIntervals (extent : DomainExtent) : Option (List Interval) :=
  match extent.x, extent.y, extent.z with
  | some x, none, none => some [x]
  | some x, some y, none => some [x, y]
  | some x, some y, some z => some [x, y, z]
  | _, _, _ => none

private def face? (value : Value) : Option Slot := do
  let fields ← Fields.object? ["axis", "side"] value
  let axis ← Fields.field? fields "axis" >>= string?
  let side ← Fields.field? fields "side" >>= string?
  let index ← match axis with
    | "x" => some 0 | "y" => some 1 | "z" => some 2 | _ => none
  guard (side = "lower" ∨ side = "upper")
  return ⟨index, side == "upper"⟩

private def region? (value : Value) : Option Region := do
  let fields ← Fields.object? ["region", "faces"] value
  let label ← Fields.field? fields "region" >>= string?
  let faces ← Fields.field? fields "faces" >>= Fields.array? face?
  guard (faces ≠ [])
  return ⟨label, faces⟩

private def layout? (boundary : BoundaryDeclaration) (domain : DomainDeclaration)
    (value : Value) : Option Layout := do
  guard (boundary.domain = domain.identifier)
  let intervals ← domainIntervals domain.extent
  guard (intervals.all fun interval => decide (interval.lower < interval.upper))
  let fields ← Fields.object? ["format", "coverage", "regions"] value
  let _ ← Fields.field? fields "format" >>= Fields.literal? "scicert-w38-rectangular-boundary-map/1"
  let coverage ← Fields.field? fields "coverage" >>= string?
  guard (coverage = "selected-faces" ∨ coverage = "all-faces")
  let regions ← Fields.field? fields "regions" >>= Fields.array? region?
  guard (regions.map Region.label = boundary.regions)
  let faces := regions.flatMap Region.faces
  guard (faces.Nodup ∧ faces.all (fun face => face.axis < intervals.length) = true)
  let full := coverage == "all-faces"
  guard (!full || faces.length == 2 * intervals.length)
  return ⟨intervals.map (fun interval => (interval.lower, interval.upper)), regions, full⟩

def evaluateOriginal (boundaryBytes domainBytes mapBytes : List UInt8) (limits : Limits) (bits : Nat) : Option Layout := do
  let boundary ← Fields.decodeBytes boundaryDeclaration? boundaryBytes limits
  let domain ← Fields.decodeBytes (domain? bits) domainBytes limits
  Fields.decodeBytes (layout? boundary domain) mapBytes limits

def decodeRequest (bytes : List UInt8) (limits : Limits) : Option (List String) :=
  Fields.decodeBytes (fun value => do
    let names := ["boundary", "domain", "frame"]
    let fields ← Fields.object? (["format", "source", "context"] ++ names) value
    let _ ← Fields.field? fields "format" >>= Fields.literal? "scicert-w38-rectangular-boundary-request/1"
    let source ← Fields.field? fields "source" >>= string?
    let context ← Fields.field? fields "context" >>= string?
    let originals ← names.mapM fun name => do
      let pair ← Fields.field? fields name >>= Fields.object? ["source", "request"]
      let original ← Fields.field? pair "source" >>= string?
      let request ← Fields.field? pair "request" >>= string?
      return [original, request]
    return [source, context] ++ originals.flatten) bytes limits

#print axioms mem_frontier_rectangle
#print axioms Layout.region_subset_frontier
#print axioms Layout.frontier_eq_regions
end SciCert.Scientific.RectangularBoundary
