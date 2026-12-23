import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Nodup

/-! Exact rational tetrahedral overlay in two spatial axes and physical time.
The implementation enumerates feasible supporting-plane intersections and
uses one pyramid per distinct facet to compute the clipped volume. -/
namespace SciCert.FEM.SpacetimeOverlay

structure Point where
  x : Rat
  y : Rat
  t : Rat
  deriving BEq, DecidableEq

def add (a b : Point) : Point :=
  ⟨a.x + b.x, a.y + b.y, a.t + b.t⟩

def sub (a b : Point) : Point :=
  ⟨a.x - b.x, a.y - b.y, a.t - b.t⟩

def scale (k : Rat) (a : Point) : Point :=
  ⟨k * a.x, k * a.y, k * a.t⟩

def dot (a b : Point) : Rat :=
  a.x * b.x + a.y * b.y + a.t * b.t

def cross (a b : Point) : Point :=
  ⟨a.y * b.t - a.t * b.y, a.t * b.x - a.x * b.t, a.x * b.y - a.y * b.x⟩

def simplexVolume (a b c origin : Point) : Rat :=
  abs (dot (sub a origin) (cross (sub b origin) (sub c origin))) / 6

theorem simplexVolume_nonneg (a b c origin : Point) : 0 ≤ simplexVolume a b c origin := by
  unfold simplexVolume
  exact div_nonneg (abs_nonneg _) (by decide)

structure Plane where
  normal : Point
  offset : Rat
  deriving DecidableEq

/-- Inequality oriented to include the opposite vertex. -/
def boundary (a b c opposite : Point) : Plane :=
  let n := cross (sub b a) (sub c a)
  let outward := if 0 < dot n (sub opposite a) then scale (-1) n else n
  ⟨outward, dot outward a⟩

def boundaries (a b c d : Point) : List Plane :=
  [boundary b c d a, boundary a c d b, boundary a b d c, boundary a b c d]

def lower (a b : Point) : Point :=
  ⟨min a.x b.x, min a.y b.y, min a.t b.t⟩

def upper (a b : Point) : Point :=
  ⟨max a.x b.x, max a.y b.y, max a.t b.t⟩

structure Tetrahedron where
  lo : Point
  hi : Point
  volume : Rat
  planes : List Plane
  deriving DecidableEq

def tetrahedron? (a b c d : Point) : Option Tetrahedron := do
  let volume := simplexVolume a b c d
  guard (0 < volume)
  return ⟨lower (lower a b) (lower c d), upper (upper a b) (upper c d), volume, boundaries a b c d⟩

def Tetrahedron.IsAccepted (element : Tetrahedron) : Prop :=
  ∃ a b c d, tetrahedron? a b c d = some element

theorem Tetrahedron.positive_volume {element : Tetrahedron} (accepted : element.IsAccepted) : 0 < element.volume := by
  obtain ⟨a, b, c, d, built⟩ := accepted
  by_cases positive : 0 < simplexVolume a b c d
  · simp [tetrahedron?, guard, positive] at built
    subst element
    exact positive
  · simp [tetrahedron?, guard, positive] at built

def boxesMeet (a b : Tetrahedron) : Bool :=
  decide (a.lo.x < b.hi.x ∧ b.lo.x < a.hi.x ∧ a.lo.y < b.hi.y ∧ b.lo.y < a.hi.y ∧
    a.lo.t < b.hi.t ∧ b.lo.t < a.hi.t)

def planeIntersection (a b c : Plane) : Option Point := do
  let bc := cross b.normal c.normal
  let determinant := dot a.normal bc
  guard (determinant ≠ 0)
  let numerator := add (scale a.offset bc)
    (add (scale b.offset (cross c.normal a.normal)) (scale c.offset (cross a.normal b.normal)))
  return scale determinant⁻¹ numerator

private def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => (rest.map fun b => (a, b)) ++ pairs rest

private def triples {α : Type} : List α → List (α × α × α)
  | [] => []
  | first :: rest => ((pairs rest).map fun (b, c) => (first, b, c)) ++ triples rest

private theorem mem_pairs {α : Type} (rows : List α) (a b : α) :
    (a, b) ∈ pairs rows ↔ List.Sublist [a, b] rows := by
  induction rows with
  | nil => constructor <;> intro impossible <;> cases impossible
  | cons head rest ih =>
    constructor
    · intro present
      change (a, b) ∈ (rest.map (fun row => (head, row))) ++ pairs rest at present
      rcases List.mem_append.mp present with first | later
      · obtain ⟨row, member, same⟩ := List.mem_map.mp first
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        exact List.Sublist.cons₂ _ (List.singleton_sublist.mpr member)
      · exact List.Sublist.cons head (ih.mp later)
    · intro selected
      cases selected with
      | cons _ tail => exact List.mem_append.mpr (.inr (ih.mpr tail))
      | cons₂ _ tail => exact List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨_, List.singleton_sublist.mp tail, rfl⟩))

private theorem mem_triples {α : Type} (rows : List α) (a b c : α) :
    (a, b, c) ∈ triples rows ↔ List.Sublist [a, b, c] rows := by
  induction rows with
  | nil => constructor <;> intro impossible <;> cases impossible
  | cons head rest ih =>
    constructor
    · intro present
      change (a, b, c) ∈ ((pairs rest).map (fun (l, r) => (head, l, r))) ++ triples rest at present
      rcases List.mem_append.mp present with first | later
      · obtain ⟨⟨left, right⟩, picked, same⟩ := List.mem_map.mp first
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        exact List.Sublist.cons₂ _ ((mem_pairs _ _ _).mp picked)
      · exact List.Sublist.cons head (ih.mp later)
    · intro selected
      cases selected with
      | cons _ tail => exact List.mem_append.mpr (.inr (ih.mpr tail))
      | cons₂ _ tail => exact List.mem_append.mpr (.inl
          (List.mem_map.mpr ⟨(_, _), (mem_pairs _ _ _).mpr tail, rfl⟩))

private theorem point_beq_eq (a b : Point) : (a == b) = true ↔ a = b := by
  obtain ⟨ax, ay, atime⟩ := a
  obtain ⟨bx, by', btime⟩ := b
  change ((ax == bx) && ((ay == by') && (atime == btime))) = true ↔
    Point.mk ax ay atime = Point.mk bx by' btime
  simp only [Bool.and_eq_true_iff, beq_iff_eq, Point.mk.injEq]

private theorem mem_eraseDups_points (rows : List Point) (p : Point) : p ∈ rows.eraseDups ↔ p ∈ rows := by
  have loop (pending seen : List Point) :
      p ∈ List.eraseDupsBy.loop (· == ·) pending seen ↔ p ∈ pending ∨ p ∈ seen := by
    induction pending generalizing seen with
    | nil => simp [List.eraseDupsBy.loop]
    | cons head tail ih =>
      cases duplicate : seen.any (head == ·) with
      | false =>
        simp [List.eraseDupsBy.loop, duplicate, ih, or_assoc, or_left_comm]
      | true =>
        obtain ⟨row, member, same⟩ := List.any_eq_true.mp duplicate
        have repeated : head ∈ seen := by
          rw [(point_beq_eq head row).mp same]
          exact member
        simp only [List.eraseDupsBy.loop, duplicate, ih, List.mem_cons]
        constructor
        · rintro (retained | prior)
          · exact .inl (.inr retained)
          · exact .inr prior
        · rintro ((rfl | later) | prior)
          · exact .inr repeated
          · exact .inl later
          · exact .inr prior
  simpa only [List.eraseDups, List.eraseDupsBy, List.not_mem_nil, or_false] using loop rows []

private theorem eraseDups_points_nodup (rows : List Point) : rows.eraseDups.Nodup := by
  have loop (pending seen : List Point) (unique : seen.Nodup) :
      (List.eraseDupsBy.loop (· == ·) pending seen).Nodup := by
    induction pending generalizing seen with
    | nil => exact List.nodup_reverse.mpr unique
    | cons head tail ih =>
      cases duplicate : seen.any (head == ·) with
      | false =>
        have newPoint : head ∉ seen := by
          intro prior
          have found : seen.any (head == ·) = true :=
            List.any_eq_true.mpr ⟨head, prior, (point_beq_eq head head).mpr rfl⟩
          simp [duplicate] at found
        simpa only [List.eraseDupsBy.loop, duplicate] using
          ih (head :: seen) (List.nodup_cons.mpr ⟨newPoint, unique⟩)
      | true => simpa only [List.eraseDupsBy.loop, duplicate] using ih seen unique
  exact loop rows [] (by simp)

private def feasibleVertex? (planes : List Plane) (triple : Plane × Plane × Plane) : Option Point := do
  let (a, b, c) := triple
  let p ← planeIntersection a b c
  guard (planes.all fun row => decide (dot row.normal p ≤ row.offset))
  return p

def feasibleVertices (planes : List Plane) : List Point :=
  ((triples planes).filterMap (feasibleVertex? planes)).eraseDups

theorem feasibleVertices_nodup (planes : List Plane) : (feasibleVertices planes).Nodup :=
  eraseDups_points_nodup _

private theorem feasibleVertex_spec {planes : List Plane} {a b c : Plane} {p : Point} :
    feasibleVertex? planes (a, b, c) = some p ↔
      planeIntersection a b c = some p ∧ ∀ row ∈ planes, dot row.normal p ≤ row.offset := by
  change (planeIntersection a b c).bind (fun candidate => do
    guard (planes.all fun row => decide (dot row.normal candidate ≤ row.offset))
    pure candidate) = some p ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨candidate, solved, selected⟩
    by_cases feasible : (planes.all fun row => decide (dot row.normal candidate ≤ row.offset)) = true
    · have same : candidate = p := by simpa [guard, feasible] using selected
      subst candidate
      exact ⟨solved, fun row member => of_decide_eq_true (List.all_eq_true.mp feasible row member)⟩
    · simp [guard, feasible] at selected
  · rintro ⟨solved, feasible⟩
    have allAccepted : (planes.all fun row => decide (dot row.normal p ≤ row.offset)) = true :=
      List.all_eq_true.mpr fun row member => decide_eq_true (feasible row member)
    exact ⟨p, solved, by simp [guard, allAccepted]⟩

/-- The runtime list contains every feasible solution from a triple in mesh
order. Duplicate geometric points retain one representative. -/
theorem feasibleVertices_spec {planes : List Plane} {p : Point} :
    p ∈ feasibleVertices planes ↔
      (∀ row ∈ planes, dot row.normal p ≤ row.offset) ∧
      ∃ a b c, List.Sublist [a, b, c] planes ∧ planeIntersection a b c = some p := by
  unfold feasibleVertices
  rw [mem_eraseDups_points, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, c⟩, selected, found⟩
    obtain ⟨solved, feasible⟩ := feasibleVertex_spec.mp found
    exact ⟨feasible, a, b, c, (mem_triples _ _ _ _).mp selected, solved⟩
  · rintro ⟨feasible, a, b, c, selected, solved⟩
    exact ⟨(a, b, c), (mem_triples _ _ _ _).mpr selected, feasibleVertex_spec.mpr ⟨solved, feasible⟩⟩

def project (normal p : Point) : Rat × Rat :=
  if normal.x ≠ 0 then (p.y, p.t)
  else if normal.y ≠ 0 then (p.x, p.t)
  else (p.x, p.y)

theorem point_eq_coordinates {p q : Point} (x : p.x = q.x) (y : p.y = q.y) (t : p.t = q.t) :
    p = q := by
  cases p
  cases q
  simp only [Point.mk.injEq]
  exact ⟨x, y, t⟩

/-- Dropping the coordinate with a nonzero normal component preserves
distinct points on the supporting plane. -/
theorem project_injective_on_plane {plane : Plane} {p q : Point} (nonzero : plane.normal ≠ ⟨0, 0, 0⟩)
    (pOn : dot plane.normal p = plane.offset) (qOn : dot plane.normal q = plane.offset)
    (projected : project plane.normal p = project plane.normal q) : p = q := by
  have equalDot := pOn.trans qOn.symm
  by_cases xNonzero : plane.normal.x ≠ 0
  · have kept : (p.y, p.t) = (q.y, q.t) := by simpa [project, xNonzero] using projected
    have sameY : p.y = q.y := congrArg Prod.fst kept
    have sameT : p.t = q.t := congrArg Prod.snd kept
    have xProduct : plane.normal.x * p.x = plane.normal.x * q.x := by
      simp only [dot, sameY, sameT] at equalDot
      exact add_right_cancel (add_right_cancel equalDot)
    exact point_eq_coordinates (mul_left_cancel₀ xNonzero xProduct) sameY sameT
  · have xZero : plane.normal.x = 0 := not_not.mp xNonzero
    by_cases yNonzero : plane.normal.y ≠ 0
    · have kept : (p.x, p.t) = (q.x, q.t) := by simpa [project, xZero, yNonzero] using projected
      have sameX : p.x = q.x := congrArg Prod.fst kept
      have sameT : p.t = q.t := congrArg Prod.snd kept
      have yProduct : plane.normal.y * p.y = plane.normal.y * q.y := by
        simp only [dot, xZero, zero_mul, zero_add, sameT] at equalDot
        exact add_right_cancel equalDot
      exact point_eq_coordinates sameX (mul_left_cancel₀ yNonzero yProduct) sameT
    · have yZero : plane.normal.y = 0 := not_not.mp yNonzero
      have tNonzero : plane.normal.t ≠ 0 := fun tZero => nonzero (point_eq_coordinates xZero yZero tZero)
      have kept : (p.x, p.y) = (q.x, q.y) := by simpa [project, xZero, yZero] using projected
      have tProduct : plane.normal.t * p.t = plane.normal.t * q.t := by
        simpa only [dot, xZero, yZero, zero_mul, zero_add] using equalDot
      exact point_eq_coordinates (congrArg Prod.fst kept) (congrArg Prod.snd kept)
        (mul_left_cancel₀ tNonzero tProduct)

def projectedTurn (a b c : Rat × Rat) : Rat :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def turn (projectPoint : Point → Rat × Rat) (a b c : Point) : Rat :=
  projectedTurn (projectPoint a) (projectPoint b) (projectPoint c)

def extendHull (projectPoint : Point → Rat × Rat) : List Point → Point → List Point
  | top :: second :: rest, point =>
    if turn projectPoint second top point ≤ 0 then
      extendHull projectPoint (second :: rest) point
    else point :: top :: second :: rest
  | chain, point => point :: chain

abbrev ProjectedLE (a b : Rat × Rat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

def facetVertexLE (normal a b : Point) : Bool :=
  decide (ProjectedLE (project normal a) (project normal b))

private theorem projectedLE_trans {a b c : Rat × Rat} (first : ProjectedLE a b) (second : ProjectedLE b c) :
    ProjectedLE a c := by
  rcases first with ab | ⟨ab, ay⟩ <;> rcases second with bc | ⟨bc, by'⟩
  · exact .inl (ab.trans bc)
  · exact .inl (by rw [← bc]; exact ab)
  · exact .inl (by rw [ab]; exact bc)
  · exact .inr ⟨ab.trans bc, ay.trans by'⟩

private theorem projectedLE_total (a b : Rat × Rat) : ProjectedLE a b ∨ ProjectedLE b a := by
  rcases lt_trichotomy a.1 b.1 with left | equal | right
  · exact .inl (.inl left)
  · rcases le_total a.2 b.2 with lower | upper
    · exact .inl (.inr ⟨equal, lower⟩)
    · exact .inr (.inr ⟨equal.symm, upper⟩)
  · exact .inr (.inl right)

theorem sorted_facetVertices (normal : Point) (vertices : List Point) :
    (vertices.mergeSort (facetVertexLE normal)).Pairwise fun a b => ProjectedLE (project normal a) (project normal b) := by
  have transitive (a b c : Point) (ab : facetVertexLE normal a b) (bc : facetVertexLE normal b c) :
      facetVertexLE normal a c := by
    simp only [facetVertexLE, decide_eq_true_eq] at ab bc ⊢
    exact projectedLE_trans ab bc
  have total (a b : Point) : facetVertexLE normal a b || facetVertexLE normal b a :=
    Bool.or_eq_true_iff.mpr ((projectedLE_total (project normal a) (project normal b)).imp decide_eq_true decide_eq_true)
  simpa only [facetVertexLE, decide_eq_true_eq] using
    List.sorted_mergeSort (le := facetVertexLE normal) transitive total vertices

def facetHull (normal : Point) (vertices : List Point) : List Point :=
  let projectPoint := project normal
  let ordered := vertices.mergeSort (facetVertexLE normal)
  let chain := fun points => (points.foldl (extendHull projectPoint) []).reverse.dropLast
  chain ordered ++ chain ordered.reverse

private theorem extendHull_subset (projectPoint : Point → Rat × Rat) (point : Point) :
    ∀ stack : List Point, List.Subset (extendHull projectPoint stack point) (point :: stack)
  | [] => fun _ found => found
  | [top] => fun _ found => found
  | top :: second :: rest => by
    intro value found
    simp only [extendHull] at found
    split at found
    · have prior := extendHull_subset projectPoint point (second :: rest) found
      rcases List.mem_cons.mp prior with same | tail
      · exact List.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
    · exact found

private theorem foldHull_subset (projectPoint : Point → Rat × Rat) (vertices initial : List Point)
    {point : Point} (found : point ∈ vertices.foldl (extendHull projectPoint) initial) :
    point ∈ vertices ∨ point ∈ initial := by
  induction vertices generalizing initial with
  | nil => exact .inr found
  | cons first rest ih =>
    rw [List.foldl_cons] at found
    rcases ih _ found with later | stack
    · exact .inl (List.mem_cons_of_mem _ later)
    · rcases List.mem_cons.mp (extendHull_subset projectPoint first initial stack) with same | prior
      · exact .inl (List.mem_cons.mpr (.inl same))
      · exact .inr prior

private theorem facetHull_subset (normal : Point) (vertices : List Point) :
    List.Subset (facetHull normal vertices) vertices := by
  intro point present
  let projection := project normal
  let ordered := vertices.mergeSort (facetVertexLE normal)
  let chain := fun (rows : List Point) => (rows.foldl (extendHull projection) []).reverse.dropLast
  have contained (rows : List Point) (used : point ∈ chain rows) : point ∈ rows := by
    change point ∈ ((rows.foldl (extendHull projection) []).reverse).dropLast at used
    have inStack := List.mem_reverse.mp (List.dropLast_subset _ used)
    exact (foldHull_subset projection rows [] inStack).resolve_right List.not_mem_nil
  change point ∈ chain ordered ++ chain ordered.reverse at present
  rcases List.mem_append.mp present with ascending | descending
  · exact List.mem_mergeSort.mp (contained ordered ascending)
  · exact List.mem_mergeSort.mp (List.mem_reverse.mp (contained ordered.reverse descending))

def facetVertices (vertices : List Point) (plane : Plane) : List Point :=
  vertices.filter fun p => decide (dot plane.normal p = plane.offset)

theorem mem_facetVertices {vertices : List Point} {plane : Plane} {p : Point} :
    p ∈ facetVertices vertices plane ↔ p ∈ vertices ∧ dot plane.normal p = plane.offset := by
  simp only [facetVertices, List.mem_filter, decide_eq_true_eq]

theorem facetVertices_nodup (planes : List Plane) (plane : Plane) :
    (facetVertices (feasibleVertices planes) plane).Nodup :=
  (feasibleVertices_nodup planes).filter _

structure ClippedFacet where
  plane : Plane
  vertices : List Point
  hull : List Point

private def hasFacetVertices (seen : List ClippedFacet) (vertices : List Point) : Bool :=
  seen.any fun face => decide (face.vertices = vertices)

private def insertFacet (vertices : List Point) (seen : List ClippedFacet) (plane : Plane) : List ClippedFacet :=
  let onPlane := facetVertices vertices plane
  -- Equal vertex rosters describe the same face, even on duplicate planes.
  if onPlane.length < 3 ∨ hasFacetVertices seen onPlane = true then seen
  else ⟨plane, onPlane, facetHull plane.normal onPlane⟩ :: seen

def facets (planes : List Plane) (vertices : List Point) : List ClippedFacet :=
  planes.foldl (insertFacet vertices) []

private theorem insertFacet_retains (vertices : List Point) (seen : List ClippedFacet) (plane : Plane) :
    List.Subset seen (insertFacet vertices seen plane) := by
  dsimp only [insertFacet]
  split
  · exact fun _ h => h
  · exact fun _ h => List.mem_cons_of_mem _ h

private theorem foldFacets_retains (planes : List Plane) (vertices : List Point) (seen : List ClippedFacet) :
    List.Subset seen (planes.foldl (insertFacet vertices) seen) := by
  induction planes generalizing seen with
  | nil => exact fun _ h => h
  | cons plane rest ih =>
    intro face member
    exact ih _ (insertFacet_retains vertices seen plane member)

private theorem foldFacets_spec (planes : List Plane) (vertices : List Point) (seen : List ClippedFacet)
    {face : ClippedFacet} (found : face ∈ planes.foldl (insertFacet vertices) seen) :
    face ∈ seen ∨ (face.plane ∈ planes ∧ face.vertices = facetVertices vertices face.plane ∧
      face.hull = facetHull face.plane.normal face.vertices ∧ 3 ≤ face.vertices.length) := by
  induction planes generalizing seen with
  | nil => exact .inl found
  | cons plane rest ih =>
    rw [List.foldl_cons] at found
    rcases ih _ found with present | ⟨listed, roster, hull, large⟩
    · dsimp only [insertFacet] at present
      split at present
      · exact .inl present
      · rename_i keep
        rcases List.mem_cons.mp present with same | prior
        · subst face
          exact .inr ⟨List.mem_cons_self, rfl, rfl, Nat.le_of_not_gt fun few => keep (.inl few)⟩
        · exact .inl prior
    · exact .inr ⟨List.mem_cons_of_mem _ listed, roster, hull, large⟩

theorem facets_spec (planes : List Plane) (vertices : List Point) {face : ClippedFacet}
    (found : face ∈ facets planes vertices) :
    face.plane ∈ planes ∧ face.vertices = facetVertices vertices face.plane ∧
      face.hull = facetHull face.plane.normal face.vertices ∧ 3 ≤ face.vertices.length :=
  (foldFacets_spec planes vertices [] found).resolve_left List.not_mem_nil

private theorem insertFacet_represents (vertices : List Point) (seen : List ClippedFacet) (plane : Plane)
    (large : 3 ≤ (facetVertices vertices plane).length) :
    ∃ face ∈ insertFacet vertices seen plane, face.vertices = facetVertices vertices plane := by
  by_cases already : hasFacetVertices seen (facetVertices vertices plane) = true
  · change seen.any (fun face => decide (face.vertices = facetVertices vertices plane)) = true at already
    obtain ⟨face, listed, same⟩ := List.any_eq_true.mp already
    exact ⟨face, insertFacet_retains vertices seen plane listed, of_decide_eq_true same⟩
  · have keep : ¬ ((facetVertices vertices plane).length < 3 ∨
        hasFacetVertices seen (facetVertices vertices plane) = true) :=
      fun discarded => discarded.elim (Nat.not_lt_of_ge large) already
    exact ⟨⟨plane, facetVertices vertices plane, facetHull plane.normal (facetVertices vertices plane)⟩,
      by simp only [insertFacet, if_neg keep, List.mem_cons_self], rfl⟩

private theorem foldFacets_represents (planes : List Plane) (vertices : List Point) (seen : List ClippedFacet)
    {plane : Plane} (listed : plane ∈ planes) (large : 3 ≤ (facetVertices vertices plane).length) :
    ∃ face ∈ planes.foldl (insertFacet vertices) seen, face.vertices = facetVertices vertices plane := by
  induction planes generalizing seen with
  | nil => cases listed
  | cons head rest ih =>
    rcases List.mem_cons.mp listed with same | later
    · subst plane
      obtain ⟨face, added, exactRoster⟩ := insertFacet_represents vertices seen head large
      exact ⟨face, foldFacets_retains rest vertices _ added, exactRoster⟩
    · exact ih _ later

/-- Every listed plane with at least three tight vertices retains a face
with exactly that roster, including when a duplicate plane was skipped. -/
theorem facets_represents (planes : List Plane) (vertices : List Point) {plane : Plane}
    (listed : plane ∈ planes) (large : 3 ≤ (facetVertices vertices plane).length) :
    ∃ face ∈ facets planes vertices, face.vertices = facetVertices vertices plane :=
  foldFacets_represents planes vertices [] listed large

private theorem insertFacet_preserves_nodup (vertices : List Point) (seen : List ClippedFacet) (plane : Plane)
    (unique : (seen.map ClippedFacet.vertices).Nodup) :
    ((insertFacet vertices seen plane).map ClippedFacet.vertices).Nodup := by
  dsimp only [insertFacet]
  split
  · exact unique
  · rename_i keep
    apply List.nodup_cons.mpr
    refine ⟨?_, unique⟩
    intro duplicate
    obtain ⟨face, listed, same⟩ := List.mem_map.mp duplicate
    have already : hasFacetVertices seen (facetVertices vertices plane) = true :=
      List.any_eq_true.mpr ⟨face, listed, decide_eq_true same⟩
    exact keep (.inr already)

theorem facets_vertices_nodup (planes : List Plane) (vertices : List Point) :
    ((facets planes vertices).map ClippedFacet.vertices).Nodup := by
  have keepsUnique (rows : List Plane) (seen : List ClippedFacet)
      (unique : (seen.map ClippedFacet.vertices).Nodup) :
      ((rows.foldl (insertFacet vertices) seen).map ClippedFacet.vertices).Nodup := by
    induction rows generalizing seen with
    | nil => exact unique
    | cons plane rest ih => exact ih _ (insertFacet_preserves_nodup vertices seen plane unique)
  exact keepsUnique planes [] (by simp)

structure FanSimplex where
  base : Point
  first : Point
  second : Point
  center : Point

def FanSimplex.volume (piece : FanSimplex) : Rat :=
  simplexVolume piece.base piece.first piece.second piece.center

theorem FanSimplex.volume_nonneg (piece : FanSimplex) : 0 ≤ piece.volume :=
  simplexVolume_nonneg piece.base piece.first piece.second piece.center

def facetFan (center : Point) : List Point → List FanSimplex
  | base :: rest => List.zipWith (fun a b => ⟨base, a, b, center⟩) rest (rest.drop 1)
  | [] => []

theorem facetFan_length_cons (center base : Point) (rest : List Point) :
    (facetFan center (base :: rest)).length = rest.length - 1 := by
  simp only [facetFan, List.length_zipWith, List.length_drop, min_eq_right (Nat.sub_le _ _)]

/-- The indexed runtime piece uses the fixed polygon anchor and exactly
the two consecutive vertices at the corresponding edge of its tail. -/
theorem facetFan_getElem (center base : Point) (rest : List Point) {i : Nat}
    (within : i < (facetFan center (base :: rest)).length) :
    (facetFan center (base :: rest))[i]'within =
      { base := base
        first := rest[i]'(by rw [facetFan_length_cons] at within; omega)
        second := rest[1 + i]'(by rw [facetFan_length_cons] at within; omega)
        center := center } := by
  simp only [facetFan, List.getElem_zipWith, List.getElem_drop]

theorem facetFan_vertices {center : Point} {hull : List Point} {piece : FanSimplex}
    (used : piece ∈ facetFan center hull) :
    piece.base ∈ hull ∧ piece.first ∈ hull ∧ piece.second ∈ hull ∧ piece.center = center := by
  cases hull with
  | nil => cases used
  | cons base rest =>
    change piece ∈ List.zipWith (fun a b => FanSimplex.mk base a b center) rest (rest.drop 1) at used
    obtain ⟨index, bound, returned⟩ := List.mem_iff_getElem.mp used
    rw [List.getElem_zipWith] at returned
    subst piece
    exact ⟨List.mem_cons_self,
      List.mem_cons_of_mem _ (List.getElem_mem (List.lt_length_left_of_zipWith bound)),
      List.mem_cons_of_mem _ (List.mem_of_mem_drop (List.getElem_mem (List.lt_length_right_of_zipWith bound))), rfl⟩

def vertexMean (vertices : List Point) : Point :=
  scale (1 / (vertices.length : Rat)) (vertices.foldl add ⟨0, 0, 0⟩)

/-- Piece order follows the retained facets and the consecutive edges of
each facet hull. Degenerate pieces remain in the sum with zero volume. -/
def intersectionFan (left right : Tetrahedron) : List FanSimplex :=
  if !boxesMeet left right then [] else
  let planes := left.planes ++ right.planes
  let vertices := feasibleVertices planes
  if vertices.length < 4 then [] else
  (facets planes vertices).flatMap fun face => facetFan (vertexMean vertices) face.hull

/-- Each generated simplex uses the common center and three enumerated
vertices from the same original supporting plane. -/
theorem intersectionFan_support (left right : Tetrahedron) {piece : FanSimplex}
    (used : piece ∈ intersectionFan left right) :
    let planes := left.planes ++ right.planes
    let vertices := feasibleVertices planes
    4 ≤ vertices.length ∧ piece.center = vertexMean vertices ∧
      piece.base ∈ vertices ∧ piece.first ∈ vertices ∧ piece.second ∈ vertices ∧
      ∃ plane ∈ planes, dot plane.normal piece.base = plane.offset ∧
        dot plane.normal piece.first = plane.offset ∧ dot plane.normal piece.second = plane.offset := by
  let planes := left.planes ++ right.planes
  let vertices := feasibleVertices planes
  change piece ∈ (if !boxesMeet left right then [] else if vertices.length < 4 then [] else
    (facets planes vertices).flatMap fun face => facetFan (vertexMean vertices) face.hull) at used
  cases box : boxesMeet left right with
  | false => simp [box] at used
  | true =>
    by_cases few : vertices.length < 4
    · simp [box, few] at used
    · have kept : piece ∈ (facets planes vertices).flatMap (fun face => facetFan (vertexMean vertices) face.hull) := by
        simpa [box, few] using used
      obtain ⟨face, chosen, tetrahedron⟩ := List.mem_flatMap.mp kept
      obtain ⟨base, first, second, center⟩ := facetFan_vertices tetrahedron
      obtain ⟨original, roster, hull, _⟩ := facets_spec planes vertices chosen
      have contained : List.Subset face.hull (facetVertices vertices face.plane) := by
        rw [hull, roster]
        exact facetHull_subset _ _
      have baseOn := mem_facetVertices.mp (contained base)
      have firstOn := mem_facetVertices.mp (contained first)
      have secondOn := mem_facetVertices.mp (contained second)
      exact ⟨Nat.le_of_not_gt few, center, baseOn.1, firstOn.1, secondOn.1, face.plane, original,
        baseOn.2, firstOn.2, secondOn.2⟩

def intersectionVolume (left right : Tetrahedron) : Rat :=
  ((intersectionFan left right).map FanSimplex.volume).sum

def disjoint (elements : List Tetrahedron) : Bool :=
  (pairs elements).all fun (left, right) => decide (intersectionVolume left right = 0)

theorem disjoint_iff_pairwise {elements : List Tetrahedron} :
    disjoint elements = true ↔ elements.Pairwise fun left right => intersectionVolume left right = 0 := by
  rw [disjoint, List.all_eq_true, List.pairwise_iff_forall_sublist]
  constructor
  · intro checked left right chosen
    exact of_decide_eq_true (checked (left, right) ((mem_pairs elements left right).mpr chosen))
  · rintro checked ⟨left, right⟩ used
    exact decide_eq_true (checked ((mem_pairs elements left right).mp used))

#print axioms simplexVolume_nonneg
#print axioms Tetrahedron.positive_volume
#print axioms disjoint_iff_pairwise
#print axioms feasibleVertices_spec
#print axioms feasibleVertices_nodup
#print axioms sorted_facetVertices
#print axioms facetVertices_nodup
#print axioms project_injective_on_plane
#print axioms facets_spec
#print axioms facets_represents
#print axioms facets_vertices_nodup
#print axioms facetFan_getElem
#print axioms intersectionFan_support
#print axioms intersectionVolume

end SciCert.FEM.SpacetimeOverlay
