import SciCert.FEM.SpacetimeOverlayFacetCoordinates

/-! A vertical slice between the two supported chains is a segment in
their convex hull. Extremality then forces each tight vertex into the
runtime cycle. The chord between the two end vertices separates the
chains except at their shared ends. -/
namespace SciCert.FEM.SpacetimeOverlayFacetRoster

open Set
open SciCert.FEM.SpacetimeOverlay
  (Point Plane ClippedFacet project turn extendHull facetHull facetVertexLE feasibleVertices facetVertices
    facetVertices_nodup mem_facetVertices facets facets_spec)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position position_injective regionOfPlanes regionOfPlanes_convex)
open SciCert.FEM.SpacetimeOverlayVertices (onPlane onPlane_position feasibleVertices_eq_extremePoints)
open SciCert.FEM.SpacetimeOverlayBoundary (onPlane_convex supportingFace supportingFace_eq_convexHull)
open SciCert.FEM.SpacetimeOverlayChains (facet_chain_shear foldHull_sublist foldHull_endpoints)
open SciCert.FEM.SpacetimeOverlayChainSupport (distinct_endpoints facet_runtime_chains_support)
open SciCert.FEM.SpacetimeOverlayFacetCoordinates
  (facetCoordinates facetCoordinates_position facetCoordinates_injOn_plane planarTurn planarTurn_position
    planarTurn_swap planarTurn_combination planarTurn_on_segment segment_has_level planarTurn_vertical
    mem_vertical_segment)

noncomputable section

private theorem find_bracket (level : Point → ℝ) (value : ℝ) (last : Point)
    (rest : List Point) (a b : Point)
    (ordered : (a :: b :: rest).Pairwise fun u v => level u < level v)
    (endAt : (a :: b :: rest).getLast? = some last)
    (leftBound : level a ≤ value) (rightBound : value ≤ level last) :
    ∃ earlier u v later, a :: b :: rest = earlier ++ u :: v :: later ∧ level u ≤ value ∧ value ≤ level v := by
  induction rest generalizing a b with
  | nil =>
    have equal : b = last := Option.some.inj endAt
    exact ⟨[], a, b, [], rfl, leftBound, by simpa only [equal] using rightBound⟩
  | cons next tail ih =>
    by_cases beforeNext : value ≤ level b
    · exact ⟨[], a, b, next :: tail, rfl, leftBound, beforeNext⟩
    · obtain ⟨earlier, u, v, later, shape, left, right⟩ := ih b next ordered.of_cons
        (by simpa only [List.getLast?_cons_cons] using endAt) (le_of_not_ge beforeNext)
      exact ⟨a :: earlier, u, v, later, congrArg (List.cons a) shape, left, right⟩

/-- A level between the endpoints lies between two adjacent vertices of a
strictly ordered chain. Any chain vertex at that level is one of those two. -/
theorem adjacent_level_bracket (level : Point → ℝ) {rows : List Point} {first last : Point} {value : ℝ}
    (ordered : rows.Pairwise fun a b => level a < level b)
    (startAt : rows.head? = some first) (endAt : rows.getLast? = some last) (distinct : first ≠ last)
    (leftBound : level first ≤ value) (rightBound : value ≤ level last) :
    ∃ earlier a b later, rows = earlier ++ a :: b :: later ∧ level a ≤ value ∧ value ≤ level b ∧
      ∀ p ∈ rows, level p = value → p = a ∨ p = b := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp startAt
  cases tail with
  | nil => exact (distinct (Option.some.inj endAt)).elim
  | cons next rest =>
    obtain ⟨earlier, a, b, later, shape, lower, upper⟩ :=
      find_bracket level value last rest first next ordered endAt leftBound rightBound
    refine ⟨earlier, a, b, later, shape, lower, upper, ?_⟩
    intro p member atLevel
    rw [shape] at member ordered
    obtain ⟨_, orderedTail, bridge⟩ := List.pairwise_append.mp ordered
    rcases List.mem_append.mp member with prior | localVertex
    · have tooLow := (bridge p prior a List.mem_cons_self).trans_le lower
      exact ((not_lt_of_ge atLevel.ge) tooLow).elim
    · rcases List.mem_cons.mp localVertex with same | afterA
      · exact .inl same
      · rcases List.mem_cons.mp afterA with same | afterB
        · exact .inr same
        · have tooHigh := upper.trans_lt ((List.pairwise_cons.mp orderedTail.of_cons).1 p afterB)
          exact ((not_lt_of_ge atLevel.le) tooHigh).elim

theorem coordinate_bounds (level : Point → ℝ) {rows : List Point} {first last p : Point}
    (ordered : rows.Pairwise fun a b => level a < level b)
    (startAt : rows.head? = some first) (endAt : rows.getLast? = some last) (member : p ∈ rows) :
    level first ≤ level p ∧ level p ≤ level last := by
  constructor
  · obtain ⟨tail, shape⟩ := List.head?_eq_some_iff.mp startAt
    rw [shape] at ordered member
    rcases List.mem_cons.mp member with rfl | prior
    · exact le_rfl
    · exact ((List.pairwise_cons.mp ordered).1 p prior).le
  · obtain ⟨earlier, shape⟩ := List.getLast?_eq_some_iff.mp endAt
    rw [shape] at ordered member
    rcases List.mem_append.mp member with prior | same
    · exact ((List.pairwise_append.mp ordered).2.2 p prior last List.mem_cons_self).le
    · have equal : p = last := List.mem_singleton.mp same
      exact le_of_eq (congrArg level equal)

private theorem dropLast_membership {rows : List Point} {last p : Point}
    (unique : rows.Nodup) (endAt : rows.getLast? = some last) :
    p ∈ rows.dropLast ↔ p ∈ rows ∧ p ≠ last := by
  have whole : rows.dropLast ++ [last] = rows :=
    List.dropLast_append_getLast? last (by rw [endAt]; simp)
  constructor
  · intro member
    have separated : (rows.dropLast ++ [last]).Nodup := whole.symm ▸ unique
    exact ⟨(List.dropLast_sublist rows).subset member,
      (List.nodup_append.mp separated).2.2 p member last List.mem_cons_self⟩
  · rintro ⟨member, distinct⟩
    rw [← whole, List.mem_append, List.mem_singleton] at member
    exact member.resolve_right distinct

def vertexHull (rows : List Point) : Set Position :=
  convexHull ℝ (position '' {p : Point | p ∈ rows})

theorem position_mem_vertexHull {rows : List Point} {p : Point} (member : p ∈ rows) :
    position p ∈ vertexHull rows :=
  subset_convexHull ℝ _ ⟨p, member, rfl⟩

private theorem vertexHull_mono {inner outer : List Point} (contained : inner ⊆ outer) :
    vertexHull inner ⊆ vertexHull outer :=
  convexHull_mono (Set.image_mono (fun _ member => contained member))

theorem tight_of_vertexHull {plane : Plane} {rows : List Point} {p : Position}
    (tight : ∀ a ∈ rows, onPlane plane (position a)) (member : p ∈ vertexHull rows) : onPlane plane p := by
  have included : position '' {a : Point | a ∈ rows} ⊆ {q : Position | onPlane plane q} := by
    rintro _ ⟨a, used, rfl⟩
    exact tight a used
  exact convexHull_min included (onPlane_convex plane) member

private theorem extreme_vertex_of_vertexHull {planes : List Plane} {rows : List Point} {p : Point}
    (feasible : rows ⊆ feasibleVertices planes) (extreme : p ∈ feasibleVertices planes)
    (inside : position p ∈ vertexHull rows) : p ∈ rows := by
  have extremePosition : position p ∈ (regionOfPlanes planes).extremePoints ℝ := by
    rw [← feasibleVertices_eq_extremePoints]
    exact ⟨p, extreme, rfl⟩
  have inRegion : vertexHull rows ⊆ regionOfPlanes planes := by
    apply convexHull_min _ (regionOfPlanes_convex planes)
    rintro _ ⟨a, listed, rfl⟩
    apply extremePoints_subset (𝕜 := ℝ)
    rw [← feasibleVertices_eq_extremePoints]
    exact ⟨a, feasible listed, rfl⟩
  have inSmall := inter_extremePoints_subset_extremePoints_of_subset inRegion ⟨inside, extremePosition⟩
  obtain ⟨a, listed, equal⟩ := extremePoints_convexHull_subset (𝕜 := ℝ) inSmall
  exact position_injective equal ▸ listed

private theorem convex_signed_turn (coordinates : Position →ₗ[ℝ] ℝ × ℝ) (direction : ℝ) (a b : Point) :
    Convex ℝ {p : Position | 0 ≤ direction *
      planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates p)} := by
  rw [convex_iff_add_mem]
  intro p pIn q qIn u v nonnegativeU nonnegativeV total
  let a' := coordinates (position a)
  let b' := coordinates (position b)
  change 0 ≤ direction * planarTurn a' b' (coordinates p) at pIn
  change 0 ≤ direction * planarTurn a' b' (coordinates q) at qIn
  change 0 ≤ direction * planarTurn a' b' (coordinates (u • p + v • q))
  rw [planarTurn_combination coordinates a' b' p q total]
  have boundU := mul_nonneg nonnegativeU pIn
  have boundV := mul_nonneg nonnegativeV qIn
  nlinarith only [boundU, boundV]

theorem planarTurn_nonneg_on_vertexHull (coordinates : Position →ₗ[ℝ] ℝ × ℝ)
    (a b : Point) {rows : List Point}
    (support : ∀ p ∈ rows, 0 ≤ planarTurn (coordinates (position a)) (coordinates (position b))
      (coordinates (position p))) {q : Position} (inside : q ∈ vertexHull rows) :
    0 ≤ planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates q) := by
  have included : position '' {p : Point | p ∈ rows} ⊆
      {q : Position | 0 ≤ 1 * planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates q)} := by
    rintro _ ⟨p, used, rfl⟩
    simpa only [Set.mem_setOf_eq, one_mul] using support p used
  have valid := convexHull_min included (convex_signed_turn coordinates 1 a b) inside
  simpa only [Set.mem_setOf_eq, one_mul] using valid

private theorem supporting_slice (coordinates : Position →ₗ[ℝ] ℝ × ℝ) (direction : ℝ)
    {chain rows : List Point} {first last : Point} {value : ℝ}
    (ordered : chain.Pairwise fun a b => (coordinates (position a)).1 < (coordinates (position b)).1)
    (startAt : chain.head? = some first) (endAt : chain.getLast? = some last) (distinct : first ≠ last)
    (leftBound : (coordinates (position first)).1 ≤ value) (rightBound : value ≤ (coordinates (position last)).1)
    (supported : chain.IsChain fun a b => ∀ p ∈ rows, 0 ≤ direction *
      planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates (position p))) :
    ∃ q ∈ vertexHull chain, (coordinates q).1 = value ∧
      (∀ r ∈ vertexHull rows, (coordinates r).1 = value → 0 ≤ direction * ((coordinates r).2 - (coordinates q).2)) ∧
      ∀ p ∈ chain, (coordinates (position p)).1 = value → (coordinates q).2 = (coordinates (position p)).2 := by
  let level := (LinearMap.fst ℝ ℝ ℝ).comp coordinates
  obtain ⟨earlier, a, b, later, shape, lower, upper, atVertex⟩ := adjacent_level_bracket
    (fun p => (coordinates (position p)).1) ordered startAt endAt distinct leftBound rightBound
  have aListed : a ∈ chain := by rw [shape]; simp
  have bListed : b ∈ chain := by rw [shape]; simp
  have increases : (coordinates (position a)).1 < (coordinates (position b)).1 := by
    rw [shape] at ordered
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 b List.mem_cons_self
  have width := sub_pos.mpr increases
  obtain ⟨q, onEdge, levelEq⟩ := segment_has_level level lower upper
  have qInHull : q ∈ vertexHull chain :=
    (convex_convexHull ℝ _).segment_subset (position_mem_vertexHull aListed) (position_mem_vertexHull bListed) onEdge
  have qOnLine := planarTurn_on_segment coordinates onEdge
  refine ⟨q, qInHull, levelEq, ?_, ?_⟩
  · intro r inRows rLevel
    have support := List.isChain_iff_forall_rel_of_append_cons_cons.mp supported shape
    have inHalfPlane : 0 ≤ direction *
        planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates r) := by
      have included : position '' {p : Point | p ∈ rows} ⊆
          {q : Position | 0 ≤ direction * planarTurn (coordinates (position a))
            (coordinates (position b)) (coordinates q)} := by
        rintro _ ⟨p, used, rfl⟩
        exact support p used
      exact convexHull_min included (convex_signed_turn coordinates direction a b) inRows
    rw [planarTurn_vertical (rLevel.trans levelEq.symm) qOnLine] at inHalfPlane
    exact (mul_nonneg_iff_of_pos_left width).mp (by simpa only [mul_left_comm direction] using inHalfPlane)
  · intro p member atLevel
    have pOnEdge : position p ∈ segment ℝ (position a) (position b) := by
      rcases atVertex p member atLevel with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    have zero := planarTurn_on_segment coordinates pOnEdge
    rw [planarTurn_vertical (atLevel.trans levelEq.symm) qOnLine] at zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left width.ne')).symm

/-- The runtime hull visits exactly the complete tight-vertex roster. Its
two chains can share only the endpoints, which the join includes once. -/
theorem facet_runtime_roster (planes : List Plane) (plane : Plane)
    (normal : plane.normal ≠ ⟨0, 0, 0⟩) (enough : 2 ≤ (facetVertices (feasibleVertices planes) plane).length) :
    (facetHull plane.normal (facetVertices (feasibleVertices planes) plane)).Perm
      (facetVertices (feasibleVertices planes) plane) := by
  let vertices := facetVertices (feasibleVertices planes) plane
  let projection := project plane.normal
  let rows := vertices.mergeSort (facetVertexLE plane.normal)
  let lower := (rows.foldl (extendHull projection) []).reverse
  let upper := rows.reverse.foldl (extendHull projection) []
  let cycle := lower.dropLast ++ upper.reverse.dropLast
  have permutation := List.mergeSort_perm vertices (facetVertexLE plane.normal)
  have size : 2 ≤ rows.length := by rwa [permutation.length_eq]
  have rowsUnique : rows.Nodup := permutation.nodup_iff.mpr (facetVertices_nodup planes plane)
  obtain ⟨first, last, firstAt, lastAt, different⟩ := distinct_endpoints size rowsUnique
  obtain ⟨amount, increasing⟩ := facet_chain_shear planes plane normal
  let coordinates := facetCoordinates plane.normal amount
  let level := (LinearMap.fst ℝ ℝ ℝ).comp coordinates
  let x := fun p : Point => (coordinates (position p)).1
  have order : rows.Pairwise fun a b => x a < x b := by
    refine List.Pairwise.imp ?_ increasing
    intro a b comparison
    simp only [x, coordinates, facetCoordinates_position]
    exact_mod_cast comparison
  have lowerSub : List.Sublist lower rows := by
    simpa only [List.append_nil, List.reverse_reverse] using (foldHull_sublist projection rows []).reverse
  have upperSub : List.Sublist upper rows := by
    simpa only [List.append_nil, List.reverse_reverse] using foldHull_sublist projection rows.reverse []
  have lowerUnique := rowsUnique.sublist lowerSub
  have upperUnique := rowsUnique.sublist upperSub
  obtain ⟨lowerHead, lowerEnd⟩ := foldHull_endpoints projection rows
  obtain ⟨upperHead, upperEnd⟩ := foldHull_endpoints projection rows.reverse
  have lowerFirst : lower.head? = some first := by
    simpa only [lower, List.head?_reverse] using lowerEnd.trans firstAt
  have lowerLast : lower.getLast? = some last := by
    simpa only [lower, List.getLast?_reverse] using lowerHead.trans lastAt
  have upperFirst : upper.head? = some first := upperHead.trans (List.getLast?_reverse.trans firstAt)
  have upperLast : upper.getLast? = some last := upperEnd.trans (List.head?_reverse.trans lastAt)
  have reverseLast : upper.reverse.getLast? = some first := List.getLast?_reverse.trans upperFirst
  have firstIn : first ∈ rows := List.mem_of_head? firstAt
  have lastIn : last ∈ rows := List.mem_of_getLast? lastAt
  have lowerTrim {p : Point} : p ∈ lower.dropLast ↔ p ∈ lower ∧ p ≠ last :=
    dropLast_membership lowerUnique lowerLast
  have upperTrim {p : Point} : p ∈ upper.reverse.dropLast ↔ p ∈ upper ∧ p ≠ first := by
    simpa only [List.mem_reverse] using
      (dropLast_membership (List.nodup_reverse.mpr upperUnique) reverseLast :
        p ∈ upper.reverse.dropLast ↔ p ∈ upper.reverse ∧ p ≠ first)
  have includedLower : lower ⊆ cycle := by
    intro p member
    by_cases atLast : p = last
    · subst p
      exact List.mem_append.mpr (.inr (upperTrim.mpr ⟨List.mem_of_getLast? upperLast, different.symm⟩))
    · exact List.mem_append.mpr (.inl (lowerTrim.mpr ⟨member, atLast⟩))
  have includedUpper : upper ⊆ cycle := by
    intro p member
    by_cases atFirst : p = first
    · subst p
      exact List.mem_append.mpr (.inl (lowerTrim.mpr ⟨List.mem_of_head? lowerFirst, different⟩))
    · exact List.mem_append.mpr (.inr (upperTrim.mpr ⟨member, atFirst⟩))
  have cycleSub : cycle ⊆ rows := by
    intro p member
    rcases List.mem_append.mp member with low | high
    · exact lowerSub.subset (lowerTrim.mp low).1
    · exact upperSub.subset (upperTrim.mp high).1
  have feasible {p : Point} (member : p ∈ rows) : p ∈ feasibleVertices planes :=
    (mem_facetVertices.mp (permutation.mem_iff.mp member)).1
  have tight {p : Point} (member : p ∈ rows) : onPlane plane (position p) :=
    (onPlane_position plane p).mpr (mem_facetVertices.mp (permutation.mem_iff.mp member)).2
  obtain ⟨forward, backward⟩ := facet_runtime_chains_support planes plane normal
  have lowerSupported : lower.IsChain fun a b => ∀ p ∈ rows, 0 ≤ (1 : ℝ) *
      planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates (position p)) := by
    have rational : lower.IsChain fun a b => ∀ p ∈ rows, 0 ≤ turn projection a b p :=
      List.isChain_reverse.mpr forward
    refine List.IsChain.imp ?_ rational
    intro a b support p member
    simp only [one_mul, coordinates, planarTurn_position]
    exact_mod_cast support p member
  have upperSupported : upper.IsChain fun a b => ∀ p ∈ rows, 0 ≤ (-1 : ℝ) *
      planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates (position p)) := by
    refine List.IsChain.imp ?_ backward
    intro a b support p member
    rw [neg_one_mul, ← planarTurn_swap]
    simp only [coordinates, planarTurn_position]
    exact_mod_cast support p member
  have slices (p : Point) (member : p ∈ rows) :
      ∃ low ∈ vertexHull lower, ∃ high ∈ vertexHull upper,
        (coordinates low).1 = x p ∧ (coordinates high).1 = x p ∧
        (∀ q ∈ vertexHull rows, (coordinates q).1 = x p →
          (coordinates low).2 ≤ (coordinates q).2 ∧ (coordinates q).2 ≤ (coordinates high).2) ∧
        (p ∈ lower → (coordinates low).2 = (coordinates (position p)).2) ∧
        (p ∈ upper → (coordinates high).2 = (coordinates (position p)).2) := by
    obtain ⟨leftBound, rightBound⟩ := coordinate_bounds x order firstAt lastAt member
    obtain ⟨low, lowIn, lowLevel, lowSide, lowVertex⟩ := supporting_slice coordinates 1
      (order.sublist lowerSub) lowerFirst lowerLast different leftBound rightBound lowerSupported
    obtain ⟨high, highIn, highLevel, highSide, highVertex⟩ := supporting_slice coordinates (-1)
      (order.sublist upperSub) upperFirst upperLast different leftBound rightBound upperSupported
    refine ⟨low, lowIn, high, highIn, lowLevel, highLevel, ?_, ?_, ?_⟩
    · intro q qIn qLevel
      exact ⟨sub_nonneg.mp (by simpa only [one_mul] using lowSide q qIn qLevel),
        sub_nonpos.mp (by simpa only [neg_one_mul, neg_nonneg] using highSide q qIn qLevel)⟩
    · intro used
      exact lowVertex p used rfl
    · intro used
      exact highVertex p used rfl
  have covers {p : Point} (member : p ∈ rows) : p ∈ cycle := by
    obtain ⟨low, lowIn, high, highIn, lowLevel, highLevel, between, _⟩ := slices p member
    obtain ⟨lowSide, highSide⟩ := between (position p) (position_mem_vertexHull member) rfl
    have vertical : position p ∈ segment ℝ low high :=
      mem_vertical_segment (facetCoordinates_injOn_plane amount normal) (onPlane_convex plane)
        (tight_of_vertexHull (fun _ used => tight (lowerSub.subset used)) lowIn)
        (tight_of_vertexHull (fun _ used => tight (upperSub.subset used)) highIn)
        (tight member) lowLevel highLevel lowSide highSide
    have lowerIn := vertexHull_mono includedLower lowIn
    have upperIn := vertexHull_mono includedUpper highIn
    exact extreme_vertex_of_vertexHull (fun _ used => feasible (cycleSub used)) (feasible member)
      ((convex_convexHull ℝ _).segment_subset lowerIn upperIn vertical)
  have shared {p : Point} (low : p ∈ lower) (high : p ∈ upper) : p = first ∨ p = last := by
    have member := lowerSub.subset low
    obtain ⟨leftBound, rightBound⟩ := coordinate_bounds x order firstAt lastAt member
    obtain ⟨chord, onChord, chordLevel⟩ := segment_has_level level leftBound rightBound
    have chordIn : chord ∈ vertexHull rows :=
      (convex_convexHull ℝ _).segment_subset (position_mem_vertexHull firstIn) (position_mem_vertexHull lastIn) onChord
    obtain ⟨_, _, _, _, _, _, between, lowVertex, highVertex⟩ := slices p member
    obtain ⟨above, below⟩ := between chord chordIn chordLevel
    rw [lowVertex low] at above
    rw [highVertex high] at below
    have same := facetCoordinates_injOn_plane amount normal
      (tight_of_vertexHull (fun _ used => tight used) chordIn) (tight member)
      (Prod.ext chordLevel (le_antisymm below above))
    have withinChord : position p ∈ segment ℝ (position first) (position last) := same ▸ onChord
    have endpoints : ([first, last] : List Point) ⊆ feasibleVertices planes := by
      intro q inPair
      rcases List.mem_cons.mp inPair with rfl | inLast
      · exact feasible firstIn
      · have equal : q = last := List.mem_singleton.mp inLast
        exact equal.symm ▸ feasible lastIn
    have inEndpointHull : position p ∈ vertexHull [first, last] :=
      (convex_convexHull ℝ _).segment_subset (position_mem_vertexHull (by simp))
        (position_mem_vertexHull (by simp)) withinChord
    simpa using extreme_vertex_of_vertexHull endpoints (feasible member) inEndpointHull
  have cycleUnique : cycle.Nodup := by
    refine List.nodup_append.mpr ⟨lowerUnique.sublist (List.dropLast_sublist _),
      (List.nodup_reverse.mpr upperUnique).sublist (List.dropLast_sublist _), ?_⟩
    intro a low b high same
    subst b
    obtain ⟨lowMember, notLast⟩ := lowerTrim.mp low
    obtain ⟨highMember, notFirst⟩ := upperTrim.mp high
    exact (shared lowMember highMember).elim notFirst notLast
  have cyclePerm : cycle.Perm rows :=
    (List.perm_ext_iff_of_nodup cycleUnique rowsUnique).mpr fun _ => ⟨fun member => cycleSub member, fun member => covers member⟩
  exact cyclePerm.trans permutation

/-- For each retained facet, the cyclic runtime roster generates the
whole real supporting face. -/
theorem retained_facet_hull_eq {planes : List Plane} {face : ClippedFacet}
    (compact : IsCompact (regionOfPlanes planes)) (used : face ∈ facets planes (feasibleVertices planes))
    (normal : face.plane.normal ≠ ⟨0, 0, 0⟩) :
    supportingFace planes face.plane = convexHull ℝ (position '' {p : Point | p ∈ face.hull}) := by
  obtain ⟨listed, supports, hull, size⟩ := facets_spec planes (feasibleVertices planes) used
  have enough : 2 ≤ (facetVertices (feasibleVertices planes) face.plane).length := by
    rw [← supports]
    exact le_trans (by decide) size
  have order := facet_runtime_roster planes face.plane normal enough
  rw [supportingFace_eq_convexHull compact listed, hull, supports]
  apply congrArg (fun vertices : Set Point => convexHull ℝ (position '' vertices))
  ext p
  exact order.mem_iff.symm

end

#print axioms adjacent_level_bracket
#print axioms facet_runtime_roster
#print axioms retained_facet_hull_eq

end SciCert.FEM.SpacetimeOverlayFacetRoster
