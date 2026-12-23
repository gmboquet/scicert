import SciCert.FEM.SpacetimeOverlayHull

/-! Work in proof coordinates with strictly ordered abscissae. A rational
shear preserves each projected determinant, so both runtime stack passes
make exactly the same decisions in these coordinates. -/
namespace SciCert.FEM.SpacetimeOverlayChains

open SciCert.FEM.SpacetimeOverlay
  (Point Plane ProjectedLE projectedTurn project turn extendHull facetVertexLE sorted_facetVertices
    feasibleVertices facetVertices facetVertices_nodup mem_facetVertices project_injective_on_plane)

def shear (amount : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 + amount * p.2, p.2)

theorem shear_turn (amount : ℚ) (a b c : ℚ × ℚ) :
    projectedTurn (shear amount a) (shear amount b) (shear amount c) = projectedTurn a b c := by
  simp only [shear, projectedTurn]
  ring

private theorem pair_shear_bound {a b : ℚ × ℚ} (ordered : ProjectedLE a b) (distinct : a ≠ b) :
    ∃ bound : ℚ, 0 < bound ∧ ∀ amount : ℚ, 0 < amount → amount ≤ bound →
      (shear amount a).1 < (shear amount b).1 := by
  rcases ordered with first | ⟨same, second⟩
  · by_cases up : a.2 ≤ b.2
    · refine ⟨1, zero_lt_one, fun amount positive _ => ?_⟩
      exact add_lt_add_of_lt_of_le first (mul_le_mul_of_nonneg_left up positive.le)
    · have gap : 0 < 2 * (a.2 - b.2) := mul_pos (by norm_num) (sub_pos.mpr (lt_of_not_ge up))
      have width : 0 < b.1 - a.1 := sub_pos.mpr first
      refine ⟨(b.1 - a.1) / (2 * (a.2 - b.2)), div_pos width gap, fun amount positive bounded => ?_⟩
      have scaled := mul_le_mul_of_nonneg_right bounded gap.le
      rw [div_mul_cancel₀ _ gap.ne'] at scaled
      have offset := mul_pos positive (sub_pos.mpr (lt_of_not_ge up))
      change a.1 + amount * a.2 < b.1 + amount * b.2
      nlinarith only [scaled, offset]
  · have lower : a.2 < b.2 := lt_of_le_of_ne second fun equal => distinct (Prod.ext same equal)
    refine ⟨1, zero_lt_one, fun amount positive _ => ?_⟩
    change a.1 + amount * a.2 < b.1 + amount * b.2
    rw [same]
    exact add_lt_add_left (mul_lt_mul_of_pos_left lower positive) _

private theorem head_shear_bound (projection : Point → ℚ × ℚ) (a : Point) (rows : List Point)
    (ordered : ∀ b ∈ rows, ProjectedLE (projection a) (projection b) ∧ projection a ≠ projection b) :
    ∃ bound : ℚ, 0 < bound ∧ ∀ amount : ℚ, 0 < amount → amount ≤ bound →
      ∀ b ∈ rows, (shear amount (projection a)).1 < (shear amount (projection b)).1 := by
  induction rows with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons head tail ih =>
    obtain ⟨orderedHead, distinctHead⟩ := ordered head (List.mem_cons_self)
    obtain ⟨firstBound, firstPositive, first⟩ := pair_shear_bound orderedHead distinctHead
    obtain ⟨tailBound, tailPositive, later⟩ :=
      ih (fun b member => ordered b (List.mem_cons_of_mem _ member))
    refine ⟨min firstBound tailBound, lt_min firstPositive tailPositive, ?_⟩
    intro amount positive bounded b member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact first amount positive (bounded.trans (min_le_left _ _))
    · exact later amount positive (bounded.trans (min_le_right _ _)) b inTail

private theorem list_shear_bound (projection : Point → ℚ × ℚ) (rows : List Point)
    (ordered : rows.Pairwise fun a b => ProjectedLE (projection a) (projection b) ∧ projection a ≠ projection b) :
    ∃ bound : ℚ, 0 < bound ∧ ∀ amount : ℚ, 0 < amount → amount ≤ bound →
      rows.Pairwise fun a b => (shear amount (projection a)).1 < (shear amount (projection b)).1 := by
  induction rows with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons head tail ih =>
    obtain ⟨withHead, withTail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨headBound, headPositive, first⟩ := head_shear_bound projection head tail withHead
    obtain ⟨tailBound, tailPositive, later⟩ := ih withTail
    refine ⟨min headBound tailBound, lt_min headPositive tailPositive, ?_⟩
    intro amount positive bounded
    exact List.pairwise_cons.mpr
      ⟨first amount positive (bounded.trans (min_le_left _ _)),
        later amount positive (bounded.trans (min_le_right _ _))⟩

theorem facet_chain_shear (planes : List Plane) (plane : Plane) (normal : plane.normal ≠ ⟨0, 0, 0⟩) :
    let rows := (facetVertices (feasibleVertices planes) plane).mergeSort (facetVertexLE plane.normal)
    ∃ amount : ℚ, rows.Pairwise fun a b =>
      (shear amount (project plane.normal a)).1 < (shear amount (project plane.normal b)).1 := by
  let vertices := facetVertices (feasibleVertices planes) plane
  let rows := vertices.mergeSort (facetVertexLE plane.normal)
  have ordered : rows.Pairwise fun a b => ProjectedLE (project plane.normal a) (project plane.normal b) :=
    sorted_facetVertices _ _
  have unique : rows.Nodup :=
    (List.mergeSort_perm vertices (facetVertexLE plane.normal)).nodup_iff.mpr (facetVertices_nodup planes plane)
  have tight (a : Point) (member : a ∈ rows) :=
    (mem_facetVertices.mp (List.mem_mergeSort.mp member)).2
  have distinct : rows.Pairwise fun a b => project plane.normal a ≠ project plane.normal b := by
    refine unique.imp_of_mem ?_
    intro a b memberA memberB different equal
    exact different (project_injective_on_plane normal (tight a memberA) (tight b memberB) equal)
  obtain ⟨amount, positive, increases⟩ := list_shear_bound (project plane.normal) rows (ordered.and distinct)
  exact ⟨amount, increases amount positive le_rfl⟩

/-- The sorted tight vertices admit strictly increasing coordinates in each
pass, including when several vertices share the first projected coordinate. -/
theorem facet_chain_projections (planes : List Plane) (plane : Plane) (normal : plane.normal ≠ ⟨0, 0, 0⟩) :
    let rows := (facetVertices (feasibleVertices planes) plane).mergeSort (facetVertexLE plane.normal)
    ∃ forward backward : Point → ℚ × ℚ,
      (rows.Pairwise fun a b => (forward a).1 < (forward b).1) ∧
      (rows.reverse.Pairwise fun a b => (backward a).1 < (backward b).1) ∧
      (∀ a b c, turn forward a b c = turn (project plane.normal) a b c) ∧
      (∀ a b c, turn backward a b c = turn (project plane.normal) a b c) := by
  let vertices := facetVertices (feasibleVertices planes) plane
  let rows := vertices.mergeSort (facetVertexLE plane.normal)
  obtain ⟨amount, increases⟩ := facet_chain_shear planes plane normal
  let forward := fun a => shear amount (project plane.normal a)
  let backward := fun a => (-(forward a).1, -(forward a).2)
  have forwardOrder : rows.Pairwise fun a b => (forward a).1 < (forward b).1 :=
    increases
  have forwardTurn (a b c : Point) : turn forward a b c = turn (project plane.normal) a b c :=
    shear_turn amount (project plane.normal a) (project plane.normal b) (project plane.normal c)
  refine ⟨forward, backward, forwardOrder, ?_, forwardTurn, ?_⟩
  · rw [List.pairwise_reverse]
    exact forwardOrder.imp fun ordered => neg_lt_neg ordered
  · intro a b c
    calc
      turn backward a b c = turn forward a b c := by
        simp only [backward, turn, projectedTurn]
        ring
      _ = turn (project plane.normal) a b c := forwardTurn a b c

theorem extendHull_turn_congr (left right : Point → ℚ × ℚ)
    (turns : ∀ a b c, turn left a b c = turn right a b c) (next : Point) :
    ∀ stack, extendHull left stack next = extendHull right stack next
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    by_cases pop : turn right b a next ≤ 0
    · simpa only [extendHull, turns, if_pos pop] using extendHull_turn_congr left right turns next (b :: rest)
    · simp only [extendHull, turns, if_neg pop]

theorem foldHull_turn_congr (left right : Point → ℚ × ℚ)
    (turns : ∀ a b c, turn left a b c = turn right a b c) (rows initial : List Point) :
    rows.foldl (extendHull left) initial = rows.foldl (extendHull right) initial := by
  have steps : extendHull left = extendHull right :=
    funext fun stack => funext fun next => extendHull_turn_congr left right turns next stack
  rw [steps]

theorem extendHull_suffix (projection : Point → ℚ × ℚ) (next : Point) :
    ∀ stack, ∃ removed kept, stack = removed ++ kept ∧ extendHull projection stack next = next :: kept
  | [] => ⟨[], [], rfl, rfl⟩
  | [a] => ⟨[], [a], rfl, rfl⟩
  | a :: b :: rest => by
    by_cases pop : turn projection b a next ≤ 0
    · obtain ⟨removed, kept, previous, result⟩ := extendHull_suffix projection next (b :: rest)
      exact ⟨a :: removed, kept, congrArg (List.cons a) previous,
        by simpa only [extendHull, if_pos pop] using result⟩
    · exact ⟨[], a :: b :: rest, rfl, by simp only [extendHull, if_neg pop]⟩

theorem extendHull_head? (projection : Point → ℚ × ℚ) (next : Point) (stack : List Point) :
    (extendHull projection stack next).head? = some next := by
  obtain ⟨_, _, _, result⟩ := extendHull_suffix projection next stack
  rw [result] <;> rfl

theorem extendHull_getLast?_cons (projection : Point → ℚ × ℚ) (next : Point) :
    ∀ head rest, (extendHull projection (head :: rest) next).getLast? = (head :: rest).getLast?
  | _, [] => rfl
  | a, b :: rest => by
    by_cases pop : turn projection b a next ≤ 0
    · simpa only [extendHull, if_pos pop, List.getLast?_cons_cons] using
        extendHull_getLast?_cons projection next b rest
    · simp only [extendHull, if_neg pop, List.getLast?_cons_cons]

theorem extendHull_sublist (projection : Point → ℚ × ℚ) (next : Point) (stack : List Point) :
    List.Sublist (extendHull projection stack next) (next :: stack) := by
  obtain ⟨removed, kept, roster, result⟩ := extendHull_suffix projection next stack
  rw [result, roster]
  exact (List.sublist_append_right removed kept).cons₂ next

/-- Every stack is a sublist of the inputs in reverse processing order. -/
theorem foldHull_sublist (projection : Point → ℚ × ℚ) (rows initial : List Point) :
    List.Sublist (rows.foldl (extendHull projection) initial) (rows.reverse ++ initial) := by
  induction rows generalizing initial with
  | nil => exact List.Sublist.refl _
  | cons next remaining ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (ih _).trans ((List.append_sublist_append_left _).mpr (extendHull_sublist projection next initial))

private theorem foldHull_head?_cons (projection : Point → ℚ × ℚ) :
    ∀ first rest initial, ((first :: rest).foldl (extendHull projection) initial).head? = (first :: rest).getLast?
  | first, [], initial => extendHull_head? projection first initial
  | first, second :: rest, initial => by
    simpa only [List.foldl_cons, List.getLast?_cons_cons] using
      foldHull_head?_cons projection second rest (extendHull projection initial first)

private theorem foldHull_getLast?_from_cons (projection : Point → ℚ × ℚ) (rows : List Point) (a : Point)
    (initial : List Point) :
    (rows.foldl (extendHull projection) (a :: initial)).getLast? = (a :: initial).getLast? := by
  induction rows generalizing a initial with
  | nil => rfl
  | cons next rest ih =>
    obtain ⟨_, kept, _, nextStack⟩ := extendHull_suffix projection next (a :: initial)
    rw [List.foldl_cons, nextStack, ih, ← nextStack, extendHull_getLast?_cons]

theorem foldHull_endpoints (projection : Point → ℚ × ℚ) (rows : List Point) :
    let stack := rows.foldl (extendHull projection) []
    stack.head? = rows.getLast? ∧ stack.getLast? = rows.head? := by
  cases rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons first rest =>
    exact ⟨foldHull_head?_cons projection first rest [],
      foldHull_getLast?_from_cons projection rest first []⟩

#print axioms facet_chain_shear
#print axioms facet_chain_projections
#print axioms foldHull_turn_congr
#print axioms extendHull_suffix
#print axioms extendHull_head?
#print axioms extendHull_getLast?_cons
#print axioms foldHull_sublist
#print axioms foldHull_endpoints

end SciCert.FEM.SpacetimeOverlayChains
