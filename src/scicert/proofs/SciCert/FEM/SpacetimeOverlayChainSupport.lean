import SciCert.FEM.SpacetimeOverlayChains
import Mathlib.Data.List.Chain

/-! Each edge in a completed monotone-chain stack supports the whole
projected input. During a pop, the tentative edge continues to support
the already considered points to the right of its current start. -/
namespace SciCert.FEM.SpacetimeOverlayChainSupport

open SciCert.FEM.SpacetimeOverlay (Point Plane projectedTurn project turn extendHull
  facetVertexLE facetHull feasibleVertices facetVertices facetVertices_nodup)
open SciCert.FEM.SpacetimeOverlayChains (facet_chain_projections foldHull_turn_congr
  extendHull_head? extendHull_getLast?_cons extendHull_sublist foldHull_endpoints)

private def edgeSlope (projection : Point → ℚ × ℚ) (a b : Point) : ℚ :=
  ((projection b).2 - (projection a).2) / ((projection b).1 - (projection a).1)

private def edgeHeight (projection : Point → ℚ × ℚ) (a b : Point) (x : ℚ) : ℚ :=
  (projection a).2 + edgeSlope projection a b * (x - (projection a).1)

private theorem edgeHeight_left (projection : Point → ℚ × ℚ) (a b : Point) :
    edgeHeight projection a b (projection a).1 = (projection a).2 := by
  simp [edgeHeight]

private theorem edgeHeight_right {projection : Point → ℚ × ℚ} {a b : Point}
    (ordered : (projection a).1 < (projection b).1) :
    edgeHeight projection a b (projection b).1 = (projection b).2 := by
  simp only [edgeHeight, edgeSlope, div_mul_cancel₀ _ (sub_ne_zero.mpr ordered.ne')]
  ring

private theorem turn_eq_height_difference {projection : Point → ℚ × ℚ} {a b : Point}
    (ordered : (projection a).1 < (projection b).1) (p : Point) :
    turn projection a b p =
      ((projection b).1 - (projection a).1) * ((projection p).2 - edgeHeight projection a b (projection p).1) := by
  have scale := div_mul_cancel₀ ((projection b).2 - (projection a).2) (sub_ne_zero.mpr ordered.ne')
  calc
    turn projection a b p =
        ((projection b).1 - (projection a).1) * ((projection p).2 - (projection a).2) -
        (((projection b).2 - (projection a).2) / ((projection b).1 - (projection a).1) *
          ((projection b).1 - (projection a).1)) * ((projection p).1 - (projection a).1) := by
      simp only [scale, turn, projectedTurn]
    _ = _ := by
      simp only [edgeHeight, edgeSlope]
      ring

private theorem turn_nonneg_iff_height {projection : Point → ℚ × ℚ} {a b : Point}
    (ordered : (projection a).1 < (projection b).1) (p : Point) :
    0 ≤ turn projection a b p ↔ edgeHeight projection a b (projection p).1 ≤ (projection p).2 := by
  rw [turn_eq_height_difference ordered, mul_nonneg_iff_of_pos_left (sub_pos.mpr ordered), sub_nonneg]

private theorem turn_nonpos_iff_height {projection : Point → ℚ × ℚ} {a b : Point}
    (ordered : (projection a).1 < (projection b).1) (p : Point) :
    turn projection a b p ≤ 0 ↔ (projection p).2 ≤ edgeHeight projection a b (projection p).1 := by
  rw [turn_eq_height_difference ordered, ← mul_zero ((projection b).1 - (projection a).1),
    mul_le_mul_iff_right₀ (sub_pos.mpr ordered), sub_nonpos]

private theorem turn_self_right (projection : Point → ℚ × ℚ) (a b : Point) :
    turn projection a b b = 0 := by
  simp only [turn, projectedTurn]
  ring

private theorem slope_le_of_crossing {projection : Point → ℚ × ℚ} {a b c d : Point} {left right : ℚ}
    (spread : left < right)
    (leftOrder : edgeHeight projection a b left ≤ edgeHeight projection c d left)
    (rightOrder : edgeHeight projection c d right ≤ edgeHeight projection a b right) :
    edgeSlope projection c d ≤ edgeSlope projection a b := by
  by_contra! overturned
  have positive := mul_pos (sub_pos.mpr overturned) (sub_pos.mpr spread)
  simp only [edgeHeight] at leftOrder rightOrder
  nlinarith only [leftOrder, rightOrder, positive]

private theorem height_le_to_right {projection : Point → ℚ × ℚ} {a b c d : Point} {anchor query : ℚ}
    (slope : edgeSlope projection a b ≤ edgeSlope projection c d) (after : anchor ≤ query)
    (atAnchor : edgeHeight projection a b anchor ≤ edgeHeight projection c d anchor) :
    edgeHeight projection a b query ≤ edgeHeight projection c d query := by
  have gain := mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr after)
  simp only [edgeHeight] at atAnchor ⊢
  nlinarith only [gain, atAnchor]

private theorem height_le_to_left {projection : Point → ℚ × ℚ} {a b c d : Point} {anchor query : ℚ}
    (slope : edgeSlope projection c d ≤ edgeSlope projection a b) (before : query ≤ anchor)
    (atAnchor : edgeHeight projection a b anchor ≤ edgeHeight projection c d anchor) :
    edgeHeight projection a b query ≤ edgeHeight projection c d query := by
  have gain := mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr before)
  simp only [edgeHeight] at atAnchor ⊢
  nlinarith only [gain, atAnchor]

private theorem pop_supports_from_predecessor {projection : Point → ℚ × ℚ} {before top next p : Point}
    (beforeTop : (projection before).1 < (projection top).1)
    (topNext : (projection top).1 < (projection next).1)
    (remove : turn projection before top next ≤ 0)
    (beforePoint : (projection before).1 ≤ (projection p).1)
    (pointNext : (projection p).1 ≤ (projection next).1)
    (oldEdge : 0 ≤ turn projection before top p)
    (rightEdge : (projection top).1 ≤ (projection p).1 → 0 ≤ turn projection top next p) :
    0 ≤ turn projection before next p := by
  have beforeNext := beforeTop.trans topNext
  have nextBelowOld := (turn_nonpos_iff_height beforeTop next).mp remove
  have newSlope : edgeSlope projection before next ≤ edgeSlope projection before top :=
    slope_le_of_crossing beforeNext
      (by rw [edgeHeight_left, edgeHeight_left])
      (by rw [edgeHeight_right beforeNext]; exact nextBelowOld)
  have newBelowOld : edgeHeight projection before next (projection p).1 ≤
      edgeHeight projection before top (projection p).1 :=
    height_le_to_right newSlope beforePoint (by rw [edgeHeight_left, edgeHeight_left])
  by_cases topPoint : (projection top).1 ≤ (projection p).1
  · have newBelowTop : edgeHeight projection before next (projection top).1 ≤ (projection top).2 := by
      rw [← edgeHeight_right beforeTop]
      exact height_le_to_right newSlope beforeTop.le (by rw [edgeHeight_left, edgeHeight_left])
    have topSlope : edgeSlope projection top next ≤ edgeSlope projection before next :=
      slope_le_of_crossing topNext
        (by rw [edgeHeight_left]; exact newBelowTop)
        (by rw [edgeHeight_right topNext, edgeHeight_right beforeNext])
    have belowTopEdge : edgeHeight projection before next (projection p).1 ≤
        edgeHeight projection top next (projection p).1 :=
      height_le_to_left topSlope pointNext (by rw [edgeHeight_right beforeNext, edgeHeight_right topNext])
    exact (turn_nonneg_iff_height beforeNext p).mpr
      (belowTopEdge.trans ((turn_nonneg_iff_height topNext p).mp (rightEdge topPoint)))
  · exact (turn_nonneg_iff_height beforeNext p).mpr
      (newBelowOld.trans ((turn_nonneg_iff_height beforeTop p).mp oldEdge))

/-- Observe edges in processing order while the list itself has the newest
point first. Every input lies in each closed left half-plane. -/
abbrev ChainSupports (projection : Point → ℚ × ℚ) (seen stack : List Point) : Prop :=
  stack.IsChain fun right left => ∀ p ∈ seen, 0 ≤ turn projection left right p

private theorem lift_retained_edges (projection : Point → ℚ × ℚ) (seen : List Point) {before top next : Point}
    (beforeTop : (projection before).1 < (projection top).1)
    (topNext : (projection top).1 < (projection next).1)
    (topSeen : top ∈ seen)
    (topEdge : ∀ p ∈ seen, 0 ≤ turn projection before top p)
    (topEdgeNext : 0 ≤ turn projection before top next) :
    ∀ earlier : List Point,
      (earlier.Pairwise fun a b => (projection b).1 < (projection a).1) →
      (∀ a ∈ earlier, (projection a).1 < (projection top).1) →
      earlier ⊆ seen → ChainSupports projection seen earlier → ChainSupports projection (next :: seen) earlier
  | [], _, _, _, _ => .nil
  | [a], _, _, _, _ => .singleton a
  | right :: left :: rest, ordered, earlierTop, contained, supports => by
    obtain ⟨edge, remaining⟩ := List.isChain_cons_cons.mp supports
    have ascending := (List.pairwise_cons.mp ordered).1 left (by simp)
    have rightTop := earlierTop right List.mem_cons_self
    have earlierSlope : edgeSlope projection left right ≤ edgeSlope projection before top :=
      slope_le_of_crossing rightTop
        (by rw [edgeHeight_right ascending]
            exact (turn_nonneg_iff_height beforeTop right).mp (topEdge right (contained List.mem_cons_self)))
        (by rw [edgeHeight_right beforeTop]
            exact (turn_nonneg_iff_height ascending top).mp (edge top topSeen))
    have earlierBelowNext := height_le_to_right earlierSlope topNext.le (by
      rw [edgeHeight_right beforeTop]
      exact (turn_nonneg_iff_height ascending top).mp (edge top topSeen))
    have edgeNext := (turn_nonneg_iff_height ascending next).mpr
      (earlierBelowNext.trans ((turn_nonneg_iff_height beforeTop next).mp topEdgeNext))
    refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
    · intro p seenP
      rcases List.mem_cons.mp seenP with rfl | prior
      · exact edgeNext
      · exact edge p prior
    · exact lift_retained_edges projection seen beforeTop topNext topSeen topEdge topEdgeNext (left :: rest)
        ordered.of_cons (fun p member => earlierTop p (List.mem_cons_of_mem _ member))
        (fun _ member => contained (List.mem_cons_of_mem _ member)) remaining

private theorem extendHull_supports (projection : Point → ℚ × ℚ) (seen : List Point) (next : Point)
    (increasing : ∀ p ∈ seen, (projection p).1 < (projection next).1) :
    ∀ stack : List Point,
      (stack.Pairwise fun a b => (projection b).1 < (projection a).1) →
      stack ⊆ seen →
      (∀ a, stack.getLast? = some a → ∀ p ∈ seen, (projection a).1 ≤ (projection p).1) →
      (∀ a, stack.head? = some a →
        ∀ p ∈ seen, (projection a).1 ≤ (projection p).1 → 0 ≤ turn projection a next p) →
      ChainSupports projection seen stack →
      ChainSupports projection (next :: seen) (extendHull projection stack next)
  | [], _, _, _, _, _ => .singleton next
  | [top], _, _, oldest, tentative, _ => by
    refine List.isChain_cons_cons.mpr ⟨?_, .singleton top⟩
    intro p seenP
    rcases List.mem_cons.mp seenP with rfl | prior
    · rw [turn_self_right] <;> exact le_rfl
    · exact tentative top rfl p prior (oldest top rfl p prior)
  | top :: before :: rest, ordered, contained, oldest, tentative, supports => by
    obtain ⟨oldEdge, oldTail⟩ := List.isChain_cons_cons.mp supports
    have topSeen : top ∈ seen := contained List.mem_cons_self
    have beforeTop := (List.pairwise_cons.mp ordered).1 before (by simp)
    have topNext := increasing top topSeen
    by_cases pop : turn projection before top next ≤ 0
    · simp only [extendHull, if_pos pop]
      refine extendHull_supports projection seen next increasing (before :: rest) ordered.of_cons
        (fun _ member => contained (List.mem_cons_of_mem _ member))
        (fun a last => oldest a (by rwa [List.getLast?_cons_cons])) ?_ oldTail
      intro a atHead p member beforePoint
      have equal : before = a := Option.some.inj atHead
      subst a
      exact pop_supports_from_predecessor beforeTop topNext pop beforePoint (increasing p member).le
        (oldEdge p member) (tentative top rfl p member)
    · simp only [extendHull, if_neg pop]
      have oldEdgeNext : 0 ≤ turn projection before top next := (lt_of_not_ge pop).le
      have oldSlope : edgeSlope projection before top ≤ edgeSlope projection top next :=
        slope_le_of_crossing topNext
          (by rw [edgeHeight_left, edgeHeight_right beforeTop])
          (by rw [edgeHeight_right topNext]
              exact (turn_nonneg_iff_height beforeTop next).mp oldEdgeNext)
      refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
      · intro p seenP
        rcases List.mem_cons.mp seenP with rfl | prior
        · rw [turn_self_right] <;> exact le_rfl
        · by_cases toRight : (projection top).1 ≤ (projection p).1
          · exact tentative top rfl p prior toRight
          · have belowOld := height_le_to_left oldSlope (le_of_not_ge toRight) (by
              rw [edgeHeight_left, edgeHeight_right beforeTop])
            exact (turn_nonneg_iff_height topNext p).mpr
              (belowOld.trans ((turn_nonneg_iff_height beforeTop p).mp (oldEdge p prior)))
      · refine List.isChain_cons_cons.mpr ⟨?_, ?_⟩
        · intro p seenP
          rcases List.mem_cons.mp seenP with rfl | prior
          · exact oldEdgeNext
          · exact oldEdge p prior
        · exact lift_retained_edges projection seen beforeTop topNext topSeen oldEdge oldEdgeNext (before :: rest)
            ordered.of_cons (List.pairwise_cons.mp ordered).1
            (fun _ member => contained (List.mem_cons_of_mem _ member)) oldTail

private theorem foldHull_supports_from (projection : Point → ℚ × ℚ) (remaining seen stack : List Point)
    (ordered : (seen.reverse ++ remaining).Pairwise fun a b => (projection a).1 < (projection b).1)
    (contained : List.Sublist stack seen) (newest : stack.head? = seen.head?) (oldest : stack.getLast? = seen.getLast?)
    (supports : ChainSupports projection seen stack) :
    ChainSupports projection (remaining.reverse ++ seen) (remaining.foldl (extendHull projection) stack) := by
  induction remaining generalizing seen stack with
  | nil => exact supports
  | cons next tail ih =>
    obtain ⟨past, _, across⟩ := List.pairwise_append.mp ordered
    have seenOrder := List.pairwise_reverse.mp past
    have increasing (p : Point) (member : p ∈ seen) : (projection p).1 < (projection next).1 :=
      across p (List.mem_reverse.mpr member) next List.mem_cons_self
    have beforeAll (a : Point) (last : stack.getLast? = some a) (p : Point) (member : p ∈ seen) :
        (projection a).1 ≤ (projection p).1 := by
      obtain ⟨previous, roster⟩ := List.getLast?_eq_some_iff.mp (oldest.symm.trans last)
      rw [roster] at member seenOrder
      rcases List.mem_append.mp member with prior | same
      · exact ((List.pairwise_append.mp seenOrder).2.2 p prior a List.mem_cons_self).le
      · have equal : p = a := by simpa using same
        rw [equal] <;> exact le_rfl
    have tentative (a : Point) (head : stack.head? = some a) (p : Point) (member : p ∈ seen)
        (after : (projection a).1 ≤ (projection p).1) : 0 ≤ turn projection a next p := by
      obtain ⟨later, roster⟩ := List.head?_eq_some_iff.mp (newest.symm.trans head)
      rw [roster] at member seenOrder
      rcases List.mem_cons.mp member with rfl | laterMember
      · simp [turn, projectedTurn]
      · exact (((List.pairwise_cons.mp seenOrder).1 p laterMember).not_ge after).elim
    have newSupports := extendHull_supports projection seen next increasing stack
      (seenOrder.sublist contained) contained.subset beforeAll tentative supports
    have newOrder : ((next :: seen).reverse ++ tail).Pairwise fun a b => (projection a).1 < (projection b).1 := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ordered
    have newContained := (extendHull_sublist projection next stack).trans (contained.cons₂ next)
    have newOldest : (extendHull projection stack next).getLast? = (next :: seen).getLast? := by
      cases stack with
      | nil =>
        have empty : seen = [] := List.head?_eq_none_iff.mp newest.symm
        subst seen
        rfl
      | cons head others =>
        cases seen with
        | nil => simp at contained
        | cons observed previous =>
          rw [extendHull_getLast?_cons, List.getLast?_cons_cons]
          exact oldest
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldl_cons] using
      ih (next :: seen) (extendHull projection stack next) newOrder newContained
        (extendHull_head? projection next stack) newOldest newSupports

theorem foldHull_supports (projection : Point → ℚ × ℚ) (rows : List Point)
    (ordered : rows.Pairwise fun a b => (projection a).1 < (projection b).1) :
    ChainSupports projection rows (rows.foldl (extendHull projection) []) := by
  have result := foldHull_supports_from projection rows [] [] ordered (List.Sublist.refl _) rfl rfl List.IsChain.nil
  -- The fold theorem records processed points in reverse. Edge support is
  -- quantified by membership, so the result also uses the input order.
  refine List.IsChain.imp ?_ result
  intro a b kept p member
  exact kept p (by simpa only [List.append_nil, List.mem_reverse] using member)

/-- Both actual runtime folds have supporting edges, measured in the original
projection and against the complete tight-vertex roster. -/
theorem facet_runtime_chains_support (planes : List Plane) (plane : Plane) (normal : plane.normal ≠ ⟨0, 0, 0⟩) :
    let rows := (facetVertices (feasibleVertices planes) plane).mergeSort (facetVertexLE plane.normal)
    ChainSupports (project plane.normal) rows (rows.foldl (extendHull (project plane.normal)) []) ∧
    ChainSupports (project plane.normal) rows (rows.reverse.foldl (extendHull (project plane.normal)) []) := by
  obtain ⟨forward, backward, forwardOrder, backwardOrder, forwardTurn, backwardTurn⟩ :=
    facet_chain_projections planes plane normal
  dsimp only
  constructor
  · rw [← foldHull_turn_congr forward _ forwardTurn]
    refine List.IsChain.imp ?_ (foldHull_supports forward _ forwardOrder)
    intro a b kept p member
    rw [← forwardTurn b a p]
    exact kept p member
  · rw [← foldHull_turn_congr backward _ backwardTurn]
    refine List.IsChain.imp ?_ (foldHull_supports backward _ backwardOrder)
    intro a b kept p member
    rw [← backwardTurn b a p]
    exact kept p (List.mem_reverse.mpr member)

theorem distinct_endpoints {rows : List Point} (enough : 2 ≤ rows.length) (unique : rows.Nodup) :
    ∃ first last, rows.head? = some first ∧ rows.getLast? = some last ∧ first ≠ last := by
  rcases rows with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · norm_num at enough
  · norm_num at enough
  · have last := List.getLast?_eq_some_getLast (List.cons_ne_nil second rest)
    refine ⟨first, _, rfl, by simpa only [List.getLast?_cons_cons] using last, ?_⟩
    intro equal
    exact (List.nodup_cons.mp unique).1 (by simpa only [equal] using List.mem_of_getLast? last)

private theorem join_supporting_chains {R : Point → Point → Prop} {lower upper : List Point} {first last : Point}
    (lowerFirst : lower.head? = some first) (lowerLast : lower.getLast? = some last)
    (upperFirst : upper.head? = some last) (upperLast : upper.getLast? = some first)
    (distinct : first ≠ last) (lowerSupports : lower.IsChain R) (upperSupports : upper.IsChain R) :
    let cycle := lower.dropLast ++ upper.dropLast
    cycle.head? = some first ∧ (cycle ++ [first]).IsChain R := by
  obtain ⟨lowerSegment, lowerShape⟩ := List.getLast?_eq_some_iff.mp lowerLast
  obtain ⟨rest, upperShape⟩ := List.head?_eq_some_iff.mp upperFirst
  have segmentHead : lowerSegment.head? = some first := by
    cases lowerSegment with
    | nil =>
      have equal : last = first := Option.some.inj (by simpa only [lowerShape, List.nil_append] using lowerFirst)
      exact (distinct equal.symm).elim
    | cons head tail =>
      rw [lowerShape, List.cons_append] at lowerFirst
      exact lowerFirst
  have lowerShort : lower.dropLast = lowerSegment := by rw [lowerShape, List.dropLast_concat]
  have closeUpper : upper.dropLast ++ [first] = upper :=
    List.dropLast_append_getLast? first (by rw [upperLast]; simp)
  have joined : (lowerSegment ++ upper).IsChain R := by
    rw [upperShape]
    exact List.isChain_split.mpr ⟨lowerShape ▸ lowerSupports, upperShape ▸ upperSupports⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [lowerShort, List.head?_append, segmentHead] <;> rfl
  · rw [lowerShort, List.append_assoc, closeUpper]
    exact joined

/-- Every successive edge of the actual facet hull, including its closing
edge, supports all original tight vertices on its left. -/
theorem facet_runtime_boundary_support (planes : List Plane) (plane : Plane)
    (normal : plane.normal ≠ ⟨0, 0, 0⟩) (enough : 2 ≤ (facetVertices (feasibleVertices planes) plane).length) :
    let vertices := facetVertices (feasibleVertices planes) plane
    let rows := vertices.mergeSort (facetVertexLE plane.normal)
    let cycle := facetHull plane.normal vertices
    ∃ first, rows.head? = some first ∧ cycle.head? = some first ∧
      (cycle ++ [first]).IsChain fun a b => ∀ p ∈ vertices, 0 ≤ turn (project plane.normal) a b p := by
  let vertices := facetVertices (feasibleVertices planes) plane
  let projection := project plane.normal
  let rows := vertices.mergeSort (facetVertexLE plane.normal)
  let lower := (rows.foldl (extendHull projection) []).reverse
  let upper := (rows.reverse.foldl (extendHull projection) []).reverse
  have permutation := List.mergeSort_perm vertices (facetVertexLE plane.normal)
  have size : 2 ≤ rows.length := by rwa [permutation.length_eq]
  have unique : rows.Nodup := permutation.nodup_iff.mpr (facetVertices_nodup planes plane)
  obtain ⟨first, last, firstFound, lastFound, distinct⟩ := distinct_endpoints size unique
  obtain ⟨ascending, descending⟩ := facet_runtime_chains_support planes plane normal
  obtain ⟨lowerHead, lowerEnd⟩ := foldHull_endpoints projection rows
  obtain ⟨upperHead, upperEnd⟩ := foldHull_endpoints projection rows.reverse
  have forward : lower.IsChain fun a b => ∀ p ∈ rows, 0 ≤ turn projection a b p :=
    List.isChain_reverse.mpr ascending
  have backward : upper.IsChain fun a b => ∀ p ∈ rows, 0 ≤ turn projection a b p :=
    List.isChain_reverse.mpr descending
  obtain ⟨anchor, around⟩ := join_supporting_chains
    (by simpa only [lower, List.head?_reverse] using lowerEnd.trans firstFound)
    (by simpa only [lower, List.getLast?_reverse] using lowerHead.trans lastFound)
    (by simpa only [upper, List.head?_reverse] using upperEnd.trans (List.head?_reverse.trans lastFound))
    (by simpa only [upper, List.getLast?_reverse] using upperHead.trans (List.getLast?_reverse.trans firstFound))
    distinct forward backward
  refine ⟨first, firstFound, anchor, List.IsChain.imp ?_ around⟩
  intro a b edge p member
  exact edge p (permutation.mem_iff.mpr member)

#print axioms foldHull_supports
#print axioms facet_runtime_chains_support
#print axioms facet_runtime_boundary_support

end SciCert.FEM.SpacetimeOverlayChainSupport
