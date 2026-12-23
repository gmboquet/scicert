import SciCert.FEM.SpacetimeOverlayGeometry
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.List.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.NormNum

/-! Characterize the exact vertex enumeration by the real supporting
planes. Each retained point is feasible and has three independent tight
constraints, so it is extreme in the clipped region. -/
namespace SciCert.FEM.SpacetimeOverlayVertices

open Filter
open scoped Topology
open SciCert.FEM.SpacetimeOverlay
  (Point Plane Tetrahedron add scale dot cross planeIntersection feasibleVertices feasibleVertices_spec)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position realDot cast_dot halfspace regionOfPlanes mem_regionOfPlanes regionOfPlanes_append tetrahedronRegion)

noncomputable section

def planeDeterminant (a b c : Plane) : ℚ :=
  dot a.normal (cross b.normal c.normal)

private def cramerNumerator (a b c : Plane) : Point :=
  add (scale a.offset (cross b.normal c.normal))
    (add (scale b.offset (cross c.normal a.normal)) (scale c.offset (cross a.normal b.normal)))

private theorem planeIntersection_at_det {a b c : Plane}
    (nonzero : planeDeterminant a b c ≠ 0) :
    planeIntersection a b c = some (scale (planeDeterminant a b c)⁻¹ (cramerNumerator a b c)) := by
  have guardHolds : dot a.normal (cross b.normal c.normal) ≠ 0 := nonzero
  simp [planeIntersection, cramerNumerator, planeDeterminant, guard, guardHolds]

private theorem numerator_equations (a b c : Plane) :
    dot a.normal (cramerNumerator a b c) = a.offset * planeDeterminant a b c ∧
    dot b.normal (cramerNumerator a b c) = b.offset * planeDeterminant a b c ∧
    dot c.normal (cramerNumerator a b c) = c.offset * planeDeterminant a b c := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cramerNumerator, planeDeterminant, add, scale, dot, cross] <;> ring

private theorem cancel_determinant (normal numerator : Point) (denominator offset : ℚ)
    (nonzero : denominator ≠ 0) (numeratorEq : dot normal numerator = offset * denominator) :
    dot normal (scale denominator⁻¹ numerator) = offset := by
  have factor : dot normal (scale denominator⁻¹ numerator) =
      denominator⁻¹ * dot normal numerator := by
    simp only [dot, scale]
    ring
  rw [factor, numeratorEq, mul_comm offset denominator, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]

theorem planeIntersection_equations {a b c : Plane} {p : Point}
    (solved : planeIntersection a b c = some p) :
    planeDeterminant a b c ≠ 0 ∧
      dot a.normal p = a.offset ∧ dot b.normal p = b.offset ∧ dot c.normal p = c.offset := by
  by_cases nonzero : planeDeterminant a b c ≠ 0
  · rw [planeIntersection_at_det nonzero] at solved
    have same := Option.some.inj solved
    subst p
    obtain ⟨first, second, third⟩ := numerator_equations a b c
    exact ⟨nonzero, cancel_determinant _ _ _ _ nonzero first,
      cancel_determinant _ _ _ _ nonzero second, cancel_determinant _ _ _ _ nonzero third⟩
  · have guardFails : ¬ (dot a.normal (cross b.normal c.normal) ≠ 0) := nonzero
    simp [planeIntersection, guard, guardFails] at solved

def onPlane (plane : Plane) (point : Position) : Prop :=
  realDot (position plane.normal) point = (plane.offset : ℝ)

theorem onPlane_position (plane : Plane) (p : Point) :
    onPlane plane (position p) ↔ dot plane.normal p = plane.offset := by
  simp only [onPlane, ← cast_dot, Rat.cast_inj]

private def normalMatrix (a b c : Plane) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![position a.normal, position b.normal, position c.normal]

private theorem normalMatrix_det (a b c : Plane) :
    (normalMatrix a b c).det = (planeDeterminant a b c : ℝ) := by
  rw [Matrix.det_fin_three]
  simp [normalMatrix, planeDeterminant, position, dot, cross, Matrix.cons_val_two] <;> ring

private theorem normalMatrix_apply (a b c : Plane) (p : Position) :
    (normalMatrix a b c).mulVec p =
      ![realDot (position a.normal) p, realDot (position b.normal) p, realDot (position c.normal) p] := by
  funext i
  fin_cases i <;>
    simp [normalMatrix, Matrix.mulVec, dotProduct, realDot, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem independent_planes_unique {a b c : Plane} {x y : Position}
    (independent : planeDeterminant a b c ≠ 0)
    (xTight : onPlane a x ∧ onPlane b x ∧ onPlane c x)
    (yTight : onPlane a y ∧ onPlane b y ∧ onPlane c y) : x = y := by
  have detNonzero : (normalMatrix a b c).det ≠ 0 := by
    rw [normalMatrix_det]
    exact_mod_cast independent
  have unique : Function.Injective (normalMatrix a b c).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((normalMatrix a b c).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr detNonzero))
  apply unique
  simp only [onPlane] at xTight yTight
  simp only [normalMatrix_apply, xTight.1, xTight.2.1, xTight.2.2, yTight.1, yTight.2.1, yTight.2.2]

/-- The rational solver finds the unique real intersection whenever the
three supporting planes have independent normals. -/
theorem planeIntersection_position_iff {a b c : Plane} {x : Position}
    (independent : planeDeterminant a b c ≠ 0) :
    (∃ p, planeIntersection a b c = some p ∧ position p = x) ↔
      onPlane a x ∧ onPlane b x ∧ onPlane c x := by
  constructor
  · rintro ⟨p, solved, rfl⟩
    obtain ⟨_, first, second, third⟩ := planeIntersection_equations solved
    exact ⟨(onPlane_position a p).mpr first, (onPlane_position b p).mpr second,
      (onPlane_position c p).mpr third⟩
  · intro tight
    let p := scale (planeDeterminant a b c)⁻¹ (cramerNumerator a b c)
    have solved : planeIntersection a b c = some p := planeIntersection_at_det independent
    obtain ⟨_, first, second, third⟩ := planeIntersection_equations solved
    exact ⟨p, solved, independent_planes_unique independent
      ⟨(onPlane_position a p).mpr first, (onPlane_position b p).mpr second,
        (onPlane_position c p).mpr third⟩ tight⟩

theorem feasibleVertices_real_iff {planes : List Plane} {x : Position} :
    x ∈ position '' {p | p ∈ feasibleVertices planes} ↔
      x ∈ regionOfPlanes planes ∧
      ∃ a b c, List.Sublist [a, b, c] planes ∧ planeDeterminant a b c ≠ 0 ∧
        onPlane a x ∧ onPlane b x ∧ onPlane c x := by
  constructor
  · rintro ⟨p, retained, rfl⟩
    obtain ⟨feasible, a, b, c, selected, solved⟩ := feasibleVertices_spec.mp retained
    have independent := (planeIntersection_equations solved).1
    refine ⟨mem_regionOfPlanes.mpr ?_, a, b, c, selected, independent,
      (planeIntersection_position_iff independent).mp ⟨p, solved, rfl⟩⟩
    intro plane listed
    change realDot (position plane.normal) (position p) ≤ (plane.offset : ℝ)
    rw [← cast_dot]
    exact_mod_cast (feasible plane listed)
  · rintro ⟨feasible, a, b, c, selected, independent, tight⟩
    obtain ⟨p, solved, rfl⟩ := (planeIntersection_position_iff independent).mpr tight
    refine ⟨p, feasibleVertices_spec.mpr ⟨?_, a, b, c, selected, solved⟩, rfl⟩
    intro plane listed
    have bound := mem_regionOfPlanes.mp feasible plane listed
    change realDot (position plane.normal) (position p) ≤ (plane.offset : ℝ) at bound
    rw [← cast_dot] at bound
    exact_mod_cast bound

private theorem onPlane_of_openSegment {plane : Plane} {x y z : Position}
    (first : y ∈ halfspace plane) (second : z ∈ halfspace plane)
    (between : x ∈ openSegment ℝ y z) (tight : onPlane plane x) : onPlane plane y := by
  obtain ⟨u, v, hu, hv, total, same⟩ := between
  let n := position plane.normal
  change realDot n y ≤ (plane.offset : ℝ) at first
  change realDot n z ≤ (plane.offset : ℝ) at second
  change realDot n x = (plane.offset : ℝ) at tight
  change realDot n y = (plane.offset : ℝ)
  by_contra unequal
  have strictlyBelow := lt_of_le_of_ne first unequal
  have weighted := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left strictlyBelow hu)
    (mul_le_mul_of_nonneg_left second hv.le)
  have linear : realDot n x = u * realDot n y + v * realDot n z := by
    rw [← same]
    simp only [realDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← linear, tight, ← add_mul, total, one_mul] at weighted
  exact (lt_irrefl _ weighted)

/-- Every enumerated point is extreme. A feasible segment through a tight
triple lies in all three planes and therefore has equal endpoints. -/
theorem feasibleVertices_extreme (planes : List Plane) :
    position '' {p | p ∈ feasibleVertices planes} ⊆ (regionOfPlanes planes).extremePoints ℝ := by
  intro x retained
  obtain ⟨feasible, a, b, c, selected, independent, tight⟩ := feasibleVertices_real_iff.mp retained
  refine mem_extremePoints_iff_left.mpr ⟨feasible, ?_⟩
  intro y left z right between
  have endpoint (plane : Plane) (listed : plane ∈ planes) (active : onPlane plane x) : onPlane plane y :=
    onPlane_of_openSegment (mem_regionOfPlanes.mp left plane listed)
      (mem_regionOfPlanes.mp right plane listed) between active
  exact independent_planes_unique independent
    ⟨endpoint a (selected.subset (by simp)) tight.1, endpoint b (selected.subset (by simp)) tight.2.1,
      endpoint c (selected.subset (by simp)) tight.2.2⟩ tight

theorem clippedVertices_extreme (left right : Tetrahedron) :
    position '' {p | p ∈ feasibleVertices (left.planes ++ right.planes)} ⊆
      (tetrahedronRegion left ∩ tetrahedronRegion right).extremePoints ℝ := by
  change _ ⊆ (regionOfPlanes left.planes ∩ regionOfPlanes right.planes).extremePoints ℝ
  rw [← regionOfPlanes_append]
  exact feasibleVertices_extreme _

private theorem eventually_feasible_along {planes : List Plane} {x d : Position}
    (feasible : x ∈ regionOfPlanes planes)
    (tangent : ∀ plane ∈ planes, onPlane plane x → realDot (position plane.normal) d = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x + t • d ∈ regionOfPlanes planes := by
  classical
  have allPlanes : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ plane ∈ planes.toFinset, x + t • d ∈ halfspace plane := by
    apply (eventually_all_finset planes.toFinset).mpr
    intro plane member
    have listed := List.mem_toFinset.mp member
    let n := position plane.normal
    have evaluation (t : ℝ) : realDot n (x + t • d) = realDot n x + t * realDot n d := by
      simp only [realDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    by_cases active : onPlane plane x
    · have stays := tangent plane listed active
      change realDot n x = (plane.offset : ℝ) at active
      apply Eventually.of_forall
      intro t
      change realDot n (x + t • d) ≤ (plane.offset : ℝ)
      rw [evaluation, stays, mul_zero, add_zero, active] <;> exact le_rfl
    · have bound : realDot n x ≤ (plane.offset : ℝ) := mem_regionOfPlanes.mp feasible plane listed
      have strict : realDot n x < (plane.offset : ℝ) := lt_of_le_of_ne bound active
      have near : ∀ᶠ t in 𝓝 (0 : ℝ), realDot n x + t * realDot n d < (plane.offset : ℝ) := by
        apply (isOpen_lt (continuous_const.add (continuous_id.mul continuous_const))
          continuous_const).mem_nhds
        simpa using strict
      exact near.mono fun t within => by
        change realDot n (x + t • d) ≤ (plane.offset : ℝ)
        rw [evaluation]
        exact within.le
  exact allPlanes.mono fun _ all => mem_regionOfPlanes.mpr
    fun plane listed => all plane (List.mem_toFinset.mpr listed)

/-- An extreme point cannot move in a direction annihilated by every
active plane. The inactive constraints remain strict in a neighborhood. -/
theorem extreme_active_tangent_zero {planes : List Plane} {x d : Position}
    (extreme : x ∈ (regionOfPlanes planes).extremePoints ℝ)
    (tangent : ∀ plane ∈ planes, onPlane plane x → realDot (position plane.normal) d = 0) : d = 0 := by
  obtain ⟨feasible, extremePoint⟩ := mem_extremePoints_iff_left.mp extreme
  obtain ⟨ε, positive, neighborhood⟩ := Metric.mem_nhds_iff.mp (eventually_feasible_along feasible tangent)
  let step := ε / 2
  have stepPositive : 0 < step := half_pos positive
  have smallPlus : step ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos stepPositive]
    dsimp [step]
    linarith
  have smallMinus : -step ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos stepPositive]
    dsimp [step]
    linarith
  have plus : x + step • d ∈ regionOfPlanes planes := neighborhood smallPlus
  have minus : x + (-step) • d ∈ regionOfPlanes planes := neighborhood smallMinus
  have midpoint : x ∈ openSegment ℝ (x + step • d) (x + (-step) • d) := by
    refine ⟨(1 / 2 : ℝ), 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have same := extremePoint _ plus _ minus midpoint
  funext i
  have coordinate := congrFun same i
  change x i + step * d i = x i at coordinate
  have vanishes : step * d i = 0 := by linarith
  exact (mul_eq_zero.mp vanishes).resolve_left stepPositive.ne'

private def normals (planes : List Plane) (i : Fin planes.length) : Position :=
  position planes[i.val].normal

private theorem normals_cons (plane : Plane) (rest : List Plane) :
    normals (plane :: rest) = Fin.cons (position plane.normal) (normals rest) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private def normalSpan (planes : List Plane) : Submodule ℝ Position :=
  Submodule.span ℝ (Set.range (normals planes))

private theorem normalSpan_cons (plane : Plane) (rest : List Plane) :
    normalSpan (plane :: rest) =
      Submodule.span ℝ ({position plane.normal} : Set Position) ⊔ normalSpan rest := by
  simp only [normalSpan, normals_cons, Fin.range_cons, Submodule.span_insert]

/-- Select a basis from the list without changing mesh order. A plane is
retained precisely when its normal enlarges the span selected from the tail. -/
private theorem exists_independent_sublist (planes : List Plane) :
    ∃ retained, List.Sublist retained planes ∧ normalSpan retained = normalSpan planes ∧
      LinearIndependent ℝ (normals retained) := by
  classical
  induction planes with
  | nil =>
    haveI : IsEmpty (Fin ([] : List Plane).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨[], List.Sublist.slnil, rfl, linearIndependent_empty_type⟩
  | cons plane rest ih =>
    obtain ⟨retained, listed, sameSpan, independent⟩ := ih
    by_cases inSpan : position plane.normal ∈ normalSpan rest
    · have inclusion : Submodule.span ℝ ({position plane.normal} : Set Position) ≤ normalSpan rest :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr inSpan)
      have unneeded : normalSpan (plane :: rest) = normalSpan rest :=
        (normalSpan_cons plane rest).trans (sup_eq_right.mpr inclusion)
      exact ⟨retained, List.Sublist.cons plane listed, sameSpan.trans unneeded.symm, independent⟩
    · have outside : position plane.normal ∉ normalSpan retained := by
        rw [sameSpan]
        exact inSpan
      refine ⟨plane :: retained, List.Sublist.cons₂ plane listed, ?_, ?_⟩
      · simp only [normalSpan_cons, sameSpan]
      · rw [normals_cons]
        exact independent.fin_cons outside

private theorem functional_as_dot (functional : Position →ₗ[ℝ] ℝ) (point : Position) :
    functional point = realDot point (fun i => functional (Pi.single i (1 : ℝ))) := by
  have expansion : point =
      point 0 • (Pi.single 0 (1 : ℝ) : Position) + point 1 • (Pi.single 1 (1 : ℝ) : Position) + point 2 • (Pi.single 2 (1 : ℝ) : Position) := by
    funext i
    fin_cases i <;> simp [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    functional point = functional
        (point 0 • (Pi.single 0 (1 : ℝ) : Position) + point 1 • (Pi.single 1 (1 : ℝ) : Position) + point 2 • (Pi.single 2 (1 : ℝ) : Position)) :=
      congrArg functional expansion
    _ = _ := by simp [realDot, map_add, map_smul, smul_eq_mul]

private def activePlanes (planes : List Plane) (x : Position) : List Plane :=
  planes.filter fun plane => @decide (onPlane plane x) (Classical.propDecidable _)

private theorem mem_activePlanes {planes : List Plane} {x : Position} {plane : Plane} :
    plane ∈ activePlanes planes x ↔ plane ∈ planes ∧ onPlane plane x := by
  simp only [activePlanes, List.mem_filter, decide_eq_true_eq]

private theorem active_normals_span_top {planes : List Plane} {x : Position}
    (extreme : x ∈ (regionOfPlanes planes).extremePoints ℝ) :
    normalSpan (activePlanes planes x) = ⊤ := by
  classical
  let active := activePlanes planes x
  change normalSpan active = ⊤
  by_contra proper
  obtain ⟨functional, nonzero, annihilates⟩ := (normalSpan active).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr proper)
  let direction : Position := fun i => functional (Pi.single i (1 : ℝ))
  have tangent : ∀ plane ∈ planes, onPlane plane x → realDot (position plane.normal) direction = 0 := by
    intro plane listed tight
    have selected : plane ∈ active := mem_activePlanes.mpr ⟨listed, tight⟩
    obtain ⟨index, bound, exactPlane⟩ := List.mem_iff_getElem.mp selected
    have present : position plane.normal ∈ normalSpan active :=
      Submodule.subset_span ⟨⟨index, bound⟩, by simp only [normals, exactPlane]⟩
    have zero := LinearMap.mem_ker.mp (annihilates present)
    rw [functional_as_dot] at zero
    exact zero
  have directionZero := extreme_active_tangent_zero extreme tangent
  apply nonzero
  apply LinearMap.ext
  intro point
  change functional point = 0
  rw [functional_as_dot]
  change realDot point direction = 0
  simp [directionZero, realDot]

private theorem determinant_of_independent_rows {a b c : Plane}
    (independent : LinearIndependent ℝ (normals [a, b, c])) : planeDeterminant a b c ≠ 0 := by
  have rows : (normalMatrix a b c).row = normals [a, b, c] := by
    funext i j
    fin_cases i <;> rfl
  have independentRows : LinearIndependent ℝ (normalMatrix a b c).row := by
    rw [rows]
    exact independent
  have matrixUnit : IsUnit (normalMatrix a b c) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp independentRows
  have nonzero : (normalMatrix a b c).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((normalMatrix a b c).isUnit_iff_isUnit_det.mp matrixUnit)
  rw [normalMatrix_det] at nonzero
  exact_mod_cast nonzero

theorem extreme_active_independent_triple {planes : List Plane} {x : Position}
    (extreme : x ∈ (regionOfPlanes planes).extremePoints ℝ) :
    ∃ a b c, List.Sublist [a, b, c] planes ∧ planeDeterminant a b c ≠ 0 ∧
      onPlane a x ∧ onPlane b x ∧ onPlane c x := by
  classical
  let active := activePlanes planes x
  have full : normalSpan active = ⊤ := active_normals_span_top extreme
  obtain ⟨retained, selected, sameSpan, independent⟩ := exists_independent_sublist active
  have dimension : Module.finrank ℝ (normalSpan retained) = retained.length := by
    simpa only [normalSpan, Fintype.card_fin] using finrank_span_eq_card independent
  have length : retained.length = 3 := by
    rw [sameSpan, full, finrank_top, Module.finrank_pi, Fintype.card_fin] at dimension
    exact dimension.symm
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp length
  have activeOn (plane : Plane) (listed : plane ∈ [a, b, c]) : onPlane plane x :=
    (mem_activePlanes.mp (selected.subset listed)).2
  have allListed : List.Sublist active planes := by
    change List.Sublist (activePlanes planes x) planes
    unfold activePlanes
    exact List.filter_sublist
  exact ⟨a, b, c, selected.trans allListed, determinant_of_independent_rows independent,
    activeOn a (by simp), activeOn b (by simp), activeOn c (by simp)⟩

theorem feasibleVertices_eq_extremePoints (planes : List Plane) :
    position '' {p | p ∈ feasibleVertices planes} = (regionOfPlanes planes).extremePoints ℝ := by
  apply (feasibleVertices_extreme planes).antisymm
  intro x extreme
  exact feasibleVertices_real_iff.mpr
    ⟨(mem_extremePoints_iff_left.mp extreme).1, extreme_active_independent_triple extreme⟩

end

#print axioms planeIntersection_equations
#print axioms planeIntersection_position_iff
#print axioms feasibleVertices_real_iff
#print axioms feasibleVertices_extreme
#print axioms clippedVertices_extreme
#print axioms extreme_active_tangent_zero
#print axioms extreme_active_independent_triple
#print axioms feasibleVertices_eq_extremePoints

end SciCert.FEM.SpacetimeOverlayVertices
