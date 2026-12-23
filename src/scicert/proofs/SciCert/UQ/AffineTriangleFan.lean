import SciCert.UQ.AffineRegionBounds

/-! A radial fan is a proposal for integrating a bounded clipped region. The
checker derives coverage from the original half-planes, validates each
triangle, and only discards a leaf with a checked null-domain witness. -/
namespace SciCert.UQ.AffineTriangleFan

open AffinePolygonMoments AffineRegionBounds
open SciCert.FEM.SimplexIntegration
open MeasureTheory Set

def orientation (t : Triangle) : ℚ := if 0 < t.det then 1 else -1

def across (a b : Point) : Form :=
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  ⟨dy*a.1-dx*a.2,-dy,dx⟩

def edge (t : Triangle) (a b : Point) : Form := (across a b).scale (orientation t)

def sides (t : Triangle) : List Form := [edge t t.a t.b, edge t t.b t.c, edge t t.c t.a]

private theorem across_eval (a b c : Point) : (across a b).eval c = determinant a b c := by
  simp [across,Form.eval,determinant]
  ring

private theorem det_cycle (a b c : Point) : determinant b c a = determinant a b c := by
  simp [determinant]
  ring

@[simp] private theorem det_first (a b : Point) : determinant a b a = 0 := by
  simp [determinant]

@[simp] private theorem det_second (a b : Point) : determinant a b b = 0 := by
  simp [determinant, mul_comm]

private theorem edge_eval (t : Triangle) (a b c : Point) :
    (edge t a b).eval c = orientation t * determinant a b c := by
  rw [← across_eval]
  simp [edge,Form.eval,Form.scale]
  ring

private theorem orient_pos (t : Triangle) (h : t.det ≠ 0) : 0 < orientation t * t.det := by
  by_cases pos : 0 < t.det
  · simpa [orientation,pos] using pos
  · simpa [orientation,pos] using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt pos) h)

noncomputable def realCell (t : Triangle) (h : t.det ≠ 0) : Cell 2 :=
  triangleCell t.a t.b t.c h

theorem triangle_domain (t : Triangle) (h : t.det ≠ 0) :
    domain (sides t) = (realCell t h).domain := by
  let cell := realCell t h
  have factor : 0 < ((orientation t * t.det : ℚ) : ℝ) := by exact_mod_cast orient_pos t h
  have entry (x : Coordinates 2) : cell.map x ∈ domain (sides t) ↔ x ∈ reference 2 := by
    have s₁ : (edge t t.a t.b).realValue (cell.map x) = (orientation t * t.det : ℚ) * x 1 := by
      rw [show cell = triangleCell t.a t.b t.c h from rfl, triangle_affine_value]
      simp [edge_eval, Triangle.det]
    have s₂ : (edge t t.b t.c).realValue (cell.map x) = (orientation t * t.det : ℚ) * height x := by
      rw [show cell = triangleCell t.a t.b t.c h from rfl, triangle_affine_value]
      simp [edge_eval, Triangle.det, det_cycle t.a t.b t.c]
    have s₃ : (edge t t.c t.a).realValue (cell.map x) = (orientation t * t.det : ℚ) * x 0 := by
      rw [show cell = triangleCell t.a t.b t.c h from rfl, triangle_affine_value]
      simp [edge_eval, Triangle.det, det_cycle t.b t.c t.a, det_cycle t.a t.b t.c]
    simp only [mem_domain, sides, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_true_iff,
      and_true, s₁, s₂, s₃, reference, mem_setOf_eq, Fin.forall_fin_two, Fin.sum_univ_two, height]
    constructor
    · rintro ⟨last,top,first⟩
      exact ⟨⟨nonneg_of_mul_nonneg_right first factor, nonneg_of_mul_nonneg_right last factor⟩,
        sub_nonneg.mp (nonneg_of_mul_nonneg_right top factor)⟩
    · rintro ⟨⟨first,last⟩,top⟩
      exact ⟨mul_nonneg factor.le last, mul_nonneg factor.le (sub_nonneg.mpr top),
        mul_nonneg factor.le first⟩
  ext y
  constructor
  · intro hy
    refine ⟨cell.inverse y, ?_,cell.map_inverse y⟩
    apply (entry (cell.inverse y)).mp
    simpa only [cell.map_inverse] using hy
  · rintro ⟨x,hx,rfl⟩
    exact (entry x).mpr hx

def vertexChecks (rows : List Form) (t : Triangle) : Bool :=
  rows.all fun f => decide (0 ≤ f.eval t.a ∧ 0 ≤ f.eval t.b ∧ 0 ≤ f.eval t.c)

private theorem vertices_sound {rows : List Form} {t : Triangle} (h : t.det ≠ 0)
    (pass : vertexChecks rows t = true) : (realCell t h).domain ⊆ domain rows := by
  rintro y ⟨x,hx,rfl⟩
  intro f hf
  have checked := List.all_eq_true.mp pass f hf
  obtain ⟨left,middle,right⟩ := of_decide_eq_true checked
  have hl : (0 : ℝ) ≤ (f.eval t.a : ℝ) := by exact_mod_cast left
  have hm : (0 : ℝ) ≤ (f.eval t.b : ℝ) := by exact_mod_cast middle
  have hr : (0 : ℝ) ≤ (f.eval t.c : ℝ) := by exact_mod_cast right
  rw [realCell, triangle_affine_value]
  exact add_nonneg (add_nonneg (mul_nonneg hl (height_nonnegative hx)) (mul_nonneg hm (hx.1 0)))
    (mul_nonneg hr (hx.1 1))

def «matches» (rows : List Form) (t : Triangle) : Bool :=
  (decide (t.det ≠ 0) && vertexChecks rows t) && (sides t).all (implies rows)

theorem matches_sound {rows : List Form} {t : Triangle} (pass : «matches» rows t = true) :
    ∃ h : t.det ≠ 0, domain rows = (realCell t h).domain := by
  simp only [«matches», Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨nd,inscribed⟩,covers⟩ := pass
  refine ⟨nd,subset_antisymm ?_ (vertices_sound nd inscribed)⟩
  intro x hx
  rw [← triangle_domain t nd]
  intro f hf
  exact implies_sound (List.all_eq_true.mp covers f hf) hx

inductive Partition where
  | null
  | leaf (triangle : Triangle)
  | split (form : Form) (left right : Partition)

def Partition.valid (rows : List Form) : Partition → Bool
  | .null => nullDomain rows
  | .leaf t => «matches» rows t
  | .split f l r => (nonconstant f && l.valid (f :: rows)) && r.valid (f.reverse :: rows)

def Partition.moment (factors : List Form) : Partition → ℚ
  | .null => 0
  | .leaf t => t.moment factors
  | .split _ l r => l.moment factors + r.moment factors

private theorem split_union (rows : List Form) (f : Form) :
    domain (f :: rows) ∪ domain (f.reverse :: rows) = domain rows := by
  rw [domain_cons, domain_cons]
  ext x
  simp only [mem_union, mem_inter_iff, mem_setOf_eq, reverse_value, neg_nonneg]
  exact ⟨fun h => h.elim And.left And.left,
    fun hx => (le_total 0 (f.realValue x)).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)⟩

private theorem split_null (rows : List Form) (f : Form) (vary : nonconstant f = true) :
    AEDisjoint volume (domain (f :: rows)) (domain (f.reverse :: rows)) := by
  apply measure_mono_null _ (line_null vary)
  intro x hx
  have lo := (mem_domain _ x).mp hx.1 f (by simp)
  have hi := (mem_domain _ x).mp hx.2 f.reverse (by simp)
  rw [reverse_value,neg_nonneg] at hi
  exact le_antisymm hi lo

noncomputable def factorValue (factors : List Form) (x : Coordinates 2) : ℝ :=
  (factors.map (fun f => f.realValue x)).prod

private theorem factorValue_continuous (factors : List Form) : Continuous (factorValue factors) := by
  induction factors with
  | nil => exact continuous_const
  | cons f rest ih =>
    simpa only [factorValue, List.map_cons, List.prod_cons] using (realValue_continuous f).mul ih

theorem Partition.integrable_sound (tree : Partition) (rows : List Form) (f : Coordinates 2 → ℝ)
    (check : tree.valid rows = true) (continuous : Continuous f) : IntegrableOn f (domain rows) := by
  induction tree generalizing rows with
  | null => exact IntegrableOn.of_measure_zero (nullDomain_sound check)
  | leaf t =>
    obtain ⟨nd,equality⟩ := matches_sound check
    rw [equality]
    exact continuous.continuousOn.integrableOn_compact (realCell t nd).domain_compact
  | split cut l r ihl ihr =>
    simp only [Partition.valid, Bool.and_eq_true] at check
    rw [← split_union rows cut]
    exact (ihl _ check.1.2).union (ihr _ check.2)

theorem Partition.integral_sound (tree : Partition) (rows factors : List Form)
    (check : tree.valid rows = true) (integrable : IntegrableOn (factorValue factors) (domain rows)) :
    (tree.moment factors : ℝ) = ∫ x in domain rows, factorValue factors x := by
  induction tree generalizing rows with
  | null =>
    simp only [Partition.moment, Rat.cast_zero]
    exact (setIntegral_measure_zero _ (nullDomain_sound check)).symm
  | leaf t =>
    obtain ⟨nd,equality⟩ := matches_sound check
    rw [equality]
    exact triangle_integral t.a t.b t.c nd factors
  | split f l r ihl ihr =>
    simp only [Partition.valid, Bool.and_eq_true] at check
    have withinLeft : domain (f :: rows) ⊆ domain rows := by rw [domain_cons]; exact inter_subset_left
    have withinRight : domain (f.reverse :: rows) ⊆ domain rows := by rw [domain_cons]; exact inter_subset_left
    rw [← split_union rows f, integral_union_ae (split_null rows f check.1.1)
      (domain_closed _).measurableSet.nullMeasurableSet (integrable.mono_set withinLeft)
      (integrable.mono_set withinRight)]
    simp only [Partition.moment,Rat.cast_add]
    rw [ihl _ check.1.2 (integrable.mono_set withinLeft), ihr _ check.2 (integrable.mono_set withinRight)]

def radial : List Triangle → Partition
  | [] => .null
  | t :: tail =>
    if tail.isEmpty then .leaf t else .split (edge t t.c t.a) (.leaf t) (radial tail)

private theorem leaf_covered (rows target : List Form) (t : Triangle) (valid : «matches» rows t = true)
    (checked : vertexChecks target t = true) :
    (volume : Measure (Coordinates 2)) (domain rows \ domain target) = 0 := by
  obtain ⟨nd, same⟩ := matches_sound valid
  have sub : domain rows ⊆ domain target := by
    rw [same]
    exact vertices_sound nd checked
  rw [diff_eq_empty.mpr sub, measure_empty]

private theorem radial_covered (ts : List Triangle) (rows target : List Form)
    (valid : (radial ts).valid rows = true) (checked : ∀ t ∈ ts, vertexChecks target t = true) :
    (volume : Measure (Coordinates 2)) (domain rows \ domain target) = 0 := by
  induction ts generalizing rows with
  | nil => exact measure_mono_null Set.diff_subset (nullDomain_sound valid)
  | cons t tail ih =>
    cases tail with
    | nil => exact leaf_covered rows target t valid (checked t (by simp))
    | cons next rest =>
      let cut := edge t t.c t.a
      change ((nonconstant cut && «matches» (cut :: rows) t) &&
        (radial (next :: rest)).valid (cut.reverse :: rows)) = true at valid
      simp only [Bool.and_eq_true] at valid
      have left := leaf_covered (cut :: rows) target t valid.1.2 (checked t (by simp))
      have right := ih (cut.reverse :: rows) valid.2
        (fun q h => checked q (List.mem_cons.mpr (Or.inr h)))
      have cover : domain rows \ domain target =
          (domain (cut :: rows) \ domain target) ∪ (domain (cut.reverse :: rows) \ domain target) := by
        rw [← split_union rows cut]
        ext x
        simp only [Set.mem_diff, Set.mem_union]
        tauto
      rw [cover]
      exact measure_union_null left right

private theorem radial_moment (ts : List Triangle) (factors : List Form) :
    (radial ts).moment factors = (ts.map (fun t => t.moment factors)).sum := by
  induction ts with
  | nil => rfl
  | cons t tail ih =>
    cases tail with
    | nil => simp [radial, Partition.moment]
    | cons next rest =>
      change t.moment factors + (radial (next :: rest)).moment factors =
        t.moment factors + (((next :: rest).map fun v => v.moment factors).sum)
      rw [ih]

private theorem filter_moment (ts : List Triangle) (factors : List Form) :
    ((ts.filter (fun t => decide (t.det ≠ 0))).map (fun t => t.moment factors)).sum =
      (ts.map (fun t => t.moment factors)).sum := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.filter_cons]
    by_cases h : t.det = 0
    · have zero : t.moment factors = 0 := if_pos h
      have skip : decide (t.det ≠ 0) = false := by simp [h]
      simpa only [skip, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, zero, zero_add] using ih
    · have keep : decide (t.det ≠ 0) = true := by simp [h]
      simp only [keep, if_true, List.map_cons, List.sum_cons, ih]

def verified (rows : List Form) (p : Polygon) : Bool :=
  (radial ((triangles p).filter (fun t => decide (t.det ≠ 0)))).valid rows

theorem verified_integral {rows : List Form} {p : Polygon} {factors : List Form}
    (h : verified rows p = true) :
    (integral p factors : ℝ) = ∫ x in domain rows, factorValue factors x := by
  let tree := radial ((triangles p).filter (fun t => decide (t.det ≠ 0)))
  have hf := tree.integrable_sound rows (factorValue factors) h (factorValue_continuous factors)
  have calculation := tree.integral_sound rows factors h hf
  simpa only [tree, radial_moment, filter_moment, AffinePolygonMoments.integral] using calculation

/-- Keep the actual domain inequalities beside the numerically clipped vertices. -/
structure Region where
  rows : List Form
  vertices : Polygon
  deriving DecidableEq

def Region.rectangle (x y : Band) : Region :=
  ⟨[⟨-x.1,1,0⟩,⟨x.2,-1,0⟩,⟨-y.1,0,1⟩,⟨y.2,0,-1⟩], AffinePolygonMoments.rectangle x y⟩

def Region.clip (r : Region) (f : Form) : Region :=
  ⟨f :: r.rows, AffinePolygonMoments.clip r.vertices f⟩

theorem Region.clip_subset (r : Region) (f : Form) : domain (r.clip f).rows ⊆ domain r.rows := by
  change domain (f :: r.rows) ⊆ domain r.rows
  rw [domain_cons]
  exact inter_subset_left

theorem Region.clips_subset (r : Region) (planes : List Form) :
    domain (planes.foldl Region.clip r).rows ⊆ domain r.rows := by
  induction planes generalizing r with
  | nil => exact Set.Subset.rfl
  | cons f rest ih =>
    rw [List.foldl_cons]
    exact (ih (r.clip f)).trans (r.clip_subset f)

theorem Region.clips_iff (r : Region) (planes : List Form) (x : Coordinates 2) :
    x ∈ domain (planes.foldl Region.clip r).rows ↔ x ∈ domain r.rows ∧ ∀ f ∈ planes, 0 ≤ f.realValue x := by
  induction planes generalizing r with
  | nil => simp
  | cons f rest ih =>
    rw [List.foldl_cons,ih]
    change (x ∈ domain (f :: r.rows) ∧ _) ↔ _
    rw [domain_cons]
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,List.forall_mem_cons]
    tauto

def Region.extent (r : Region) (f : Form) : Band := AffinePolygonMoments.extent r.vertices f

def Region.integral (r : Region) (fs : List Form) : ℚ := AffinePolygonMoments.integral r.vertices fs

def Region.verified (r : Region) : Bool := AffineTriangleFan.verified r.rows r.vertices

theorem Region.integrable {r : Region} (h : r.verified = true) (fs : List Form) :
    IntegrableOn (factorValue fs) (domain r.rows) := by
  let tree := radial ((triangles r.vertices).filter (fun t => decide (t.det ≠ 0)))
  exact tree.integrable_sound r.rows _ h (factorValue_continuous fs)

/-- Affine inequalities checked at the retained vertices hold almost
everywhere on the region defined by the original rows. -/
theorem Region.halfplanes_ae {r : Region} (h : r.verified = true) (target : List Form)
    (onVertices : ∀ f ∈ target, ∀ p ∈ r.vertices, 0 ≤ f.eval p) :
    ∀ᵐ x ∂((volume : Measure (Coordinates 2)).restrict (domain r.rows)), x ∈ domain target := by
  let ts := (triangles r.vertices).filter (fun t => decide (t.det ≠ 0))
  have accepted (t : Triangle) (ht : t ∈ ts) : vertexChecks target t = true := by
    obtain ⟨a,b,c⟩ := triangles_vertices (List.mem_filter.mp ht).1
    exact List.all_eq_true.mpr fun f hf => decide_eq_true (And.intro (onVertices f hf t.a a)
      ⟨onVertices f hf t.b b, onVertices f hf t.c c⟩)
  have null := radial_covered ts r.rows target h accepted
  rw [ae_restrict_iff' (domain_closed r.rows).measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with x outside
  intro inside
  by_contra omitted
  exact outside ⟨inside,omitted⟩

/-- The extrema used by the arithmetic replay bound the affine form on
the original half-planes up to a null set. -/
theorem Region.extent_ae {r : Region} (h : r.verified = true) (f : Form) :
    ∀ᵐ x ∂((volume : Measure (Coordinates 2)).restrict (domain r.rows)),
      ((r.extent f).1 : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ ((r.extent f).2 : ℝ) := by
  let lo := (r.extent f).1
  let hi := (r.extent f).2
  let planes := [f.shift (-lo), f.reverse.shift hi]
  have shifted (g : Form) (offset : ℚ) (p : Point) : (g.shift offset).eval p = g.eval p + offset := by
    simp only [Form.shift, Form.eval]
    ring
  have reversed (p : Point) : f.reverse.eval p = -f.eval p := by
    simp only [Form.reverse, Form.scale, Form.eval]
    ring
  have checked (g : Form) (inList : g ∈ planes) (p : Point) (picked : p ∈ r.vertices) : 0 ≤ g.eval p := by
    have bounds : lo ≤ f.eval p ∧ f.eval p ≤ hi := extent_vertex f picked
    simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl
    · rw [shifted]
      linarith only [bounds.1]
    · rw [shifted, reversed]
      linarith only [bounds.2]
  filter_upwards [Region.halfplanes_ae h planes checked] with x member
  have lower := (mem_domain _ x).mp member (f.shift (-lo)) (by simp [planes])
  have upper := (mem_domain _ x).mp member (f.reverse.shift hi) (by simp [planes])
  simp only [shift_value, reverse_value, Rat.cast_neg] at lower upper
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

/-- The pruning rule is justified by the original half-planes. -/
theorem Region.small_null {r : Region} (h : r.verified = true) (small : r.vertices.length < 3) :
    (volume : Measure (Coordinates 2)) (domain r.rows) = 0 := by
  have noTriangles : triangles r.vertices = [] := by
    rcases hv : r.vertices with _ | ⟨a, tail⟩
    · rfl
    rcases tail with _ | ⟨b, tail⟩
    · rfl
    rcases tail with _ | ⟨c, tail⟩
    · rfl
    simp only [hv, List.length_cons] at small
    omega
  exact nullDomain_sound (by simpa [Region.verified, AffineTriangleFan.verified, noTriangles, radial,
    Partition.valid] using h)

theorem Region.integral_sound {r : Region} (h : r.verified = true) (fs : List Form) :
    (r.integral fs : ℝ) = ∫ x in domain r.rows, factorValue fs x :=
  verified_integral h

theorem Region.area_sound {r : Region} (h : r.verified = true) :
    (r.integral [] : ℝ) = (volume : Measure (Coordinates 2)).real (domain r.rows) := by
  simpa [factorValue, setIntegral_const, smul_eq_mul] using Region.integral_sound h []

theorem Region.area_finite {r : Region} (h : r.verified = true) :
    (volume : Measure (Coordinates 2)) (domain r.rows) ≠ ⊤ := by
  have unit : IntegrableOn (fun _ : Coordinates 2 => (1 : ℝ)) (domain r.rows) := by
    simpa only [factorValue, List.map_nil, List.prod_nil] using Region.integrable h []
  have finite := ((integrableOn_const_iff (C := (1 : ℝ))).mp unit).resolve_left (by simp)
  exact ne_of_lt finite

theorem Region.null_of_nonpositive_area {r : Region} (h : r.verified = true) (skip : r.integral [] ≤ 0) :
    (volume : Measure (Coordinates 2)) (domain r.rows) = 0 := by
  have lower : 0 ≤ (volume : Measure (Coordinates 2)).real (domain r.rows) := measureReal_nonneg
  have upper : (volume : Measure (Coordinates 2)).real (domain r.rows) ≤ 0 := by
    rw [← Region.area_sound h]
    exact_mod_cast skip
  exact (measureReal_eq_zero_iff (Region.area_finite h)).mp (le_antisymm upper lower)

#print axioms triangle_domain
#print axioms matches_sound
#print axioms Partition.integrable_sound
#print axioms Partition.integral_sound
#print axioms verified_integral
#print axioms Region.integral_sound
#print axioms Region.extent_ae
#print axioms Region.area_sound
#print axioms Region.null_of_nonpositive_area
end SciCert.UQ.AffineTriangleFan
