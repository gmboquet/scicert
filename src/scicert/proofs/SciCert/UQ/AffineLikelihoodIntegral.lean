import SciCert.UQ.AffineTriangleFan
import SciCert.UQ.AffineTriangularDensity

/-! Expand a product of affine likelihood pieces by clipping one shared
domain. Retain all visited regions so every discarded branch can be checked. -/
namespace SciCert.UQ.AffineLikelihoodIntegral

open AffinePolygonMoments AffineRegionBounds
open AffineTriangleFan (Region factorValue)
open AffineTriangularDensity (Piece weight)
open SciCert.FEM.SimplexIntegration
open MeasureTheory Set

abbrev Component := Region × List Form

structure Expansion where
  components : List Component
  regions : List Region

private def prepend (f : Form) (c : Component) : Component := (c.1, f :: c.2)

private def clipped (r : Region) (p : Piece) : Region := p.2.foldl Region.clip r

private def step (r : Region) (next : Region → Expansion) : Expansion :=
  if r.vertices.length < 3 then ⟨[], [r]⟩ else next r

private def gather (next : Piece → Expansion) : List Piece → Expansion
  | [] => ⟨[], []⟩
  | p :: ps =>
    let child := next p
    let tail := gather next ps
    ⟨child.components.map (prepend p.1) ++ tail.components, child.regions ++ tail.regions⟩

def expand : List (List Piece) → Region → Expansion
  | [], r => ⟨[(r,[])], [r]⟩
  | ps :: rest, r =>
    let out := gather (fun p => step (clipped r p) (expand rest)) ps
    ⟨out.components, r :: out.regions⟩

private theorem gather_region (next : Piece → Expansion) {ps : List Piece}
    {p : Piece} (picked : p ∈ ps) {r : Region} (seen : r ∈ (next p).regions) :
    r ∈ (gather next ps).regions := by
  induction ps with
  | nil => simp at picked
  | cons q qs ih =>
    change r ∈ (next q).regions ++ (gather next qs).regions
    rcases List.mem_cons.mp picked with same | tail
    · subst q
      exact List.mem_append.mpr (Or.inl seen)
    · exact List.mem_append.mpr (Or.inr (ih tail))

private theorem gather_component (next : Piece → Expansion) (ps : List Piece)
    {c : Component} (used : c ∈ (gather next ps).components) :
    ∃ p ∈ ps, ∃ entry ∈ (next p).components, prepend p.1 entry = c := by
  induction ps with
  | nil => simp [gather] at used
  | cons p ps ih =>
    change c ∈ ((next p).components.map (prepend p.1) ++ (gather next ps).components) at used
    rcases List.mem_append.mp used with head | tail
    · obtain ⟨entry, picked, same⟩ := List.mem_map.mp head
      exact ⟨p, by simp, entry, picked, same⟩
    · obtain ⟨q, inTail, entry, picked, same⟩ := ih tail
      exact ⟨q, List.mem_cons.mpr (Or.inr inTail), entry, picked, same⟩

theorem expand_records (choices : List (List Piece)) (r : Region) {c : Component}
    (used : c ∈ (expand choices r).components) : c.1 ∈ (expand choices r).regions := by
  induction choices generalizing r c with
  | nil =>
    have same : c = (r,[]) := by simpa [expand] using used
    simp [expand, same]
  | cons ps rest ih =>
    let next : Piece → Expansion := fun p => step (clipped r p) (expand rest)
    change c ∈ (gather next ps).components at used
    obtain ⟨p, picked, entry, selected, rfl⟩ := gather_component next ps used
    change entry.1 ∈ r :: (gather next ps).regions
    apply List.mem_cons.mpr
    right
    apply gather_region next picked
    by_cases small : (clipped r p).vertices.length < 3
    · simp [next, step, small] at selected
    · simpa only [next, step, if_neg small] using
        ih (clipped r p) (c := entry) (by simpa only [next, step, if_neg small] using selected)

structure Observation where
  residual : Form
  width : ℚ
  radius : ℚ

def triangular (r : Region) (observations : List Observation) (upper : Bool) : Expansion :=
  expand (observations.map fun o => AffineTriangularDensity.pieces o.residual o.width o.radius upper) r

def Expansion.mass (out : Expansion) : ℚ :=
  (out.components.map fun c => c.1.integral c.2).sum

/-- Add checked component integrals, propagating a missing component result. -/
def weightedComponents (componentIntegral : Component → Option ℚ) : List Component → Option ℚ
  | [] => some 0
  | c :: cs => do
    let v ← componentIntegral c
    let rest ← weightedComponents componentIntegral cs
    return v + rest

noncomputable section

private theorem fold_clip_domain (r : Region) (planes : List Form) :
    domain (planes.foldl Region.clip r).rows = domain r.rows ∩ domain planes := by
  induction planes generalizing r with
  | nil =>
    ext x
    simp [domain]
  | cons f rest ih =>
    rw [List.foldl_cons, ih, domain_cons f rest]
    change domain (f :: r.rows) ∩ domain rest = domain r.rows ∩
      (domain rest ∩ {x | 0 ≤ f.realValue x})
    rw [domain_cons f r.rows]
    ext x
    simp only [Set.mem_inter_iff]
    tauto

private theorem expand_factors_nonnegative (choices : List (List Piece)) (r : Region)
    (good : ∀ ps ∈ choices, ∀ p ∈ ps, ∀ x ∈ domain p.2, 0 ≤ p.1.realValue x)
    {c : Component} (used : c ∈ (expand choices r).components)
    {x : Coordinates 2} (inside : x ∈ domain c.1.rows) :
    x ∈ domain r.rows ∧ 0 ≤ factorValue c.2 x := by
  induction choices generalizing r c with
  | nil =>
    have same : c = (r,[]) := by simpa [expand] using used
    subst c
    exact ⟨inside, by simp [factorValue]⟩
  | cons ps rest ih =>
    let next : Piece → Expansion := fun p => step (clipped r p) (expand rest)
    change c ∈ (gather next ps).components at used
    obtain ⟨p, picked, entry, selected, rfl⟩ := gather_component next ps used
    by_cases small : (clipped r p).vertices.length < 3
    · simp [next, step, small] at selected
    · have component : entry ∈ (expand rest (clipped r p)).components := by
        simpa only [next, step, if_neg small] using selected
      have tail := ih (clipped r p) (fun qs h => good qs (List.mem_cons.mpr (Or.inr h))) component inside
      have both : x ∈ domain r.rows ∩ domain p.2 := by
        simpa only [clipped, fold_clip_domain] using tail.1
      change x ∈ domain r.rows ∧ 0 ≤ p.1.realValue x * factorValue entry.2 x
      exact ⟨both.1, mul_nonneg (good ps (by simp) p picked x both.2) tail.2⟩

theorem triangular_component_nonnegative (r : Region) (observations : List Observation) (upper : Bool)
    (widths : ∀ o ∈ observations, 0 < o.width) {c : Component}
    (used : c ∈ (triangular r observations upper).components)
    {x : Coordinates 2} (inside : x ∈ domain c.1.rows) : 0 ≤ factorValue c.2 x := by
  have good (choices : List Piece)
      (generated : choices ∈ observations.map
        (fun o => AffineTriangularDensity.pieces o.residual o.width o.radius upper))
      (p : Piece) (picked : p ∈ choices) (y : Coordinates 2) (eligible : y ∈ domain p.2) :
      0 ≤ p.1.realValue y := by
    obtain ⟨o, inList, rfl⟩ := List.mem_map.mp generated
    exact AffineTriangularDensity.piece_nonnegative o.residual o.width o.radius (widths o inList) upper picked eligible
  exact (expand_factors_nonnegative _ r good used inside).2

/-- A skipped triangular component has zero likelihood almost everywhere
on its original clipping constraints. -/
theorem triangular_zero_component (r : Region) (observations : List Observation) (upper : Bool)
    (widths : ∀ o ∈ observations, 0 < o.width) {c : Component}
    (used : c ∈ (triangular r observations upper).components)
    (checked : c.1.verified = true) (zero : c.1.integral c.2 = 0) :
    factorValue c.2 =ᵐ[(volume : Measure (Coordinates 2)).restrict (domain c.1.rows)] 0 := by
  have nonnegative : 0 ≤ᵐ[(volume : Measure (Coordinates 2)).restrict (domain c.1.rows)] factorValue c.2 := by
    filter_upwards [ae_restrict_mem (domain_closed c.1.rows).measurableSet] with x inside
    exact triangular_component_nonnegative r observations upper widths used inside
  apply (integral_eq_zero_iff_of_nonneg_ae nonnegative (Region.integrable checked c.2)).mp
  rw [← Region.integral_sound checked c.2, zero, Rat.cast_zero]

/-- Every weighted restriction of an almost-everywhere zero likelihood
component integrates to zero. -/
theorem zero_component_moment (c : Component) (s : Set (Coordinates 2))
    (within : s ⊆ domain c.1.rows)
    (zero : factorValue c.2 =ᵐ[(volume : Measure (Coordinates 2)).restrict (domain c.1.rows)] 0)
    (weighting : Coordinates 2 → ℝ) :
    (∫ x in s, weighting x * factorValue c.2 x) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset within zero] with x h
  change factorValue c.2 x = 0 at h
  change weighting x * factorValue c.2 x = 0
  rw [h, mul_zero]

private def term (c : Component) : Coordinates 2 → ℝ :=
  (domain c.1.rows).indicator (factorValue c.2)

private theorem term_integrable (c : Component) (verified : c.1.verified = true) :
    Integrable (term c) (volume : Measure (Coordinates 2)) :=
  (Region.integrable verified c.2).integrable_indicator (domain_closed c.1.rows).measurableSet

def density (cs : List Component) (x : Coordinates 2) : ℝ :=
  (cs.map fun c => term c x).sum

def pieceProduct (choices : List (List Piece)) (x : Coordinates 2) : ℝ :=
  (choices.map fun ps => (ps.map fun p => weight p x).sum).prod

private theorem density_append (a b : List Component) (x : Coordinates 2) :
    density (a ++ b) x = density a x + density b x := by
  simp [density]

private theorem density_prepend (f : Form) (cs : List Component) (x : Coordinates 2) :
    density (cs.map (prepend f)) x = f.realValue x * density cs x := by
  induction cs with
  | nil => simp [density]
  | cons c cs ih =>
    have weighted : term (prepend f c) x = f.realValue x * term c x := by
      by_cases inside : x ∈ domain c.1.rows
      · simp [term, prepend, Set.indicator_of_mem inside, factorValue]
      · simp [term, prepend, Set.indicator_of_notMem inside]
    change term (prepend f c) x + density (cs.map (prepend f)) x =
      f.realValue x * (term c x + density cs x)
    rw [weighted, ih, mul_add]

private theorem step_density (r : Region) (next : Region → Expansion) (f : Coordinates 2 → ℝ)
    (checked : ∀ q ∈ (step r next).regions, q.verified = true)
    (active : ¬ r.vertices.length < 3 →
      ∀ᵐ x ∂(volume : Measure (Coordinates 2)), density (next r).components x = (domain r.rows).indicator f x) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)), density (step r next).components x = (domain r.rows).indicator f x := by
  by_cases small : r.vertices.length < 3
  · have verified := checked r (by simp [step, small])
    have outside := measure_eq_zero_iff_ae_notMem.mp (Region.small_null verified small)
    filter_upwards [outside] with x hx
    simp [step, small, density, Set.indicator_of_notMem hx]
  · simpa only [step, if_neg small] using active small

private theorem gather_density (r : Region) (next : Piece → Expansion) (ps : List Piece)
    (f : Coordinates 2 → ℝ)
    (each : ∀ p ∈ ps, ∀ᵐ x ∂(volume : Measure (Coordinates 2)),
      density (next p).components x = (domain (clipped r p).rows).indicator f x) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)), density (gather next ps).components x =
      ((ps.map fun p => weight p x).sum) * (domain r.rows).indicator f x := by
  induction ps with
  | nil =>
    filter_upwards [] with x
    simp [gather, density]
  | cons p ps ih =>
    filter_upwards [each p (by simp), ih (fun q h => each q (List.mem_cons.mpr (Or.inr h)))] with x hp ht
    have weighted : p.1.realValue x * (domain (clipped r p).rows).indicator f x =
        weight p x * (domain r.rows).indicator f x := by
      rw [show domain (clipped r p).rows = domain r.rows ∩ domain p.2
        from fold_clip_domain r p.2]
      by_cases root : x ∈ domain r.rows <;> by_cases branch : x ∈ domain p.2 <;>
        simp [Set.indicator, Set.mem_inter_iff, AffineTriangularDensity.weight, root, branch]
    simp only [gather, density_append, density_prepend, List.map_cons, List.sum_cons]
    rw [hp, ht, weighted, add_mul]

/-- The expanded joint density is the product at a single nuisance point. -/
theorem expand_density (choices : List (List Piece)) (r : Region)
    (checked : ∀ q ∈ (expand choices r).regions, q.verified = true) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)),
      density (expand choices r).components x = (domain r.rows).indicator (pieceProduct choices) x := by
  induction choices generalizing r with
  | nil =>
    filter_upwards [] with x
    simp [expand, density, term] <;> rfl
  | cons ps rest ih =>
    let next := fun p => step (clipped r p) (expand rest)
    have each (p : Piece) (inList : p ∈ ps) :
        ∀ᵐ x ∂(volume : Measure (Coordinates 2)),
          density (next p).components x = (domain (clipped r p).rows).indicator (pieceProduct rest) x := by
      have checkStep (q : Region) (seen : q ∈ (next p).regions) : q.verified = true :=
        checked q (List.mem_cons.mpr (Or.inr (gather_region next inList seen)))
      refine step_density _ _ _ checkStep (fun active => ih _ (fun q seen => checkStep q ?_))
      simpa only [next, step, if_neg active] using seen
    filter_upwards [gather_density r next ps (pieceProduct rest) each] with x hx
    change density (gather next ps).components x = (domain r.rows).indicator (pieceProduct (ps :: rest)) x
    rw [hx]
    by_cases inside : x ∈ domain r.rows <;> simp [pieceProduct, Set.indicator, inside]

private theorem integral_components (cs : List Component)
    (checked : ∀ c ∈ cs, c.1.verified = true) :
    Integrable (density cs) (volume : Measure (Coordinates 2)) ∧
      (((cs.map fun c => c.1.integral c.2).sum : ℚ) : ℝ) = ∫ x, density cs x := by
  induction cs with
  | nil =>
    have zero : density [] = 0 := by funext x; simp [density]
    rw [zero]
    exact ⟨integrable_zero (Coordinates 2) ℝ volume, by simp⟩
  | cons c cs ih =>
    obtain ⟨tailInt, tailValue⟩ := ih (fun d h => checked d (List.mem_cons.mpr (Or.inr h)))
    have accepted := checked c (by simp)
    have closed := (domain_closed c.1.rows).measurableSet
    have headInt := term_integrable c accepted
    have headValue : (c.1.integral c.2 : ℝ) = ∫ x, term c x := by
      rw [Region.integral_sound accepted, term, integral_indicator closed]
    constructor
    · exact headInt.add tailInt
    · simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      rw [headValue, tailValue]
      exact (integral_add headInt tailInt).symm

private theorem integral_components_on (cs : List Component) (s : Set (Coordinates 2))
    (checked : ∀ c ∈ cs, c.1.verified = true) :
    (∫ x in s, density cs x) =
      (cs.map fun c => ∫ x in domain c.1.rows ∩ s, factorValue c.2 x).sum := by
  induction cs with
  | nil => simp [density]
  | cons c cs ih =>
    have tail (d : Component) (picked : d ∈ cs) : d.1.verified = true :=
      checked d (List.mem_cons.mpr (Or.inr picked))
    have headInt : IntegrableOn (term c) s := (term_integrable c (checked c (by simp))).restrict
    have tailInt : IntegrableOn (density cs) s := (integral_components cs tail).1.restrict
    have headVal : (∫ x in s, term c x) = ∫ x in domain c.1.rows ∩ s, factorValue c.2 x := by
      have measurable := (domain_closed c.1.rows).measurableSet
      rw [term, integral_indicator measurable, Measure.restrict_restrict measurable]
    change (∫ x in s, term c x + density cs x) =
      (∫ x in domain c.1.rows ∩ s, factorValue c.2 x) +
        (cs.map fun d => ∫ x in domain d.1.rows ∩ s, factorValue d.2 x).sum
    rw [integral_add headInt tailInt, headVal, ih tail]

def Observation.envelope (upper : Bool) (o : Observation) (x : Coordinates 2) : ℝ :=
  let d := |o.residual.realValue x|
  TriangularHistoryEnvelope.kernel o.width (if upper then max 0 (d-o.radius) else d+o.radius)

private theorem product_envelope (observations : List Observation) (upper : Bool)
    (valid : ∀ o ∈ observations, 0 < o.width ∧ 0 ≤ o.radius) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)),
      pieceProduct (observations.map fun o => AffineTriangularDensity.pieces o.residual o.width o.radius upper) x =
        (observations.map fun o => o.envelope upper x).prod := by
  induction observations with
  | nil =>
    filter_upwards [] with x
    rfl
  | cons o rest ih =>
    have h := valid o (by simp)
    filter_upwards [AffineTriangularDensity.pieces_envelope o.residual o.width o.radius h.1 h.2 upper,
      ih (fun p hp => valid p (List.mem_cons.mpr (Or.inr hp)))] with x head tail
    change ((AffineTriangularDensity.pieces o.residual o.width o.radius upper).map (fun p => weight p x)).sum *
      pieceProduct (rest.map (fun p => AffineTriangularDensity.pieces p.residual p.width p.radius upper)) x =
      o.envelope upper x * (rest.map fun p => p.envelope upper x).prod
    simpa only [Observation.envelope, head, tail]

def jointEnvelope (observations : List Observation) (upper : Bool) (x : Coordinates 2) : ℝ :=
  (observations.map fun o => o.envelope upper x).prod

theorem triangular_density (r : Region) (observations : List Observation) (upper : Bool)
    (valid : ∀ o ∈ observations, 0 < o.width ∧ 0 ≤ o.radius)
    (checked : ∀ q ∈ (triangular r observations upper).regions, q.verified = true) :
    density (triangular r observations upper).components =ᵐ[(volume : Measure (Coordinates 2))]
      (domain r.rows).indicator (jointEnvelope observations upper) := by
  filter_upwards [expand_density _ r checked, product_envelope observations upper valid] with x hx hp
  change density (triangular r observations upper).components x =
    (domain r.rows).indicator (jointEnvelope observations upper) x
  rw [triangular, hx]
  by_cases inside : x ∈ domain r.rows <;> simp [Set.indicator, inside, jointEnvelope, hp]

private theorem weighted_components_sound (cs : List Component) (g : Coordinates 2 → ℝ)
    (componentIntegral : Component → Option ℚ) {q : ℚ}
    (sound : ∀ c ∈ cs, ∀ v, componentIntegral c = some v →
      IntegrableOn (fun x => g x * factorValue c.2 x) (domain c.1.rows) ∧
      (v : ℝ) = ∫ x in domain c.1.rows, g x * factorValue c.2 x)
    (run : weightedComponents componentIntegral cs = some q) :
    Integrable (fun x => g x * density cs x) ∧ (q : ℝ) = ∫ x, g x * density cs x := by
  induction cs generalizing q with
  | nil =>
    have zero : (0 : ℚ) = q := Option.some.inj run
    simp [← zero,density,integrable_zero]
  | cons c cs ih =>
    rw [weightedComponents] at run
    obtain ⟨v,headRun,next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rest,tailRun,finish⟩ := Option.bind_eq_some_iff.mp next
    have sum : v + rest = q := Option.some.inj finish
    obtain ⟨localInt,localValue⟩ := sound c (by simp) v headRun
    obtain ⟨tailInt,tailValue⟩ := ih (q := rest) (fun t ht => sound t (List.mem_cons_of_mem _ ht)) tailRun
    let head := (domain c.1.rows).indicator (fun x => g x * factorValue c.2 x)
    have closed := (domain_closed c.1.rows).measurableSet
    have headInt : Integrable head := localInt.integrable_indicator closed
    have headValue : (v : ℝ) = ∫ x, head x := by
      simpa only [head,integral_indicator closed] using localValue
    have add : (fun x => g x * density (c :: cs) x) = fun x => head x + g x * density cs x := by
      funext x
      change g x * ((domain c.1.rows).indicator (factorValue c.2) x + density cs x) = _
      by_cases hx : x ∈ domain c.1.rows <;> simp [head,hx,mul_add]
    rw [add,integral_add headInt tailInt]
    exact ⟨headInt.add tailInt, by rw [← sum,Rat.cast_add,headValue,tailValue]⟩

/-- A single observable weights the original joint likelihood throughout all
its fitted pieces. It need only be integrable against each component density. -/
theorem weighted_triangular_integral (r : Region) (obs : List Observation) (upper : Bool)
    (g : (Fin 2 → ℝ) → ℝ) (componentIntegral : Component → Option ℚ) {q : ℚ}
    (valid : ∀ o ∈ obs, 0 < o.width ∧ 0 ≤ o.radius)
    (geometry : ∀ p ∈ (triangular r obs upper).regions, p.verified = true)
    (sound : ∀ c ∈ (triangular r obs upper).components, ∀ v, componentIntegral c = some v →
      IntegrableOn (fun x => g x * factorValue c.2 x) (domain c.1.rows) ∧
      (v : ℝ) = ∫ x in domain c.1.rows, g x * factorValue c.2 x)
    (run : weightedComponents componentIntegral (triangular r obs upper).components = some q) :
    IntegrableOn (fun x => g x * jointEnvelope obs upper x) (domain r.rows) ∧
      (q : ℝ) = ∫ x in domain r.rows, g x * jointEnvelope obs upper x := by
  obtain ⟨integrable,value⟩ := weighted_components_sound _ g componentIntegral sound run
  let weight := fun x => g x * jointEnvelope obs upper x
  have agree : (fun x => g x * density (triangular r obs upper).components x) =ᵐ[volume]
      (domain r.rows).indicator weight := by
    filter_upwards [triangular_density r obs upper valid geometry] with x hx
    change g x * density (triangular r obs upper).components x = _
    rw [hx]
    by_cases inside : x ∈ domain r.rows <;> simp [weight,inside]
  have closed := (domain_closed r.rows).measurableSet
  exact ⟨(integrable_indicator_iff closed).mp (integrable.congr agree),
    by rw [value,integral_congr_ae agree,integral_indicator closed]⟩

/-- The integral of the joint envelope on an event is the sum of the
restricted component integrals. The replay can skip zero-mass components. -/
theorem triangular_setIntegral (r : Region) (observations : List Observation) (upper : Bool)
    (s : Set (Coordinates 2))
    (valid : ∀ o ∈ observations, 0 < o.width ∧ 0 ≤ o.radius)
    (checked : ∀ q ∈ (triangular r observations upper).regions, q.verified = true) :
    (∫ x in domain r.rows ∩ s, jointEnvelope observations upper x) =
      ((triangular r observations upper).components.map fun c =>
        if c.1.integral c.2 = 0 then 0 else ∫ x in domain c.1.rows ∩ s, factorValue c.2 x).sum := by
  have accepted (c : Component) (used : c ∈ (triangular r observations upper).components) :
      c.1.verified = true := checked c.1 (expand_records _ r used)
  calc
    _ = ∫ x in s, (domain r.rows).indicator (jointEnvelope observations upper) x := by
      have measurable := (domain_closed r.rows).measurableSet
      rw [integral_indicator measurable, Measure.restrict_restrict measurable]
    _ = ∫ x in s, density (triangular r observations upper).components x :=
      integral_congr_ae (triangular_density r observations upper valid checked).restrict.symm
    _ = _ := by
      rw [integral_components_on _ s accepted]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c used
      by_cases zero : c.1.integral c.2 = 0
      · rw [if_pos zero]
        have vanished := triangular_zero_component r observations upper (fun o ho => (valid o ho).1)
          used (accepted c used) zero
        simpa only [one_mul] using
          zero_component_moment c (domain c.1.rows ∩ s) inter_subset_left vanished (fun _ => 1)
      · rw [if_neg zero]

/-- The computed rational component masses integrate the lower or upper
conditional triangular likelihood product over the original region. -/
theorem triangular_integral (r : Region) (observations : List Observation) (upper : Bool)
    (valid : ∀ o ∈ observations, 0 < o.width ∧ 0 ≤ o.radius)
    (checked : ∀ q ∈ (triangular r observations upper).regions, q.verified = true) :
    IntegrableOn (jointEnvelope observations upper) (domain r.rows) ∧
      ((triangular r observations upper).mass : ℝ) = ∫ x in domain r.rows, jointEnvelope observations upper x := by
  have accepted (c : Component) (used : c ∈ (triangular r observations upper).components) :
      c.1.verified = true := checked c.1 (expand_records _ r used)
  obtain ⟨integrable, value⟩ := integral_components _ accepted
  have closed := (domain_closed r.rows).measurableSet
  have agreement := triangular_density r observations upper valid checked
  refine ⟨(integrable_indicator_iff closed).mp (integrable.congr agreement), ?_⟩
  rw [Expansion.mass, value, ← integral_indicator closed]
  exact integral_congr_ae agreement

/-- Each occurrence of an observation has its own true residual function.
All residuals are evaluated at the same nuisance point. -/
structure Realization where
  observation : Observation
  residual : Coordinates 2 → ℝ

def Realization.density (o : Realization) (x : Coordinates 2) : ℝ :=
  TriangularHistoryEnvelope.kernel o.observation.width |o.residual x|

def realizedLikelihood (sensors : List Realization) (x : Coordinates 2) : ℝ :=
  (sensors.map fun s => s.density x).prod

private theorem real_list_prod_nonneg {xs : List ℝ} (h : ∀ a ∈ xs, 0 ≤ a) :
    0 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.prod_cons]
    exact mul_nonneg (h a (by simp)) (ih fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))

theorem jointEnvelope_nonnegative (observations : List Observation) (upper : Bool) (x : Coordinates 2) :
    0 ≤ jointEnvelope observations upper x := by
  unfold jointEnvelope
  apply real_list_prod_nonneg
  intro a member
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp member
  exact TriangularHistoryEnvelope.kernel_nonneg _ _

theorem realizedLikelihood_nonnegative (sensors : List Realization) (x : Coordinates 2) :
    0 ≤ realizedLikelihood sensors x := by
  unfold realizedLikelihood
  apply real_list_prod_nonneg
  intro a member
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp member
  exact TriangularHistoryEnvelope.kernel_nonneg _ _

theorem realizedLikelihood_enclosed (sensors : List Realization) (x : Coordinates 2)
    (widths : ∀ s ∈ sensors, 0 < s.observation.width)
    (errors : ∀ s ∈ sensors, |s.residual x - s.observation.residual.realValue x| ≤ (s.observation.radius : ℝ)) :
    jointEnvelope (sensors.map Realization.observation) false x ≤ realizedLikelihood sensors x ∧
    realizedLikelihood sensors x ≤ jointEnvelope (sensors.map Realization.observation) true x := by
  have envelopeNonneg (o : Observation) (upper : Bool) : 0 ≤ o.envelope upper x := by
    unfold Observation.envelope
    exact TriangularHistoryEnvelope.kernel_nonneg _ _
  have densityNonneg (s : Realization) : 0 ≤ s.density x := TriangularHistoryEnvelope.kernel_nonneg _ _
  induction sensors with
  | nil => simp [jointEnvelope, realizedLikelihood]
  | cons s rest ih =>
    have width : (0 : ℝ) < (s.observation.width : ℝ) := by exact_mod_cast widths s (by simp)
    have both : s.observation.envelope false x ≤ s.density x ∧
        s.density x ≤ s.observation.envelope true x := by
      simpa [Observation.envelope, Realization.density] using
        TriangularHistoryEnvelope.density_enclosed (observed := 0) width (errors s (by simp))
    have tail := ih (fun t h => widths t (List.mem_cons.mpr (Or.inr h)))
      (fun t h => errors t (List.mem_cons.mpr (Or.inr h)))
    have lowerNonneg := jointEnvelope_nonnegative (rest.map Realization.observation) false x
    have tailNonneg := realizedLikelihood_nonnegative rest x
    change s.observation.envelope false x * jointEnvelope (rest.map Realization.observation) false x ≤
      s.density x * realizedLikelihood rest x ∧ s.density x * realizedLikelihood rest x ≤
        s.observation.envelope true x * jointEnvelope (rest.map Realization.observation) true x
    exact ⟨mul_le_mul both.1 tail.1 lowerNonneg (densityNonneg s),
      mul_le_mul both.2 tail.2 tailNonneg (envelopeNonneg s.observation true)⟩

/-- A checked local replay encloses evidence for every integrable true
likelihood satisfying the shared pointwise response errors. -/
theorem triangular_evidence_enclosed (r : Region) (sensors : List Realization)
    (valid : ∀ s ∈ sensors, 0 < s.observation.width ∧ 0 ≤ s.observation.radius)
    (checked : ∀ upper q, q ∈ (triangular r (sensors.map Realization.observation) upper).regions →
      q.verified = true)
    (errors : ∀ᵐ x ∂((volume : Measure (Coordinates 2)).restrict (domain r.rows)),
      ∀ s ∈ sensors, |s.residual x - s.observation.residual.realValue x| ≤ (s.observation.radius : ℝ))
    (integrable : IntegrableOn (realizedLikelihood sensors) (domain r.rows)) :
    ((triangular r (sensors.map Realization.observation) false).mass : ℝ) ≤
        (∫ x in domain r.rows, realizedLikelihood sensors x) ∧
      (∫ x in domain r.rows, realizedLikelihood sensors x) ≤
        ((triangular r (sensors.map Realization.observation) true).mass : ℝ) := by
  have good (o : Observation) (inList : o ∈ sensors.map Realization.observation) : 0 < o.width ∧ 0 ≤ o.radius := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp inList
    exact valid s hs
  obtain ⟨loInt, loValue⟩ := triangular_integral r _ false good (checked false)
  obtain ⟨hiInt, hiValue⟩ := triangular_integral r _ true good (checked true)
  have bound (x : Coordinates 2) := realizedLikelihood_enclosed sensors x (fun s hs => (valid s hs).1)
  rw [loValue, hiValue]
  constructor
  · apply integral_mono_ae loInt integrable
    filter_upwards [errors] with x hx
    exact (bound x hx).1
  · apply integral_mono_ae integrable hiInt
    filter_upwards [errors] with x hx
    exact (bound x hx).2

#print axioms expand_records
#print axioms expand_density
#print axioms triangular_zero_component
#print axioms zero_component_moment
#print axioms triangular_integral
#print axioms weighted_triangular_integral
#print axioms triangular_setIntegral
#print axioms triangular_evidence_enclosed
#print axioms triangular_density
end
end SciCert.UQ.AffineLikelihoodIntegral
