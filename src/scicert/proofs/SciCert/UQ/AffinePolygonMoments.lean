import SciCert.FEM.AffinePolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact rational arithmetic for the polygon fan and product of affine
factors used by the historical likelihood integrator. A form denotes
`base + first*x + second*y`. Closed clipping retains boundary points. -/
namespace SciCert.UQ.AffinePolygonMoments

abbrev Point := ℚ × ℚ
abbrev Polygon := List Point
abbrev Band := ℚ × ℚ

structure Form where
  base : ℚ
  first : ℚ
  second : ℚ
  deriving DecidableEq

def Form.eval (f : Form) (p : Point) : ℚ := f.base + f.first*p.1 + f.second*p.2
def Form.shift (f : Form) (c : ℚ) : Form := ⟨f.base + c, f.first, f.second⟩
def Form.scale (f : Form) (a : ℚ) : Form := ⟨a*f.base, a*f.first, a*f.second⟩
def Form.reverse (f : Form) : Form := f.scale (-1)
def Form.minus (f g : Form) : Form := ⟨f.base-g.base, f.first-g.first, f.second-g.second⟩
def Form.constant (f : Form) : Bool := f.first == 0 && f.second == 0

def rectangle (x y : Band) : Polygon :=
  [(x.1,y.1), (x.2,y.1), (x.2,y.2), (x.1,y.2)]

def lerp (a b : Point) (t : ℚ) : Point := (a.1+t*(b.1-a.1), a.2+t*(b.2-a.2))

theorem lerp_eval (f : Form) (a b : Point) (t : ℚ) :
    f.eval (lerp a b t) = f.eval a + t*(f.eval b - f.eval a) := by
  simp only [Form.eval, lerp]
  ring

def crossing (f : Form) (a b : Point) : Point :=
  lerp a b (f.eval a / (f.eval a - f.eval b))

theorem crossing_boundary (f : Form) (a b : Point) (h : f.eval a ≠ f.eval b) :
    f.eval (crossing f a b) = 0 := by
  rw [crossing, lerp_eval]
  have hn := sub_ne_zero.mpr h
  field_simp [hn]
  <;> ring

private def clipPath (f : Form) (previous : Point) : List Point → List Point
  | [] => []
  | current :: rest =>
    let a := f.eval previous
    let b := f.eval current
    let crossingPoint := if (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) then [crossing f previous current] else []
    crossingPoint ++ (if 0 ≤ b then [current] else []) ++ clipPath f current rest

def clip (p : Polygon) (f : Form) : Polygon :=
  match p.getLast? with
  | none => []
  | some last => (clipPath f last p).eraseDups

def extent (p : Polygon) (f : Form) : Band :=
  match p.map f.eval with
  | [] => (0,0)
  | x :: xs => xs.foldl (fun (lo,hi) v => (min lo v, max hi v)) (x,x)

theorem extent_constant (p : Polygon) (f : Form) (hf : f.first = 0) (hs : f.second = 0) :
    (extent p f).1 = (extent p f).2 := by
  have value (p : Point) : f.eval p = f.base := by simp [Form.eval,hf,hs]
  have fold (ps : Polygon) :
      (ps.map f.eval).foldl (fun (lo,hi) v => (min lo v,max hi v)) (f.base,f.base) = (f.base,f.base) := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simpa only [List.map_cons,List.foldl_cons,value,min_self,max_self] using ih
  cases p with
  | nil => rfl
  | cons x xs => simp only [extent,List.map_cons,value x,fold]

theorem extent_vertex {p : Polygon} (f : Form) {x : Point} (picked : x ∈ p) :
    (extent p f).1 ≤ f.eval x ∧ f.eval x ≤ (extent p f).2 := by
  let widen : Band → ℚ → Band := fun (lo,hi) v => (min lo v, max hi v)
  let z := f.eval x
  have fold (remaining : List ℚ) (b : Band)
      (includes : (b.1 ≤ z ∧ z ≤ b.2) ∨ z ∈ remaining) :
      (remaining.foldl widen b).1 ≤ z ∧ z ≤ (remaining.foldl widen b).2 := by
    induction remaining generalizing b with
    | nil => simpa using includes
    | cons a rest ih =>
      rcases b with ⟨lo,hi⟩
      apply ih (widen (lo,hi) a)
      rcases includes with inside | upcoming
      · exact Or.inl ⟨(min_le_left _ _).trans inside.1, inside.2.trans (le_max_left _ _)⟩
      · rcases List.mem_cons.mp upcoming with rfl | later
        · exact Or.inl ⟨min_le_right _ _, le_max_right _ _⟩
        · exact Or.inr later
  have listed : z ∈ p.map f.eval := List.mem_map.mpr ⟨x, picked, rfl⟩
  cases values : p.map f.eval with
  | nil => simp [values] at listed
  | cons a rest =>
    rw [extent, values]
    have inList : z ∈ a :: rest := by simpa only [values] using listed
    apply fold rest (a,a)
    rcases List.mem_cons.mp inList with same | later
    · exact Or.inl ⟨same.ge,same.le⟩
    · exact Or.inr later

private abbrev Exponents := Nat × Nat × Nat
private abbrev Polynomial := List (Exponents × ℚ)

private def addTerm (key : Exponents) (value : ℚ) : Polynomial → Polynomial
  | [] => [(key,value)]
  | (k,c) :: rest =>
    if key = k then (k,c+value) :: rest else (k,c) :: addTerm key value rest

private abbrev VertexValues := ℚ × ℚ × ℚ

private def multiplyTerm (values : VertexValues) (acc : Polynomial)
    (term : Exponents × ℚ) : Polynomial :=
  let ((i,j,k), coefficient) := term
  let acc := addTerm (i+1,j,k) (values.1 * coefficient) acc
  let acc := addTerm (i,j+1,k) (values.2.1 * coefficient) acc
  addTerm (i,j,k+1) (values.2.2 * coefficient) acc

private def multiply (terms : Polynomial) (values : VertexValues) : Polynomial :=
  terms.foldl (multiplyTerm values) []

private abbrev Expansion := ℚ × Polynomial

private def expandStep (acc : Expansion) (values : VertexValues) : Expansion :=
  let (va,vb,vc) := values
  if va = vb ∧ vb = vc then (acc.1 * va, acc.2)
  else (acc.1, multiply acc.2 values)

private def values (a b c : Point) (f : Form) : VertexValues := (f.eval a,f.eval b,f.eval c)

private abbrev FEM := SciCert.FEM.SimplexIntegration.Coordinates 2

/-- Integrate a barycentric monomial on the reference triangle. -/
def simplexMoment (i j k : Nat) : ℚ :=
  SciCert.FEM.SimplexIntegration.rationalMoment 2 ![j,k] i

private def contract : Polynomial → ℚ
  | [] => 0
  | ((i,j,k),coefficient) :: rest => coefficient * simplexMoment i j k + contract rest

def determinant (a b c : Point) : ℚ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private def triangleExpansion (a b c : Point) (factors : List Form) : Expansion :=
  (factors.map (values a b c)).foldl expandStep (1, [((0,0,0),1)])

def triangle (a b c : Point) (factors : List Form) : ℚ :=
  let det := determinant a b c
  if det = 0 then 0 else
    let expansion := triangleExpansion a b c factors
    |det| * expansion.1 * contract expansion.2

structure Triangle where
  a : Point
  b : Point
  c : Point
  deriving DecidableEq

def Triangle.det (t : Triangle) : ℚ := determinant t.a t.b t.c

def Triangle.moment (t : Triangle) (factors : List Form) : ℚ :=
  triangle t.a t.b t.c factors

private def fan (a previous : Point) : List Point → List Triangle
  | [] => []
  | current :: rest => ⟨a,previous,current⟩ :: fan a current rest

def triangles (p : Polygon) : List Triangle :=
  match p with
  | a :: b :: rest => fan a b rest
  | _ => []

private theorem fan_vertices (a b : Point) (rest : Polygon) {t : Triangle}
    (used : t ∈ fan a b rest) : t.a ∈ a :: b :: rest ∧ t.b ∈ a :: b :: rest ∧ t.c ∈ a :: b :: rest := by
  induction rest generalizing b with
  | nil => simp [fan] at used
  | cons c tail ih =>
    change t ∈ ⟨a,b,c⟩ :: fan a c tail at used
    rcases List.mem_cons.mp used with same | later
    · subst t
      simp
    · obtain ⟨ha,hb,hc⟩ := ih c later
      have larger (p : Point) (hp : p ∈ a :: c :: tail) : p ∈ a :: b :: c :: tail := by
        simp only [List.mem_cons] at hp ⊢
        tauto
      exact ⟨larger _ ha, larger _ hb, larger _ hc⟩

theorem triangles_vertices {p : Polygon} {t : Triangle} (used : t ∈ triangles p) :
    t.a ∈ p ∧ t.b ∈ p ∧ t.c ∈ p := by
  rcases p with _ | ⟨a,rest⟩
  · simp [triangles] at used
  rcases rest with _ | ⟨b,rest⟩
  · simp [triangles] at used
  exact fan_vertices a b rest used

def integral (p : Polygon) (factors : List Form) : ℚ :=
  ((triangles p).map (fun t => t.moment factors)).sum

noncomputable section
open MeasureTheory
open SciCert.FEM.SimplexIntegration

private def monomialValue (power : Exponents) (x : FEM) : ℝ :=
  height x ^ power.1 * x 0 ^ power.2.1 * x 1 ^ power.2.2

private def polynomialValue : Polynomial → FEM → ℝ
  | [], _ => 0
  | (power,c) :: rest, x => (c : ℝ) * monomialValue power x + polynomialValue rest x

private def blend (v : VertexValues) (x : FEM) : ℝ :=
  (v.1 : ℝ)*height x + (v.2.1 : ℝ)*x 0 + (v.2.2 : ℝ)*x 1

private theorem addTerm_sound (p : Polynomial) (key : Exponents) (c : ℚ) (x : FEM) :
    polynomialValue (addTerm key c p) x = polynomialValue p x + (c : ℝ)*monomialValue key x := by
  induction p with
  | nil => simp [addTerm, polynomialValue]
  | cons term rest ih =>
    obtain ⟨power,k⟩ := term
    by_cases same : key = power
    · subst power
      simp [addTerm, polynomialValue, Rat.cast_add] <;> ring
    · simp [addTerm, same, polynomialValue, ih] <;> ring

private theorem multiplyTerm_sound (v : VertexValues) (p : Polynomial) (term : Exponents × ℚ) (x : FEM) :
    polynomialValue (multiplyTerm v p term) x =
      polynomialValue p x + (term.2 : ℝ)*monomialValue term.1 x*blend v x := by
  obtain ⟨⟨i,j,k⟩,c⟩ := term
  simp only [multiplyTerm, addTerm_sound, monomialValue, pow_succ, blend, Rat.cast_mul]
  ring

private theorem multiply_sound (v : VertexValues) (terms : Polynomial) (x : FEM) :
    polynomialValue (multiply terms v) x = polynomialValue terms x * blend v x := by
  have accum (p : Polynomial) (acc : Polynomial) :
      polynomialValue (p.foldl (multiplyTerm v) acc) x =
        polynomialValue acc x + polynomialValue p x * blend v x := by
    induction p generalizing acc with
    | nil => simp [polynomialValue]
    | cons term rest ih =>
      obtain ⟨power,c⟩ := term
      simp only [List.foldl_cons, ih, multiplyTerm_sound, polynomialValue]
      ring
  simpa [multiply, polynomialValue] using accum terms []

private def expansionValue (p : Expansion) (x : FEM) : ℝ := (p.1 : ℝ) * polynomialValue p.2 x

private theorem expandStep_sound (v : VertexValues) (acc : Expansion) (x : FEM) :
    expansionValue (expandStep acc v) x = expansionValue acc x * blend v x := by
  obtain ⟨a,b,c⟩ := v
  by_cases same : a = b ∧ b = c
  · obtain ⟨rfl,rfl⟩ := same
    simp [expandStep, expansionValue, blend, height, Fin.sum_univ_two, Rat.cast_mul] <;> ring
  · simp [expandStep, same, expansionValue, multiply_sound] <;> ring

private theorem expansion_sound (vs : List VertexValues) (acc : Expansion) (x : FEM) :
    expansionValue (vs.foldl expandStep acc) x = expansionValue acc x * (vs.map (fun v => blend v x)).prod := by
  induction vs generalizing acc with
  | nil => simp
  | cons v rem ih =>
    simp only [List.foldl_cons, ih, expandStep_sound, List.map_cons, List.prod_cons]
    ring

private theorem monomial_eq (i j k : Nat) (x : FEM) :
    monomialValue (i,j,k) x = weightedMonomial ![j,k] i x := by
  simp [monomialValue, weightedMonomial, monomial, Fin.prod_univ_two] <;> ring

private theorem poly_continuous (p : Polynomial) : Continuous (polynomialValue p) := by
  induction p with
  | nil => exact continuous_const
  | cons term rest ih =>
    obtain ⟨⟨i,j,k⟩,c⟩ := term
    simp only [polynomialValue, monomial_eq]
    exact (continuous_const.mul (weightedMonomial_continuous _ _)).add ih

private theorem contract_real (p : Polynomial) :
    (contract p : ℝ) = ∫ x in reference 2, polynomialValue p x := by
  induction p with
  | nil => simp [contract, polynomialValue]
  | cons term rest ih =>
    obtain ⟨⟨i,j,k⟩,c⟩ := term
    simp only [contract, polynomialValue, monomial_eq, Rat.cast_add, Rat.cast_mul]
    rw [integral_add (continuous_integrable (continuous_const.mul (weightedMonomial_continuous _ _)))
          (continuous_integrable (poly_continuous _)), integral_const_mul, ← ih]
    unfold simplexMoment
    rw [rationalMoment_cast] <;> rfl

def Form.realValue (f : Form) (x : FEM) : ℝ :=
  (f.base : ℝ) + (f.first : ℝ)*x 0 + (f.second : ℝ)*x 1

private def vertices (a b c : Point) : Fin 3 → Fin 2 → ℚ :=
  ![![a.1,a.2], ![b.1,b.2], ![c.1,c.2]]

private theorem vertex_det (a b c : Point) :
    (rationalEdges (n := 2) (vertices a b c)).det = determinant a b c := by
  norm_num [Matrix.det_fin_two, rationalEdges, vertices, determinant,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead] <;> ring

def triangleCell (a b c : Point) (h : determinant a b c ≠ 0) : Cell 2 :=
  Cell.ofRationalVertices (vertices a b c) (by rwa [vertex_det])

private theorem triangle_coordinates (a b c : Point) (h : determinant a b c ≠ 0)
    (f : Form) (x : FEM) :
    f.realValue ((triangleCell a b c h).map x) = blend (values a b c f) x := by
  rw [Cell.map_apply]
  simp [triangleCell, Cell.ofRationalVertices, Cell.ofVertices, vertices, realVertices,
    edgeFromVertices, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Form.realValue, values, Form.eval, blend, height, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  <;> ring

theorem triangle_affine_value (a b c : Point) (h : determinant a b c ≠ 0)
    (f : Form) (x : FEM) :
    f.realValue ((triangleCell a b c h).map x) =
      (f.eval a : ℝ)*height x + (f.eval b : ℝ)*x 0 + (f.eval c : ℝ)*x 1 :=
  triangle_coordinates a b c h f x

/-- The sparse affine-product integration formula agrees with the Lebesgue
integral on the nondegenerate physical triangle, including the Jacobian. -/
theorem triangle_integral (a b c : Point) (h : determinant a b c ≠ 0) (factors : List Form) :
    (triangle a b c factors : ℝ) =
      ∫ x in (triangleCell a b c h).domain, (factors.map (fun f => f.realValue x)).prod := by
  let cell := triangleCell a b c h
  let p := triangleExpansion a b c factors
  have transport : cell.jacobian = |(determinant a b c : ℝ)| := by
    simp [cell, triangleCell, Cell.rational_jacobian, rationalJacobian, vertex_det, Rat.cast_abs]
  rw [Cell.integral_change]
  change (triangle a b c factors : ℝ) =
    cell.jacobian * (∫ x in reference 2, (factors.map (fun f => f.realValue (cell.map x))).prod)
  have moment :
      (∫ x in reference 2, (factors.map (fun f => f.realValue (cell.map x))).prod) =
        (p.1 : ℝ) * (contract p.2 : ℝ) := by
    rw [contract_real, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have algebra := expansion_sound (factors.map (values a b c)) (1, [((0,0,0),1)]) x
    simp only [List.map_map, expansionValue, polynomialValue, monomialValue,
      pow_zero, Rat.cast_one, one_mul, mul_one, add_zero] at algebra
    simp_rw [cell, triangle_coordinates]
    exact algebra.symm
  rw [moment, transport]
  simp [triangle, h, p, Rat.cast_mul, Rat.cast_abs, mul_assoc]

end

#print axioms lerp_eval
#print axioms crossing_boundary
#print axioms triangle_integral
end SciCert.UQ.AffinePolygonMoments
