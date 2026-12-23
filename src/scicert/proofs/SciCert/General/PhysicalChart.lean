import Mathlib.Tactic

/-! Bounded two-dimensional affine physical charts.

This is coordinate transport, not fixed-reference unit conversion or empirical
calibration.  The source measure is represented by its finite total volume and
the diffusion identity is an algebraic weak-form density identity. -/
namespace SciCert.General.PhysicalChart

structure Vector2 where
  x : ℚ
  y : ℚ
  deriving DecidableEq, Repr

structure Matrix2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr

@[ext] theorem Vector2.ext {left right : Vector2}
    (x : left.x = right.x) (y : left.y = right.y) : left = right := by
  cases left
  cases right
  simp_all

@[ext] theorem Matrix2.ext {left right : Matrix2}
    (a : left.a = right.a) (b : left.b = right.b)
    (c : left.c = right.c) (d : left.d = right.d) : left = right := by
  cases left
  cases right
  simp_all

def Matrix2.det (m : Matrix2) : ℚ := m.a * m.d - m.b * m.c

def Matrix2.transpose (m : Matrix2) : Matrix2 := ⟨m.a, m.c, m.b, m.d⟩

def Matrix2.mul (left right : Matrix2) : Matrix2 where
  a := left.a * right.a + left.b * right.c
  b := left.a * right.b + left.b * right.d
  c := left.c * right.a + left.d * right.c
  d := left.c * right.b + left.d * right.d

def Matrix2.scale (factor : ℚ) (m : Matrix2) : Matrix2 :=
  ⟨factor * m.a, factor * m.b, factor * m.c, factor * m.d⟩

def Matrix2.identity : Matrix2 := ⟨1, 0, 0, 1⟩

def Matrix2.apply (m : Matrix2) (v : Vector2) : Vector2 :=
  ⟨m.a * v.x + m.b * v.y, m.c * v.x + m.d * v.y⟩

def Matrix2.covectorApply (m : Matrix2) (g : Vector2) : Vector2 :=
  m.transpose.apply g

def Vector2.sub (left right : Vector2) : Vector2 := ⟨left.x - right.x, left.y - right.y⟩

def Vector2.dot (left right : Vector2) : ℚ := left.x * right.x + left.y * right.y

def Matrix2.bilinear (m : Matrix2) (left right : Vector2) : ℚ := left.dot (m.apply right)

def Matrix2.inverse (m : Matrix2) : Matrix2 :=
  ⟨m.d / m.det, -m.b / m.det, -m.c / m.det, m.a / m.det⟩

theorem Matrix2.inverse_mul (m : Matrix2) (nonzero : m.det ≠ 0) :
    m.inverse.mul m = Matrix2.identity := by
  rcases m with ⟨a, b, c, d⟩
  simp only [inverse, mul, identity]
  apply Matrix2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

theorem Matrix2.mul_inverse (m : Matrix2) (nonzero : m.det ≠ 0) :
    m.mul m.inverse = Matrix2.identity := by
  rcases m with ⟨a, b, c, d⟩
  simp only [inverse, mul, identity]
  apply Matrix2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

structure Chart where
  matrix : Matrix2
  translation : Vector2
  jacobian_nonzero : matrix.det ≠ 0

/-- The forward map is x = A ξ + t. -/
def Chart.map (chart : Chart) (source : Vector2) : Vector2 where
  x := (chart.matrix.apply source).x + chart.translation.x
  y := (chart.matrix.apply source).y + chart.translation.y

def Chart.inverseMap (chart : Chart) (physical : Vector2) : Vector2 :=
  chart.matrix.inverse.apply (physical.sub chart.translation)

theorem Chart.inverseMap_map (chart : Chart) (source : Vector2) :
    chart.inverseMap (chart.map source) = source := by
  rcases chart with ⟨⟨a, b, c, d⟩, ⟨tx, ty⟩, nonzero⟩
  rcases source with ⟨x, y⟩
  simp only [inverseMap, map, Matrix2.apply, Vector2.sub, Matrix2.inverse]
  apply Vector2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix2.det] at * <;> ring

def Chart.absoluteJacobian (chart : Chart) : ℚ := |chart.matrix.det|

theorem Chart.absoluteJacobian_nonzero (chart : Chart) : chart.absoluteJacobian ≠ 0 := by
  exact abs_ne_zero.mpr chart.jacobian_nonzero

/-- Total volume transport uses the absolute Jacobian; signed volume retains orientation. -/
def Chart.physicalVolume (chart : Chart) (sourceVolume : ℚ) : ℚ :=
  chart.absoluteJacobian * sourceVolume

def Chart.signedPhysicalVolume (chart : Chart) (sourceVolume : ℚ) : ℚ :=
  chart.matrix.det * sourceVolume

theorem Chart.physicalVolume_eq (chart : Chart) (sourceVolume : ℚ) :
    chart.physicalVolume sourceVolume = chart.absoluteJacobian * sourceVolume := rfl

theorem Chart.signedPhysicalVolume_eq (chart : Chart) (sourceVolume : ℚ) :
    chart.signedPhysicalVolume sourceVolume = chart.matrix.det * sourceVolume := rfl

theorem Chart.signed_volume_orientation (chart : Chart) (sourceVolume : ℚ) :
    (0 < chart.matrix.det → chart.signedPhysicalVolume sourceVolume = chart.physicalVolume sourceVolume) ∧
    (chart.matrix.det < 0 → chart.signedPhysicalVolume sourceVolume = -chart.physicalVolume sourceVolume) := by
  constructor
  · intro positive
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_pos positive]
  · intro negative
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_neg negative]
    ring

/-- A physical covector pulls back to Aᵀg; translation does not enter. -/
def Chart.physicalGradient (chart : Chart) (sourceGradient : Vector2) : Vector2 :=
  chart.matrix.inverse.transpose.apply sourceGradient

theorem Chart.gradient_pullback (chart : Chart) (sourceGradient : Vector2) :
    chart.matrix.covectorApply (chart.physicalGradient sourceGradient) = sourceGradient := by
  rcases chart with ⟨⟨a, b, c, d⟩, translation, nonzero⟩
  rcases sourceGradient with ⟨gx, gy⟩
  simp only [Matrix2.covectorApply, physicalGradient, Matrix2.transpose, Matrix2.apply,
    Matrix2.inverse]
  apply Vector2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix2.det] at * <;> ring

/-- If K is the chart diffusion matrix, Kₓ = A K Aᵀ / |det A|. -/
def Chart.physicalDiffusion (chart : Chart) (sourceDiffusion : Matrix2) : Matrix2 :=
  Matrix2.scale (1 / chart.absoluteJacobian)
    ((chart.matrix.mul sourceDiffusion).mul chart.matrix.transpose)

/-- The determinant factor and both covector transports cancel exactly in the
physical weak-form density.  This is the bounded affine algebraic content of
∫ₓ gₓᵀKₓhₓ dx = ∫ξ (Aᵀgₓ)ᵀK(Aᵀhₓ)dξ. -/
theorem Chart.diffusion_density (chart : Chart) (sourceDiffusion : Matrix2)
    (left right : Vector2) :
    chart.absoluteJacobian * (chart.physicalDiffusion sourceDiffusion).bilinear
      (chart.physicalGradient left) (chart.physicalGradient right) =
    sourceDiffusion.bilinear left right := by
  rcases chart with ⟨⟨a, b, c, d⟩, translation, nonzero⟩
  rcases sourceDiffusion with ⟨ka, kb, kc, kd⟩
  rcases left with ⟨lx, ly⟩
  rcases right with ⟨rx, ry⟩
  have determinant_nonzero : a * d - b * c ≠ 0 := nonzero
  have absolute_nonzero : |a * d - b * c| ≠ 0 := abs_ne_zero.mpr determinant_nonzero
  simp only [absoluteJacobian, physicalDiffusion, physicalGradient, Matrix2.bilinear,
    Matrix2.scale, Matrix2.mul, Matrix2.transpose, Matrix2.apply, Matrix2.inverse,
    Matrix2.det, Vector2.dot] at *
  field_simp [determinant_nonzero, absolute_nonzero]
  ring

/-- A source-indexed bounded declaration.  The three source identifiers are
retained as indices; their external empirical meaning is not asserted here. -/
structure Declaration where
  identifier : String
  domain : String
  physicalFrame : String
  measureSource : String
  gradientSource : String
  operatorSource : String
  sourceVolume : ℚ
  matrix : Matrix2
  translation : Vector2
  sourceGradient : Vector2
  sourceDiffusion : Matrix2
  jacobian_nonzero : matrix.det ≠ 0
  source_volume_nonnegative : 0 ≤ sourceVolume
  diffusion_symmetric : sourceDiffusion.transpose = sourceDiffusion
  deriving DecidableEq, Repr

def Declaration.chart (declaration : Declaration) : Chart :=
  ⟨declaration.matrix, declaration.translation, declaration.jacobian_nonzero⟩

theorem Declaration.change_of_variables (declaration : Declaration) :
    declaration.chart.physicalVolume declaration.sourceVolume =
        declaration.chart.absoluteJacobian * declaration.sourceVolume ∧
    declaration.chart.signedPhysicalVolume declaration.sourceVolume =
        declaration.matrix.det * declaration.sourceVolume ∧
    declaration.matrix.covectorApply
        (declaration.chart.physicalGradient declaration.sourceGradient) = declaration.sourceGradient ∧
    declaration.chart.absoluteJacobian *
        (declaration.chart.physicalDiffusion declaration.sourceDiffusion).bilinear
          (declaration.chart.physicalGradient declaration.sourceGradient)
          (declaration.chart.physicalGradient declaration.sourceGradient) =
      declaration.sourceDiffusion.bilinear declaration.sourceGradient declaration.sourceGradient := by
  exact ⟨rfl, rfl, declaration.chart.gradient_pullback _,
    declaration.chart.diffusion_density _ _ _⟩

theorem Declaration.orientation_sign (declaration : Declaration) :
    (0 < declaration.matrix.det → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      declaration.chart.physicalVolume declaration.sourceVolume) ∧
    (declaration.matrix.det < 0 → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      -declaration.chart.physicalVolume declaration.sourceVolume) :=
  declaration.chart.signed_volume_orientation _

/-- Bounded three-dimensional affine charts use the same coordinate-transport
semantics as `Chart`, with a distinct fixed-arity rational representation. -/
structure Vector3 where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

structure Matrix3 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  g : ℚ
  h : ℚ
  i : ℚ
  deriving DecidableEq, Repr

@[ext] theorem Vector3.ext {left right : Vector3}
    (x : left.x = right.x) (y : left.y = right.y) (z : left.z = right.z) : left = right := by
  cases left
  cases right
  simp_all

@[ext] theorem Matrix3.ext {left right : Matrix3}
    (a : left.a = right.a) (b : left.b = right.b) (c : left.c = right.c)
    (d : left.d = right.d) (e : left.e = right.e) (f : left.f = right.f)
    (g : left.g = right.g) (h : left.h = right.h) (i : left.i = right.i) : left = right := by
  cases left
  cases right
  simp_all

def Matrix3.det (m : Matrix3) : ℚ :=
  m.a * (m.e * m.i - m.f * m.h) - m.b * (m.d * m.i - m.f * m.g) +
    m.c * (m.d * m.h - m.e * m.g)

def Matrix3.transpose (m : Matrix3) : Matrix3 := ⟨m.a, m.d, m.g, m.b, m.e, m.h, m.c, m.f, m.i⟩

def Matrix3.mul (left right : Matrix3) : Matrix3 where
  a := left.a * right.a + left.b * right.d + left.c * right.g
  b := left.a * right.b + left.b * right.e + left.c * right.h
  c := left.a * right.c + left.b * right.f + left.c * right.i
  d := left.d * right.a + left.e * right.d + left.f * right.g
  e := left.d * right.b + left.e * right.e + left.f * right.h
  f := left.d * right.c + left.e * right.f + left.f * right.i
  g := left.g * right.a + left.h * right.d + left.i * right.g
  h := left.g * right.b + left.h * right.e + left.i * right.h
  i := left.g * right.c + left.h * right.f + left.i * right.i

def Matrix3.scale (factor : ℚ) (m : Matrix3) : Matrix3 :=
  ⟨factor * m.a, factor * m.b, factor * m.c,
   factor * m.d, factor * m.e, factor * m.f,
   factor * m.g, factor * m.h, factor * m.i⟩

def Matrix3.identity : Matrix3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def Matrix3.apply (m : Matrix3) (v : Vector3) : Vector3 :=
  ⟨m.a * v.x + m.b * v.y + m.c * v.z,
   m.d * v.x + m.e * v.y + m.f * v.z,
   m.g * v.x + m.h * v.y + m.i * v.z⟩

def Matrix3.covectorApply (m : Matrix3) (gradient : Vector3) : Vector3 :=
  m.transpose.apply gradient

def Vector3.sub (left right : Vector3) : Vector3 :=
  ⟨left.x - right.x, left.y - right.y, left.z - right.z⟩

def Vector3.dot (left right : Vector3) : ℚ :=
  left.x * right.x + left.y * right.y + left.z * right.z

def Matrix3.bilinear (m : Matrix3) (left right : Vector3) : ℚ := left.dot (m.apply right)

def Matrix3.inverse (m : Matrix3) : Matrix3 :=
  ⟨(m.e * m.i - m.f * m.h) / m.det, (m.c * m.h - m.b * m.i) / m.det,
   (m.b * m.f - m.c * m.e) / m.det,
   (m.f * m.g - m.d * m.i) / m.det, (m.a * m.i - m.c * m.g) / m.det,
   (m.c * m.d - m.a * m.f) / m.det,
   (m.d * m.h - m.e * m.g) / m.det, (m.b * m.g - m.a * m.h) / m.det,
   (m.a * m.e - m.b * m.d) / m.det⟩

theorem Matrix3.inverse_mul (m : Matrix3) (nonzero : m.det ≠ 0) :
    m.inverse.mul m = Matrix3.identity := by
  rcases m with ⟨a, b, c, d, e, f, g, h, i⟩
  simp only [inverse, mul, identity]
  apply Matrix3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

theorem Matrix3.mul_inverse (m : Matrix3) (nonzero : m.det ≠ 0) :
    m.mul m.inverse = Matrix3.identity := by
  rcases m with ⟨a, b, c, d, e, f, g, h, i⟩
  simp only [inverse, mul, identity]
  apply Matrix3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

structure Chart3 where
  matrix : Matrix3
  translation : Vector3
  jacobian_nonzero : matrix.det ≠ 0

/-- The forward map is x = A ξ + t. -/
def Chart3.map (chart : Chart3) (source : Vector3) : Vector3 where
  x := (chart.matrix.apply source).x + chart.translation.x
  y := (chart.matrix.apply source).y + chart.translation.y
  z := (chart.matrix.apply source).z + chart.translation.z

def Chart3.inverseMap (chart : Chart3) (physical : Vector3) : Vector3 :=
  chart.matrix.inverse.apply (physical.sub chart.translation)

theorem Chart3.inverseMap_map (chart : Chart3) (source : Vector3) :
    chart.inverseMap (chart.map source) = source := by
  rcases chart with ⟨⟨a, b, c, d, e, f, g, h, i⟩, ⟨tx, ty, tz⟩, nonzero⟩
  rcases source with ⟨x, y, z⟩
  simp only [inverseMap, map, Matrix3.apply, Vector3.sub, Matrix3.inverse]
  apply Vector3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix3.det] at * <;> ring

def Chart3.absoluteJacobian (chart : Chart3) : ℚ := |chart.matrix.det|

theorem Chart3.absoluteJacobian_nonzero (chart : Chart3) : chart.absoluteJacobian ≠ 0 := by
  exact abs_ne_zero.mpr chart.jacobian_nonzero

def Chart3.physicalVolume (chart : Chart3) (sourceVolume : ℚ) : ℚ :=
  chart.absoluteJacobian * sourceVolume

def Chart3.signedPhysicalVolume (chart : Chart3) (sourceVolume : ℚ) : ℚ :=
  chart.matrix.det * sourceVolume

theorem Chart3.physicalVolume_eq (chart : Chart3) (sourceVolume : ℚ) :
    chart.physicalVolume sourceVolume = chart.absoluteJacobian * sourceVolume := rfl

theorem Chart3.signedPhysicalVolume_eq (chart : Chart3) (sourceVolume : ℚ) :
    chart.signedPhysicalVolume sourceVolume = chart.matrix.det * sourceVolume := rfl

theorem Chart3.signed_volume_orientation (chart : Chart3) (sourceVolume : ℚ) :
    (0 < chart.matrix.det → chart.signedPhysicalVolume sourceVolume = chart.physicalVolume sourceVolume) ∧
    (chart.matrix.det < 0 → chart.signedPhysicalVolume sourceVolume = -chart.physicalVolume sourceVolume) := by
  constructor
  · intro positive
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_pos positive]
  · intro negative
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_neg negative]
    ring

/-- A physical covector pulls back to Aᵀg; translation does not enter. -/
def Chart3.physicalGradient (chart : Chart3) (sourceGradient : Vector3) : Vector3 :=
  chart.matrix.inverse.transpose.apply sourceGradient

theorem Chart3.gradient_pullback (chart : Chart3) (sourceGradient : Vector3) :
    chart.matrix.covectorApply (chart.physicalGradient sourceGradient) = sourceGradient := by
  rcases chart with ⟨⟨a, b, c, d, e, f, g, h, i⟩, translation, nonzero⟩
  rcases sourceGradient with ⟨gx, gy, gz⟩
  simp only [Matrix3.covectorApply, physicalGradient, Matrix3.transpose, Matrix3.apply,
    Matrix3.inverse]
  apply Vector3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix3.det] at * <;> ring

/-- If K is the chart diffusion matrix, Kₓ = A K Aᵀ / |det A|. -/
def Chart3.physicalDiffusion (chart : Chart3) (sourceDiffusion : Matrix3) : Matrix3 :=
  Matrix3.scale (1 / chart.absoluteJacobian)
    ((chart.matrix.mul sourceDiffusion).mul chart.matrix.transpose)

theorem Matrix3.bilinear_scale (factor : ℚ) (m : Matrix3) (left right : Vector3) :
    (Matrix3.scale factor m).bilinear left right = factor * m.bilinear left right := by
  rcases m with ⟨a, b, c, d, e, f, g, h, i⟩
  rcases left with ⟨lx, ly, lz⟩
  rcases right with ⟨rx, ry, rz⟩
  simp only [scale, bilinear, apply, Vector3.dot]
  ring

theorem Matrix3.bilinear_mul_transpose (a d : Matrix3) (left right : Vector3) :
    ((a.mul d).mul a.transpose).bilinear left right =
      d.bilinear (a.transpose.apply left) (a.transpose.apply right) := by
  rcases a with ⟨aa, ab, ac, ad, ae, af, ag, ah, ai⟩
  rcases d with ⟨da, db, dc, dd, de, df, dg, dh, di⟩
  rcases left with ⟨lx, ly, lz⟩
  rcases right with ⟨rx, ry, rz⟩
  simp only [bilinear, mul, transpose, apply, Vector3.dot]
  ring

/-- The determinant factor and both covector transports cancel exactly in the
physical weak-form density. -/
theorem Chart3.diffusion_density (chart : Chart3) (sourceDiffusion : Matrix3)
    (left right : Vector3) :
    chart.absoluteJacobian * (chart.physicalDiffusion sourceDiffusion).bilinear
      (chart.physicalGradient left) (chart.physicalGradient right) =
    sourceDiffusion.bilinear left right := by
  simp only [physicalDiffusion, Matrix3.bilinear_scale]
  rw [Matrix3.bilinear_mul_transpose]
  change chart.absoluteJacobian * (1 / chart.absoluteJacobian *
    sourceDiffusion.bilinear
      (chart.matrix.covectorApply (chart.physicalGradient left))
      (chart.matrix.covectorApply (chart.physicalGradient right))) = _
  rw [chart.gradient_pullback, chart.gradient_pullback]
  field_simp [chart.absoluteJacobian_nonzero]

/-- A source-indexed bounded 3D declaration. -/
structure Declaration3 where
  identifier : String
  domain : String
  physicalFrame : String
  measureSource : String
  gradientSource : String
  operatorSource : String
  sourceVolume : ℚ
  matrix : Matrix3
  translation : Vector3
  sourceGradient : Vector3
  sourceDiffusion : Matrix3
  jacobian_nonzero : matrix.det ≠ 0
  source_volume_nonnegative : 0 ≤ sourceVolume
  diffusion_symmetric : sourceDiffusion.transpose = sourceDiffusion
  deriving DecidableEq, Repr

def Declaration3.chart (declaration : Declaration3) : Chart3 :=
  ⟨declaration.matrix, declaration.translation, declaration.jacobian_nonzero⟩

theorem Declaration3.change_of_variables (declaration : Declaration3) :
    declaration.chart.physicalVolume declaration.sourceVolume =
        declaration.chart.absoluteJacobian * declaration.sourceVolume ∧
    declaration.chart.signedPhysicalVolume declaration.sourceVolume =
        declaration.matrix.det * declaration.sourceVolume ∧
    declaration.matrix.covectorApply
        (declaration.chart.physicalGradient declaration.sourceGradient) = declaration.sourceGradient ∧
    declaration.chart.absoluteJacobian *
        (declaration.chart.physicalDiffusion declaration.sourceDiffusion).bilinear
          (declaration.chart.physicalGradient declaration.sourceGradient)
          (declaration.chart.physicalGradient declaration.sourceGradient) =
      declaration.sourceDiffusion.bilinear declaration.sourceGradient declaration.sourceGradient := by
  exact ⟨rfl, rfl, declaration.chart.gradient_pullback _,
    declaration.chart.diffusion_density _ _ _⟩

theorem Declaration3.orientation_sign (declaration : Declaration3) :
    (0 < declaration.matrix.det → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      declaration.chart.physicalVolume declaration.sourceVolume) ∧
    (declaration.matrix.det < 0 → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      -declaration.chart.physicalVolume declaration.sourceVolume) :=
  declaration.chart.signed_volume_orientation _

#print axioms Matrix2.inverse_mul
#print axioms Matrix2.mul_inverse
#print axioms Chart.inverseMap_map
#print axioms Chart.signed_volume_orientation
#print axioms Chart.gradient_pullback
#print axioms Chart.diffusion_density
#print axioms Declaration.change_of_variables
#print axioms Declaration.orientation_sign
#print axioms Matrix3.inverse_mul
#print axioms Matrix3.mul_inverse
#print axioms Chart3.inverseMap_map
#print axioms Chart3.signed_volume_orientation
#print axioms Chart3.gradient_pullback
#print axioms Chart3.diffusion_density
#print axioms Declaration3.change_of_variables
#print axioms Declaration3.orientation_sign

end SciCert.General.PhysicalChart
