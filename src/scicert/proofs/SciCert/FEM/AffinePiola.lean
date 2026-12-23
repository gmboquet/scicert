import SciCert.FEM.AffinePolynomial

/-! Actual chain rule, gradient and contravariant Piola transport on affine
cells. Facet normals are covectors; their transport is derived from the inverse
linear map and the positive volume Jacobian. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

theorem Cell.hasFDerivAt {n : Nat} (cell : Cell n) (x : Coordinates n) :
    HasFDerivAt cell.map cell.linear.toContinuousLinearMap x := by
  change HasFDerivAt (fun z => cell.origin+cell.linear z) _ x
  exact cell.linear.toContinuousLinearMap.hasFDerivAt.const_add cell.origin

theorem Cell.map_c1 {n : Nat} (cell : Cell n) : ContDiff ℝ 1 cell.map := by
  change ContDiff ℝ 1 (fun z => cell.origin+cell.linear z)
  exact contDiff_const.add cell.linear.contDiff

theorem Cell.pull_fderiv {n : Nat} (cell : Cell n) {f : Coordinates n → ℝ} (x : Coordinates n)
    (differentiable : DifferentiableAt ℝ f (cell.map x)) :
    fderiv ℝ (fun z => f (cell.map z)) x =
      (fderiv ℝ f (cell.map x)).comp cell.linear.toContinuousLinearMap :=
  (differentiable.hasFDerivAt.comp x (cell.hasFDerivAt x)).fderiv

theorem linear_apply_sum {n : Nat} (linear : Coordinates n →L[ℝ] ℝ) (v : Coordinates n) :
    linear v=∑ i : Fin n,v i*linear (Pi.single i 1) := by
  have representation : v=∑ i : Fin n,v i • (Pi.single i (1 : ℝ) : Coordinates n) := by
    ext j
    simp [Pi.smul_apply,Pi.single_apply]
  calc
    linear v=linear (∑ i : Fin n,v i • (Pi.single i (1 : ℝ) : Coordinates n)) := congrArg linear representation
    _ = ∑ i : Fin n,linear (v i • (Pi.single i (1 : ℝ) : Coordinates n)) := map_sum _ _ _
    _ = _ := by simp only [map_smul,smul_eq_mul]


theorem coordinateDerivative_proj {n : Nat} (i j : Fin n) (x : Coordinates n) :
    coordinateDerivative (fun z => z i) j x = if i=j then 1 else 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj i : Coordinates n →L[ℝ] ℝ) x (Pi.single j 1)=_
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply,eq_comm]

theorem divergence_id {n : Nat} (x : Coordinates n) : divergence (fun z : Coordinates n => z) x=(n : ℝ) := by
  simp [divergence,coordinateDerivative_proj]

def cartesianGradient {n : Nat} (f : Coordinates n → ℝ) (x : Coordinates n) : Coordinates n :=
  fun i => coordinateDerivative f i x

/-- Covectors transform by the transpose edge matrix. This is derived from
actual derivatives and the source cell map, not a coordinate-label assertion. -/
theorem Cell.gradient_chain {n : Nat} (cell : Cell n) {f : Coordinates n → ℝ} (x : Coordinates n)
    (differentiable : DifferentiableAt ℝ f (cell.map x)) :
    cartesianGradient (fun z => f (cell.map z)) x =
      cell.edge.transpose.mulVec (cartesianGradient f (cell.map x)) := by
  ext i
  change fderiv ℝ (fun z => f (cell.map z)) x (Pi.single i 1)=_
  rw [cell.pull_fderiv x differentiable]
  change fderiv ℝ f (cell.map x) (cell.linear (Pi.single i 1))=_
  rw [linear_apply_sum,cell.linear_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.mulVec,dotProduct,Pi.single_apply,cartesianGradient,coordinateDerivative]

def Cell.pushFlux {n : Nat} (cell : Cell n) (referenceFlux : Coordinates n → Coordinates n)
    (y : Coordinates n) : Coordinates n :=
  cell.jacobian⁻¹ • cell.linear (referenceFlux (cell.inverse y))

def Cell.conormal {n : Nat} (cell : Cell n) (normal : Coordinates n →L[ℝ] ℝ) : Coordinates n →L[ℝ] ℝ :=
  cell.jacobian • normal.comp cell.linear.symm.toContinuousLinearMap

theorem Cell.piola_pairing {n : Nat} (cell : Cell n) (q : Coordinates n → Coordinates n)
    {f : Coordinates n → ℝ} (x : Coordinates n)
    (differentiable : DifferentiableAt ℝ f (cell.map x)) :
    cell.jacobian*fderiv ℝ f (cell.map x) (cell.pushFlux q (cell.map x)) =
      fderiv ℝ (fun z => f (cell.map z)) x (q x) := by
  rw [cell.pull_fderiv x differentiable]
  change cell.jacobian*fderiv ℝ f (cell.map x)
    (cell.jacobian⁻¹ • cell.linear (q (cell.inverse (cell.map x)))) =
    fderiv ℝ f (cell.map x) (cell.linear (q x))
  rw [cell.inverse_map,map_smul,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt cell.jacobian_positive),one_mul]

/-- The transformed conormal and Piola flux have exactly the original facet
pairing. No inverse-height barycentric normalization is introduced. -/
theorem Cell.conormal_pairing {n : Nat} (cell : Cell n) (q : Coordinates n → Coordinates n)
    (normal : Coordinates n →L[ℝ] ℝ) (x : Coordinates n) :
    cell.conormal normal (cell.pushFlux q (cell.map x))=normal (q x) := by
  change cell.jacobian*normal (cell.linear.symm
    (cell.jacobian⁻¹ • cell.linear (q (cell.inverse (cell.map x)))))=normal (q x)
  rw [cell.inverse_map,map_smul,cell.linear.symm_apply_apply,map_smul,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt cell.jacobian_positive),one_mul]

def Cell.pushDivergence {n : Nat} (cell : Cell n) (q : Coordinates n → Coordinates n) (y : Coordinates n) : ℝ :=
  cell.jacobian⁻¹*divergence q (cell.inverse y)


def referenceBottomNormal {n : Nat} (i : Fin n) : Coordinates n →L[ℝ] ℝ :=
  -ContinuousLinearMap.proj i

def referenceTopNormal (n : Nat) : Coordinates n →L[ℝ] ℝ :=
  ∑ i : Fin n,ContinuousLinearMap.proj i

theorem referenceBottomNormal_apply {n : Nat} (i : Fin n) (v : Coordinates n) :
    referenceBottomNormal i v = -v i := rfl

theorem referenceTopNormal_apply {n : Nat} (v : Coordinates n) :
    referenceTopNormal n v=∑ i : Fin n,v i := by
  simp [referenceTopNormal]

theorem referenceBottomNormal_face {n : Nat} (i : Fin (n+1)) (x : Coordinates n) :
    referenceBottomNormal i (bottomFace i x)=0 := by
  simp [referenceBottomNormal_apply,bottomFace]

theorem referenceTopNormal_face {n : Nat} (i : Fin (n+1)) (x : Coordinates n) :
    referenceTopNormal (n+1) (topFace i x)=1 := by
  rw [referenceTopNormal_apply]
  change (∑ j,(i.insertNth (height x) x) j)=1
  rw [sum_insert]
  unfold height
  ring

theorem Cell.map_sub {n : Nat} (cell : Cell n) (u v : Coordinates n) :
    cell.map u-cell.map v=cell.linear (u-v) := by
  change cell.origin+cell.linear u-(cell.origin+cell.linear v)=_
  rw [_root_.map_sub]
  abel

/-- Normal transport is tied to the actual affine displacement, so tangency
and the outward side cannot be changed by a separately supplied normal label. -/
theorem Cell.conormal_displacement {n : Nat} (cell : Cell n) (normal : Coordinates n →L[ℝ] ℝ)
    (u v : Coordinates n) :
    cell.conormal normal (cell.map u-cell.map v)=cell.jacobian*normal (u-v) := by
  change cell.jacobian*normal (cell.linear.symm (cell.map u-cell.map v))=_
  rw [cell.map_sub,cell.linear.symm_apply_apply]

theorem Cell.bottom_outward {n : Nat} (cell : Cell (n+1)) (i : Fin (n+1)) (x : Coordinates n) :
    cell.conormal (referenceBottomNormal i)
      (cell.map (Pi.single i 1)-cell.map (bottomFace i x)) = -cell.jacobian := by
  rw [cell.conormal_displacement,_root_.map_sub,referenceBottomNormal_face,sub_zero]
  simp [referenceBottomNormal_apply]

theorem Cell.top_outward {n : Nat} (cell : Cell (n+1)) (i : Fin (n+1)) (x : Coordinates n) :
    cell.conormal (referenceTopNormal (n+1))
      (cell.map 0-cell.map (topFace i x)) = -cell.jacobian := by
  rw [cell.conormal_displacement,_root_.map_sub,map_zero,referenceTopNormal_face]
  ring


def covector {n : Nat} (coefficients : Coordinates n) : Coordinates n →L[ℝ] ℝ :=
  ∑ i : Fin n,coefficients i • ContinuousLinearMap.proj i

theorem covector_apply {n : Nat} (coefficients v : Coordinates n) :
    covector coefficients v=∑ i : Fin n,coefficients i*v i := by
  simp [covector,smul_eq_mul]

/-- A finite forward-matrix check identifies a source-coordinate conormal
with the actual transported functional, without evaluating an unchecked inverse. -/
theorem Cell.conormal_characterization {n : Nat} (cell : Cell n)
    (candidate normal : Coordinates n →L[ℝ] ℝ) :
    candidate=cell.conormal normal ↔ ∀ j : Fin n,
      candidate (cell.linear (Pi.single j 1))=cell.jacobian*normal (Pi.single j 1) := by
  constructor
  · rintro rfl j
    change cell.jacobian*normal (cell.linear.symm (cell.linear (Pi.single j 1)))=_
    rw [cell.linear.symm_apply_apply]
  · intro checks
    apply ContinuousLinearMap.ext
    intro y
    have representation := linear_apply_sum (candidate.comp cell.linear.toContinuousLinearMap) (cell.linear.symm y)
    change candidate (cell.linear (cell.linear.symm y))=
      ∑ i : Fin n,(cell.linear.symm y) i*candidate (cell.linear (Pi.single i 1)) at representation
    rw [cell.linear.apply_symm_apply] at representation
    change candidate y=cell.jacobian*normal (cell.linear.symm y)
    rw [representation,linear_apply_sum normal (cell.linear.symm y),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [checks i]
    ring

/-- The source-coordinate product divergence equals the actual scalar
functional applied to the vector plus its divergence term. -/
theorem divergence_times_scalar {n : Nat} {q : Coordinates n → Coordinates n} {f : Coordinates n → ℝ}
    (smooth : ContDiff ℝ 1 q) (scalar : ContDiff ℝ 1 f) (x : Coordinates n) :
    divergence (fun z => f z • q z) x =
      fderiv ℝ f x (q x)+divergence q x*f x := by
  have component (i : Fin n) : ContDiff ℝ 1 (fun z => q z i) := by fun_prop
  have derivative (i : Fin n) :
      coordinateDerivative (fun z => (f z • q z) i) i x =
        coordinateDerivative f i x*q x i+f x*coordinateDerivative (fun z => q z i) i x :=
    coordinateDerivative_mul scalar (component i) i x
  simp only [divergence,derivative,Finset.sum_add_distrib]
  rw [linear_apply_sum]
  simp only [← Finset.mul_sum,← Finset.sum_mul,coordinateDerivative]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

/-- Actual physical-cell Green identity for Piola fluxes. It establishes the
weak divergence transport and retains every parameterized facet contribution. -/
theorem Cell.piola_green {n : Nat} (cell : Cell (n+1)) {q : Coordinates (n+1) → Coordinates (n+1)}
    {f : Coordinates (n+1) → ℝ} (smooth : ContDiff ℝ 1 q) (scalar : ContDiff ℝ 1 f) :
    (∫ y in cell.domain,fderiv ℝ f y (cell.pushFlux q y)+cell.pushDivergence q y*f y) =
      ∑ i : Fin (n+1),((∫ x in reference n,f (cell.map (topFace i x))*q (topFace i x) i)-
        (∫ x in reference n,f (cell.map (bottomFace i x))*q (bottomFace i x) i)) := by
  let pulled : Coordinates (n+1) → ℝ := fun z => f (cell.map z)
  have pulledC1 : ContDiff ℝ 1 pulled := scalar.comp cell.map_c1
  have productC1 : ContDiff ℝ 1 (fun z => pulled z • q z) := pulledC1.smul smooth
  have gaussIdentity := gauss productC1
  have pointwise (x : Coordinates (n+1)) :
      cell.jacobian*(fderiv ℝ f (cell.map x) (cell.pushFlux q (cell.map x))+
        cell.pushDivergence q (cell.map x)*f (cell.map x)) =
      divergence (fun z => pulled z • q z) x := by
    rw [mul_add,cell.piola_pairing q x (scalar.differentiable (by simp) _),
      divergence_times_scalar smooth pulledC1]
    change fderiv ℝ pulled x (q x)+
      cell.jacobian*(cell.jacobian⁻¹*divergence q (cell.inverse (cell.map x))*pulled x)=_
    rw [cell.inverse_map]
    have nonzero := ne_of_gt cell.jacobian_positive
    field_simp
  rw [cell.integral_change,← integral_const_mul]
  trans ∫ x in reference (n+1),divergence (fun z => pulled z • q z) x
  · exact integral_congr_ae (Filter.Eventually.of_forall pointwise)
  · exact gaussIdentity

#print axioms Cell.hasFDerivAt
#print axioms Cell.map_c1
#print axioms Cell.pull_fderiv
#print axioms linear_apply_sum
#print axioms Cell.gradient_chain
#print axioms Cell.piola_pairing
#print axioms Cell.conormal_pairing
#print axioms divergence_times_scalar
#print axioms Cell.piola_green
#print axioms referenceBottomNormal_apply
#print axioms referenceTopNormal_apply
#print axioms referenceBottomNormal_face
#print axioms referenceTopNormal_face
#print axioms Cell.map_sub
#print axioms Cell.conormal_displacement
#print axioms Cell.bottom_outward
#print axioms Cell.top_outward
#print axioms covector_apply
#print axioms Cell.conormal_characterization
#print axioms coordinateDerivative_proj
#print axioms divergence_id
end
end SciCert.FEM.SimplexIntegration
