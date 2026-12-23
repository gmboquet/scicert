import SciCert.FEM.SimplexSymmetry

/-! Canonical simplex facets, finite vertex matching and actual cell Green
identities. Facet parameter integrals are retained with their conormal density. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

def simplexVertex {n : Nat} : Fin (n+1) → Coordinates n :=
  Fin.cases 0 (fun i => Pi.single i 1)

theorem barycentric_simplexVertex {n : Nat} (k i : Fin (n+1)) :
    barycentric (simplexVertex k) i=if i=k then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [barycentric,simplexVertex,height]
  · refine Fin.cases ?_ (fun l => ?_) i <;> simp [barycentric,simplexVertex,height,Pi.single_apply,eq_comm]

theorem barycentric_reconstruct {n : Nat} (x : Coordinates n) :
    (∑ k,barycentric x k • simplexVertex k)=x := by
  rw [Fin.sum_univ_succ]
  ext j
  simp [barycentric,simplexVertex,Pi.single_apply]

theorem affine_barycentric {n : Nat} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (linear : Coordinates n →ₗ[ℝ] E) (origin : E) (x : Coordinates n) :
    origin+linear x=∑ k,barycentric x k • (origin+linear (simplexVertex k)) := by
  symm
  simp_rw [smul_add,← map_smul]
  rw [Finset.sum_add_distrib,← Finset.sum_smul,barycentric_sum,one_smul,← map_sum,barycentric_reconstruct]

/-- Index zero is the top face. Index i+1 is coordinate-bottom face i. -/
def referenceFacet {n : Nat} : Fin (n+2) → Coordinates n → Coordinates (n+1) :=
  Fin.cases (topFace 0) bottomFace

def facetNormal {n : Nat} : Fin (n+2) → Coordinates (n+1) →L[ℝ] ℝ :=
  Fin.cases (referenceTopNormal (n+1)) referenceBottomNormal

theorem referenceFacet_continuous {n : Nat} (face : Fin (n+2)) : Continuous (referenceFacet face) := by
  refine Fin.cases (topFace_continuous 0) (fun i => bottomFace_continuous i) face

def facetLinear {n : Nat} (face : Fin (n+2)) : Coordinates n →ₗ[ℝ] Coordinates (n+1) :=
  LinearMap.pi (Fin.cases
    (Fin.cases (-(∑ i : Fin n,LinearMap.proj i)) (fun i => LinearMap.proj i))
    (fun i => Fin.succAboveCases i 0 (fun j => LinearMap.proj j)) face)

theorem referenceFacet_affine {n : Nat} (face : Fin (n+2)) (x : Coordinates n) :
    referenceFacet face x=referenceFacet face 0+facetLinear face x := by
  refine Fin.cases ?_ (fun i => ?_) face
  · rw [show referenceFacet (0 : Fin (n+2))=topFace 0 from rfl,topFace_zero,topFace_zero]
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [barycentric,height,facetLinear,sub_eq_add_neg]
    · simp [barycentric,facetLinear]
  · ext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;>
      simp [referenceFacet,bottomFace,facetLinear]

def Cell.facetMap {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) (x : Coordinates n) : Coordinates (n+1) :=
  cell.map (referenceFacet face x)

theorem Cell.facetMap_continuous {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) :
    Continuous (cell.facetMap face) := cell.homeomorph.continuous.comp (referenceFacet_continuous face)

def Cell.facetVertex {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) (k : Fin (n+1)) : Coordinates (n+1) :=
  cell.facetMap face (simplexVertex k)

/-- The original cell vertex index represented by each canonical facet vertex. -/
def facetVertexIndex {n : Nat} : Fin (n+2) → Fin (n+1) → Fin (n+2) :=
  Fin.cases (fun k => k.succ) (fun i => Fin.cases 0 (fun j => (i.succAbove j).succ))

theorem Cell.facetVertex_source {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) (k : Fin (n+1)) :
    cell.facetVertex face k=cell.vertex (facetVertexIndex face k) := by
  refine Fin.cases ?_ (fun i => ?_) face
  · change cell.map (topFace 0 (simplexVertex k))=cell.map (Pi.single k 1)
    congr 1
    rw [topFace_zero]
    ext j
    simp [barycentric_simplexVertex,Pi.single_apply]
  · refine Fin.cases ?_ (fun j => ?_) k
    · change cell.map (bottomFace i 0)=cell.origin
      have zero : bottomFace i (0 : Coordinates n)=0 := by
        ext l
        refine Fin.succAboveCases i ?_ (fun _ => ?_) l <;> simp [bottomFace]
      rw [zero,Cell.map_apply]
      simp
    · change cell.map (bottomFace i (Pi.single j 1))=cell.map (Pi.single (i.succAbove j) 1)
      congr 1
      ext l
      refine Fin.succAboveCases i ?_ (fun l => ?_) l <;>
        simp [bottomFace,Pi.single_apply,i.succAbove_ne,eq_comm]

theorem Cell.facetMap_affine {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) (x : Coordinates n) :
    cell.facetMap face x=cell.facetMap face 0+
      (cell.linear.toLinearMap.comp (facetLinear face)) x := by
  unfold Cell.facetMap
  rw [referenceFacet_affine face x]
  change cell.origin+cell.linear (referenceFacet face 0+facetLinear face x)=
    (cell.origin+cell.linear (referenceFacet face 0))+cell.linear (facetLinear face x)
  rw [map_add]
  abel

theorem Cell.facetMap_barycentric {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) (x : Coordinates n) :
    cell.facetMap face x=∑ k,barycentric x k • cell.facetVertex face k := by
  rw [cell.facetMap_affine face x,affine_barycentric]
  apply Finset.sum_congr rfl
  intro k _
  rw [← cell.facetMap_affine face (simplexVertex k)]
  rfl

/-- Finite geometric matching: a permutation and one actual vertex equality
per facet vertex. The parameter-map equality is a theorem, not an input. -/
structure FacetMatch {n : Nat} (left : Cell (n+1)) (leftFace : Fin (n+2))
    (right : Cell (n+1)) (rightFace : Fin (n+2)) where
  permutation : Equiv.Perm (Fin (n+1))
  vertices : ∀ k,right.facetVertex rightFace k=left.facetVertex leftFace (permutation k)

theorem FacetMatch.map_eq {n : Nat} {left right : Cell (n+1)} {leftFace rightFace : Fin (n+2)}
    (matching : FacetMatch left leftFace right rightFace) (x : Coordinates n) :
    right.facetMap rightFace (permuteSimplex matching.permutation x)=left.facetMap leftFace x := by
  rw [right.facetMap_barycentric,left.facetMap_barycentric]
  simp_rw [barycentric_permute,matching.vertices]
  exact Equiv.sum_comp matching.permutation (fun k => barycentric x k • left.facetVertex leftFace k)

def FacetMatch.symm {n : Nat} {left right : Cell (n+1)} {leftFace rightFace : Fin (n+2)}
    (matching : FacetMatch left leftFace right rightFace) : FacetMatch right rightFace left leftFace where
  permutation := matching.permutation.symm
  vertices k := by rw [matching.vertices,matching.permutation.apply_symm_apply]

def Cell.facetFlux {n : Nat} (_cell : Cell (n+1)) (q : Coordinates (n+1) → Coordinates (n+1))
    (face : Fin (n+2)) (x : Coordinates n) : ℝ :=
  facetNormal face (q (referenceFacet face x))

theorem Cell.facetFlux_physical {n : Nat} (cell : Cell (n+1)) (q : Coordinates (n+1) → Coordinates (n+1))
    (face : Fin (n+2)) (x : Coordinates n) :
    cell.facetFlux q face x=
      cell.conormal (facetNormal face) (cell.pushFlux q (cell.facetMap face x)) :=
  (cell.conormal_pairing q (facetNormal face) (referenceFacet face x)).symm

def Cell.facetIntegral {n : Nat} (cell : Cell (n+1)) (q : Coordinates (n+1) → Coordinates (n+1))
    (face : Fin (n+2)) (f : Coordinates (n+1) → ℝ) : ℝ :=
  ∫ x in reference n,f (cell.facetMap face x)*cell.facetFlux q face x

theorem Cell.facetIntegrand_continuous {n : Nat} (cell : Cell (n+1))
    {q : Coordinates (n+1) → Coordinates (n+1)} {f : Coordinates (n+1) → ℝ}
    (face : Fin (n+2)) (flux : Continuous q) (scalar : Continuous f) :
    Continuous (fun x => f (cell.facetMap face x)*cell.facetFlux q face x) :=
  (scalar.comp (cell.facetMap_continuous face)).mul
    ((facetNormal face).continuous.comp (flux.comp (referenceFacet_continuous face)))

/-- The full cell identity has exactly one canonical chart per actual facet.
The top charts of the coordinate FTC proof are combined by proved simplex
permutation invariance. -/
theorem Cell.canonical_green {n : Nat} (cell : Cell (n+1))
    {q : Coordinates (n+1) → Coordinates (n+1)} {f : Coordinates (n+1) → ℝ}
    (smooth : ContDiff ℝ 1 q) (scalar : ContDiff ℝ 1 f) :
    (∫ y in cell.domain,fderiv ℝ f y (cell.pushFlux q y)+cell.pushDivergence q y*f y)=
      ∑ face : Fin (n+2),cell.facetIntegral q face f := by
  rw [cell.piola_green smooth scalar,Finset.sum_sub_distrib]
  conv_rhs => rw [Fin.sum_univ_succ]
  have topIntegral (i : Fin (n+1)) := integral_topFace i (fun z => f (cell.map z)*q z i)
  simp_rw [topIntegral]
  have integrable (i : Fin (n+1)) : IntegrableOn
      (fun x => f (cell.map (topFace 0 x))*q (topFace 0 x) i) (reference n) :=
    continuous_integrable (((scalar.continuous.comp cell.homeomorph.continuous).comp
      (topFace_continuous 0)).mul ((continuous_apply i).comp (smooth.continuous.comp (topFace_continuous 0))))
  rw [← integral_finset_sum _ (fun i _ => integrable i)]
  have topEqual :
      (∫ x in reference n,∑ i : Fin (n+1),f (cell.map (topFace 0 x))*q (topFace 0 x) i)=
      cell.facetIntegral q 0 f := by
    unfold Cell.facetIntegral Cell.facetFlux Cell.facetMap
    simp only [referenceFacet,Fin.cases_zero,facetNormal,referenceTopNormal_apply]
    simp only [Finset.mul_sum]
  rw [topEqual]
  have bottomEqual (i : Fin (n+1)) : cell.facetIntegral q i.succ f=
      -(∫ x in reference n,f (cell.map (bottomFace i x))*q (bottomFace i x) i) := by
    unfold Cell.facetIntegral Cell.facetFlux Cell.facetMap
    simp only [referenceFacet,Fin.cases_succ,facetNormal,referenceBottomNormal_apply,mul_neg,integral_neg]
  simp_rw [bottomEqual]
  rw [Finset.sum_neg_distrib]
  ring

theorem FacetMatch.cancel {n : Nat} {left right : Cell (n+1)} {leftFace rightFace : Fin (n+2)}
    (matching : FacetMatch left leftFace right rightFace)
    (leftFlux rightFlux : Coordinates (n+1) → Coordinates (n+1))
    (f : Coordinates (n+1) → ℝ)
    (leftIntegrable : IntegrableOn
      (fun x => f (left.facetMap leftFace x)*left.facetFlux leftFlux leftFace x) (reference n))
    (rightIntegrable : IntegrableOn
      (fun x => f (right.facetMap rightFace (permuteSimplex matching.permutation x))*
        right.facetFlux rightFlux rightFace (permuteSimplex matching.permutation x)) (reference n))
    (traces : ∀ x,left.facetFlux leftFlux leftFace x+
      right.facetFlux rightFlux rightFace (permuteSimplex matching.permutation x)=0) :
    left.facetIntegral leftFlux leftFace f+right.facetIntegral rightFlux rightFace f=0 := by
  unfold Cell.facetIntegral
  rw [← integral_permuteSimplex matching.permutation
    (fun x => f (right.facetMap rightFace x)*right.facetFlux rightFlux rightFace x)]
  rw [← integral_add leftIntegrable rightIntegrable]
  have zero : (fun x => f (left.facetMap leftFace x)*left.facetFlux leftFlux leftFace x+
      f (right.facetMap rightFace (permuteSimplex matching.permutation x))*
        right.facetFlux rightFlux rightFace (permuteSimplex matching.permutation x))=(fun _ => (0 : ℝ)) := by
    funext x
    rw [matching.map_eq,← mul_add,traces,mul_zero]
  rw [zero,integral_zero]

theorem FacetMatch.cancel_continuous {n : Nat} {left right : Cell (n+1)} {leftFace rightFace : Fin (n+2)}
    (matching : FacetMatch left leftFace right rightFace)
    {leftFlux rightFlux : Coordinates (n+1) → Coordinates (n+1)} {f : Coordinates (n+1) → ℝ}
    (leftContinuous : Continuous leftFlux) (rightContinuous : Continuous rightFlux) (scalar : Continuous f)
    (traces : ∀ x,left.facetFlux leftFlux leftFace x+
      right.facetFlux rightFlux rightFace (permuteSimplex matching.permutation x)=0) :
    left.facetIntegral leftFlux leftFace f+right.facetIntegral rightFlux rightFace f=0 := by
  apply matching.cancel leftFlux rightFlux f
    (continuous_integrable (left.facetIntegrand_continuous leftFace leftContinuous scalar))
    (continuous_integrable ((right.facetIntegrand_continuous rightFace rightContinuous scalar).comp
      (permuteSimplex_continuous matching.permutation))) traces

#print axioms barycentric_reconstruct
#print axioms barycentric_simplexVertex
#print axioms affine_barycentric
#print axioms referenceFacet_continuous
#print axioms referenceFacet_affine
#print axioms Cell.facetMap_affine
#print axioms Cell.facetVertex_source
#print axioms Cell.facetMap_continuous
#print axioms Cell.facetMap_barycentric
#print axioms FacetMatch.map_eq
#print axioms FacetMatch.symm
#print axioms Cell.facetFlux_physical
#print axioms Cell.facetIntegrand_continuous
#print axioms Cell.canonical_green
#print axioms FacetMatch.cancel
#print axioms FacetMatch.cancel_continuous
end
end SciCert.FEM.SimplexIntegration
