import SciCert.FEM.CartesianBridge
import SciCert.FEM.E2ETwoCellBalance
import SciCert.FEM.HDiv

/-! The mixed unit-square variational problem. Tests vanish on the left and
bottom sides. The top and right sides carry the natural homogeneous Neumann
condition. The trial space is the restricted Lebesgue graph closure. -/
namespace SciCert.FEM.MixedSquareProblem

open MeasureTheory Set
open scoped ContDiff InnerProductSpace
open SciCert.FEM.SimplexIntegration
open SciCert.FEM.E2ETwoCellBalance (square ZeroDirichletTrace)
open SciCert.FEM.AnisotropicSource (Packet)

noncomputable section

abbrev Point := Coordinates 2
abbrev Vector := DirichletGraph.Vector 1

def measure : Measure Point := volume.restrict square
abbrev Values := Lp ℝ 2 measure
abbrev Gradients := Lp Vector 2 measure
abbrev Pair := WithLp 2 (Values × Gradients)

private theorem compact_square : IsCompact square := isCompact_Icc

instance : IsFiniteMeasure measure := ⟨by
  rw [measure, Measure.restrict_apply_univ]
  exact compact_square.measure_lt_top⟩

theorem continuous_memLp {E : Type*} [NormedAddCommGroup E] {f : Point → E}
    (continuous : Continuous f) : MemLp f 2 measure := by
  have squareMeasurable : MeasurableSet square := compact_square.measurableSet
  obtain ⟨bound, majorant⟩ := (compact_square.image continuous).isBounded.exists_norm_le
  have bounded : ∀ᵐ x ∂measure, ‖f x‖ ≤ bound := by
    filter_upwards [ae_restrict_mem squareMeasurable] with x inside
    exact majorant (f x) ⟨x,inside,rfl⟩
  exact (memLp_top_of_bound (μ := measure)
    continuous.aestronglyMeasurable.restrict bound bounded).mono_exponent le_top

def smoothGradient (f : Point → ℝ) (x : Point) : Vector :=
  CartesianBridge.toVector 1 (cartesianGradient f x)

private theorem cartesianGradient_continuous {f : Point → ℝ} (smooth : ContDiff ℝ 1 f) :
    Continuous (cartesianGradient f) := by
  apply continuous_pi
  intro i
  exact (smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

theorem smoothGradient_continuous {f : Point → ℝ} (smooth : ContDiff ℝ 1 f) :
    Continuous (smoothGradient f) :=
  (CartesianBridge.toVector 1).continuous.comp (cartesianGradient_continuous smooth)

private theorem smoothGradient_zero (x : Point) : smoothGradient 0 x = 0 := by
  ext i
  simp [smoothGradient, CartesianBridge.toVector_apply, cartesianGradient, coordinateDerivative]

private theorem smoothGradient_add {f g : Point → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : Point) :
    smoothGradient (f+g) x = smoothGradient f x + smoothGradient g x := by
  ext i
  simp [smoothGradient, CartesianBridge.toVector_apply, cartesianGradient, coordinateDerivative,
    fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

private theorem smoothGradient_smul {f : Point → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (x : Point) :
    smoothGradient (c • f) x = c • smoothGradient f x := by
  ext i
  simp [smoothGradient, CartesianBridge.toVector_apply, cartesianGradient, coordinateDerivative,
    fderiv_const_smul (hf.differentiable (by simp) x) c]

def valueProjection : Pair →L[ℝ] Values :=
  (ContinuousLinearMap.fst ℝ Values Gradients).comp
    (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ) (α := Values) (β := Gradients)).toContinuousLinearMap

def gradientProjection : Pair →L[ℝ] Gradients :=
  (ContinuousLinearMap.snd ℝ Values Gradients).comp
    (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ) (α := Values) (β := Gradients)).toContinuousLinearMap

def raw : Submodule ℝ Pair where
  carrier := {z | ∃ f : Point → ℝ, ContDiff ℝ 1 f ∧ ZeroDirichletTrace f ∧
    (↑(valueProjection z) : Point → ℝ) =ᵐ[measure] f ∧
    (↑(gradientProjection z) : Point → Vector) =ᵐ[measure] smoothGradient f}
  zero_mem' := by
    refine ⟨0,contDiff_const,(fun _ _ => ⟨rfl,rfl⟩),?_,?_⟩
    · simpa only [map_zero] using (Lp.coeFn_zero ℝ 2 measure)
    · filter_upwards [Lp.coeFn_zero Vector 2 measure] with x zero
      simpa only [map_zero,zero,smoothGradient_zero,Pi.zero_apply]
  add_mem' := by
    rintro u v ⟨f,hf,ft,fv,fg⟩ ⟨g,hg,gt,gv,gg⟩
    refine ⟨f+g,hf.add hg,?_,?_,?_⟩
    · intro t inside
      obtain ⟨fl,fb⟩ := ft t inside
      obtain ⟨gl,gb⟩ := gt t inside
      simp [Pi.add_apply,fl,fb,gl,gb]
    · filter_upwards [fv,gv,Lp.coeFn_add (valueProjection u) (valueProjection v)] with x fu gu sum
      simpa only [map_add,sum,fu,gu,Pi.add_apply]
    · filter_upwards [fg,gg,Lp.coeFn_add (gradientProjection u) (gradientProjection v)] with x fu gu sum
      simpa only [map_add,sum,fu,gu,smoothGradient_add hf hg,Pi.add_apply]
  smul_mem' := by
    rintro c u ⟨f,hf,trace,fv,fg⟩
    refine ⟨c • f,hf.const_smul c,?_,?_,?_⟩
    · intro t inside
      obtain ⟨left,bottom⟩ := trace t inside
      simp [Pi.smul_apply,left,bottom]
    · filter_upwards [fv,Lp.coeFn_smul c (valueProjection u)] with x same scalar
      simpa only [map_smul,scalar,same,Pi.smul_apply]
    · filter_upwards [fg,Lp.coeFn_smul c (gradientProjection u)] with x same scalar
      simpa only [map_smul,scalar,same,smoothGradient_smul hf,Pi.smul_apply]

abbrev Space := ↥raw.topologicalClosure

def values : Space →L[ℝ] Values := valueProjection.comp raw.topologicalClosure.subtypeL
def gradients : Space →L[ℝ] Gradients := gradientProjection.comp raw.topologicalClosure.subtypeL

def embedRaw : raw → Space := Set.inclusion raw.le_topologicalClosure

theorem embedRaw_dense : DenseRange embedRaw :=
  (denseRange_inclusion_iff raw.le_topologicalClosure).mpr subset_rfl

def ofSmooth (f : Point → ℝ) (smooth : ContDiff ℝ 1 f) (trace : ZeroDirichletTrace f) : raw :=
  let u := continuous_memLp smooth.continuous
  let g := continuous_memLp (smoothGradient_continuous smooth)
  ⟨WithLp.toLp 2 (u.toLp f,g.toLp (smoothGradient f)),
    f,smooth,trace,u.coeFn_toLp,g.coeFn_toLp⟩

theorem mem_raw_of_converging_fields {f : ℕ → Point → ℝ} {u : Values} {g : Gradients}
    (smooth : ∀ n, ContDiff ℝ 1 (f n)) (trace : ∀ n, ZeroDirichletTrace (f n))
    (values_limit : Filter.Tendsto
      (fun n => (continuous_memLp (smooth n).continuous).toLp (f n)) Filter.atTop (nhds u))
    (gradients_limit : Filter.Tendsto
      (fun n => (continuous_memLp (smoothGradient_continuous (smooth n))).toLp (smoothGradient (f n)))
      Filter.atTop (nhds g)) :
    WithLp.toLp 2 (u,g) ∈ raw.topologicalClosure := by
  have paired := values_limit.prodMk_nhds gradients_limit
  have converges :=
    ((WithLp.prod_continuous_toLp 2 Values Gradients).tendsto (u,g)).comp paired
  exact mem_closure_of_tendsto converges
    (Filter.Eventually.of_forall (fun n => (ofSmooth (f n) (smooth n) (trace n)).property))

private def transverse : Set (Coordinates 1) := Icc 0 1

private theorem chart_preimage :
    CartesianBridge.chart 1 ⁻¹' square = (Icc (0 : ℝ) 1) ×ˢ transverse := by
  ext p
  change (0 ≤ CartesianBridge.chart 1 p ∧ CartesianBridge.chart 1 p ≤ 1) ↔
    (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1)
  constructor
  · rintro ⟨lower,upper⟩
    exact ⟨⟨lower 0,upper 0⟩,fun j => lower j.succ,fun j => upper j.succ⟩
  · rintro ⟨⟨firstLow,firstHigh⟩,remainingLow,remainingHigh⟩
    exact ⟨Fin.cases firstLow remainingLow,Fin.cases firstHigh remainingHigh⟩

private theorem restricted_chart :
    MeasurePreserving (CartesianBridge.chart 1)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict transverse)) measure := by
  have preserved := (CartesianBridge.chart_preserves 1).restrict_preimage compact_square.measurableSet
  rw [chart_preimage] at preserved
  rw [Measure.prod_restrict] <;> exact preserved

private theorem slice_derivative {f : Point → ℝ} (smooth : ContDiff ℝ 1 f)
    (e : Coordinates 1) (t : ℝ) :
    HasDerivAt (fun s => f (CartesianBridge.chart 1 (s,e)))
      (cartesianGradient f (CartesianBridge.chart 1 (t,e)) 0) t := by
  have line : HasDerivAt (fun s : ℝ => (s,e)) ((1 : ℝ),(0 : Coordinates 1)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t e)
  have path := (CartesianBridge.chart 1).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t line
  have direction : CartesianBridge.chart 1 (1,0) = Pi.single (0 : Fin 2) (1 : ℝ) := by
    apply (CartesianBridge.chart 1).symm.injective
    rw [(CartesianBridge.chart 1).symm_apply_apply, CartesianBridge.inverse_direction] <;> rfl
  have derivative :=
    (smooth.differentiable (by simp) (CartesianBridge.chart 1 (t,e))).hasFDerivAt.comp_hasDerivAt t path
  change HasDerivAt (fun s => f (CartesianBridge.chart 1 (s,e)))
    (fderiv ℝ f (CartesianBridge.chart 1 (t,e)) (CartesianBridge.chart 1 (1,0))) t at derivative
  rw [direction] at derivative
  exact derivative

theorem squared_poincare {f : Point → ℝ} (smooth : ContDiff ℝ 1 f)
    (trace : ZeroDirichletTrace f) :
    (∫ x, (f x)^2 ∂measure) ≤ ∫ x, ∑ i : Fin 2, (cartesianGradient f x i)^2 ∂measure := by
  let u : DirichletGraph.Point 1 → ℝ := fun p => f (CartesianBridge.chart 1 p)
  let dx : Point → ℝ := fun x => cartesianGradient f x 0
  let du : DirichletGraph.Point 1 → ℝ := fun p => dx (CartesianBridge.chart 1 p)
  have hdx : Continuous dx := (continuous_apply 0).comp (cartesianGradient_continuous smooth)
  have left : ∀ᵐ e ∂(volume.restrict transverse), u (0,e) = 0 := by
    filter_upwards [ae_restrict_mem (show MeasurableSet transverse from measurableSet_Icc)] with e inside
    have edge : CartesianBridge.chart 1 (0,e) = ![0,e 0] := by
      funext k
      fin_cases k <;> rfl
    dsimp [u]
    rw [edge]
    exact (trace (e 0) ⟨inside.1 0,inside.2 0⟩).1
  have uint : Integrable (fun x => (f x)^2) measure :=
    (smooth.continuous.pow 2).continuousOn.integrableOn_compact compact_square
  have dxint : Integrable (fun x => (dx x)^2) measure :=
    (hdx.pow 2).continuousOn.integrableOn_compact compact_square
  have embedding := (CartesianBridge.chart 1).toHomeomorph.measurableEmbedding
  have uint' := restricted_chart.integrable_comp_of_integrable uint
  have dxint' := restricted_chart.integrable_comp_of_integrable dxint
  have bound := SlabPoincare.product_restricted (f := u) (derivative := du)
    (volume.restrict transverse) (by norm_num : (0 : ℝ) ≤ 1)
    (fun e t => slice_derivative smooth e t)
    (fun e => hdx.comp ((CartesianBridge.chart 1).continuous.comp (continuous_id.prodMk continuous_const)))
    left uint' dxint'
  change (∫ p, (f (CartesianBridge.chart 1 p))^2
      ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict transverse)) ≤
      (1-0 : ℝ)^2*(∫ p, (dx (CartesianBridge.chart 1 p))^2
      ∂(volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict transverse)) at bound
  rw [restricted_chart.integral_comp embedding (fun x => (f x)^2),
    restricted_chart.integral_comp embedding (fun x => (dx x)^2)] at bound
  have summed : Continuous (fun x : Point => ∑ i : Fin 2, (cartesianGradient f x i)^2) :=
    continuous_finset_sum _ fun i _ => ((continuous_apply i).comp (cartesianGradient_continuous smooth)).pow 2
  have firstCoordinateBound : (∫ x, (f x)^2 ∂measure) ≤ ∫ x, (dx x)^2 ∂measure := by
    simpa only [sub_zero, one_pow, one_mul] using bound
  apply firstCoordinateBound.trans
  apply integral_mono dxint (summed.continuousOn.integrableOn_compact compact_square)
  intro x
  exact Finset.single_le_sum (fun i _ => sq_nonneg (cartesianGradient f x i)) (Finset.mem_univ 0)

private theorem raw_poincare (z : raw) : ‖valueProjection z‖ ≤ ‖gradientProjection z‖ := by
  obtain ⟨f,smooth,trace,va,ga⟩ := z.property
  have valueNorm : ‖valueProjection z‖^2 = ∫ x, (f x)^2 ∂measure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [va] with x agrees
    simp [agrees,RCLike.inner_apply,pow_two]
  have gradientNorm : ‖gradientProjection z‖^2 = ∫ x, ∑ i : Fin 2, (cartesianGradient f x i)^2 ∂measure := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ga] with x agrees
    rw [agrees,real_inner_self_eq_norm_sq]
    exact CartesianBridge.toVector_norm_sq 1 _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [valueNorm,gradientNorm]
  exact squared_poincare smooth trace

theorem poincare (z : Space) : ‖values z‖ ≤ ‖gradients z‖ := by
  have closed : IsClosed {p : Pair | ‖valueProjection p‖ ≤ ‖gradientProjection p‖} :=
    isClosed_le valueProjection.continuous.norm gradientProjection.continuous.norm
  have includes : (raw : Set Pair) ⊆ {p : Pair | ‖valueProjection p‖ ≤ ‖gradientProjection p‖} :=
    fun p hp => raw_poincare ⟨p,hp⟩
  exact closure_minimal includes closed z.property

def problem (source : Values) : Variational.Problem Space where
  form := DirichletGraph.innerForm gradients
  load := (innerSL ℝ source).comp values

def gradient (source : Values) : Variational.Gradient (problem source) Gradients where
  map := gradients
  constitutive := DirichletGraph.innerForm_apply gradients

def stable (source : Values) : Variational.Stable (problem source) where
  alpha := 1/2
  positive := by norm_num
  coercive z := by
    change (1/2 : ℝ)*‖z‖^2 ≤ ⟪gradients z,gradients z⟫_ℝ
    have graphNorm : ‖z‖^2 = ‖values z‖^2 + ‖gradients z‖^2 :=
      WithLp.prod_norm_sq_eq_of_L2 (z : Pair)
    have valueBound := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (poincare z)
    rw [graphNorm,real_inner_self_eq_norm_sq]
    linarith

theorem weak_solution_exists (source : Values) : (problem source).Defined :=
  (stable source).defined

private theorem load_memLp (packet : Packet) : MemLp (E2ETwoCellBalance.volumeLoad packet) 2 measure :=
  (E2ETwoCellBalance.mesh.field_memLp _ (fun _ => continuous_const) 2).mono_measure Measure.restrict_le_self

private theorem flux_memLp (packet : Packet) :
    MemLp (fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.assembledFlux packet x)) 2 measure :=
  ((E2ETwoCellBalance.mesh.field_memLp
    (rationalRT0Family (E2ETwoCellBalance.physicalOffset packet) (E2ETwoCellBalance.drift packet))
    (fun _ => (rt0Flux_c1 _ _).continuous) 2).mono_measure
      (show measure ≤ volume from Measure.restrict_le_self)).continuousLinearMap_comp
        (CartesianBridge.toVector 1).toContinuousLinearMap

def source (packet : Packet) : Values :=
  (load_memLp packet).toLp (E2ETwoCellBalance.volumeLoad packet)

def flux (packet : Packet) : Gradients :=
  (flux_memLp packet).toLp (fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.assembledFlux packet x))

theorem flux_ae (packet : Packet) : (flux packet : Point → Vector) =ᵐ[measure]
    fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.assembledFlux packet x) :=
  (flux_memLp packet).coeFn_toLp

private theorem derivative_pairing (f : Point → ℝ) (x q : Point) :
    fderiv ℝ f x q = ⟪CartesianBridge.toVector 1 q,smoothGradient f x⟫_ℝ := by
  rw [linear_apply_sum]
  simp only [PiLp.inner_apply, CartesianBridge.toVector_apply, smoothGradient, cartesianGradient,
    coordinateDerivative, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem raw_equilibrium (packet : Packet) (checked : E2ETwoCellBalance.Conditions packet)
    (z : raw) :
    ⟪flux packet,gradients (embedRaw z)⟫_ℝ = (problem (source packet)).load (embedRaw z) := by
  obtain ⟨f,smooth,trace,vAgrees,gAgrees⟩ := z.property
  let g := gradients (embedRaw z)
  let v := values (embedRaw z)
  let q := E2ETwoCellBalance.assembledFlux packet
  let b := E2ETwoCellBalance.volumeLoad packet
  have balance := E2ETwoCellBalance.mixed_balance packet checked f smooth trace
  have loadAgrees : (source packet : Point → ℝ) =ᵐ[measure] b := (load_memLp packet).coeFn_toLp
  have derivativeAgrees : (g : Point → Vector) =ᵐ[measure] smoothGradient f := gAgrees
  have valueAgrees : (v : Point → ℝ) =ᵐ[measure] f := vAgrees
  have agrees :
      (fun x : Point => ⟪(flux packet : Point → Vector) x,g x⟫_ℝ - ⟪(source packet : Point → ℝ) x,v x⟫_ℝ)
      =ᵐ[measure] (fun x => fderiv ℝ f x (q x)-b x*f x) := by
    filter_upwards [flux_ae packet,loadAgrees,derivativeAgrees,valueAgrees] with x qx bx gx vx
    rw [qx,bx,gx,vx,derivative_pairing]
    simp [q,RCLike.inner_apply,mul_comm]
  have zero := (integral_congr_ae agrees).trans balance
  rw [integral_sub (L2.integrable_inner (flux packet) g) (L2.integrable_inner (source packet) v)] at zero
  change ⟪flux packet,g⟫_ℝ-⟪source packet,v⟫_ℝ = 0 at zero
  exact sub_eq_zero.mp zero

/-- The real packet flux represents the independently decoded volume load
on the entire completed mixed test space. -/
def equilibrated (packet : Packet) (checked : E2ETwoCellBalance.Conditions packet) :
    Variational.Equilibrated (gradient (source packet)) where
  flux := flux packet
  equation := (gradient (source packet)).equilibrium_from_dense (flux packet) embedRaw embedRaw_dense
    (raw_equilibrium packet checked)

theorem packet_equilibrium (packet : Packet) (checked : E2ETwoCellBalance.Conditions packet) :
    (gradient (source packet)).fluxLoad (flux packet) = (problem (source packet)).load :=
  (equilibrated packet checked).equation

/-- Continuum energy reliability once a conforming trial is embedded. Both
the physical source and equilibrated flux come from the original packet. -/
theorem packet_energy_error (packet : Packet) (checked : E2ETwoCellBalance.Conditions packet)
    (candidate : Space) :
    ‖gradients ((problem (source packet)).value (weak_solution_exists (source packet))-candidate)‖ ≤
      ‖flux packet-gradients candidate‖ :=
  (equilibrated packet checked).energy_error (stable (source packet)) (weak_solution_exists (source packet))
    candidate

#print axioms embedRaw_dense
#print axioms squared_poincare
#print axioms poincare
#print axioms weak_solution_exists
#print axioms packet_equilibrium
#print axioms packet_energy_error

end
end SciCert.FEM.MixedSquareProblem
