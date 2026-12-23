import SciCert.FEM.CoerciveProblem

/-! Derived equilibrated-flux reliability for arbitrary real Hilbert trial
spaces. Both constitutive and equilibrium identities concern actual bounded
maps. The load is fixed independently of any submitted flux. -/
namespace SciCert.FEM.Variational
open scoped InnerProductSpace BigOperators
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- H contains weighted gradients/fluxes in one inner product: e.g.
sqrt(a)*grad(u) and q/sqrt(a), not raw gradient and physical flux. -/
structure Gradient (p : Problem V) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  map : V →L[ℝ] H
  constitutive : ∀ u v, p.form u v = ⟪map u,map v⟫_ℝ

def Gradient.fluxLoad {p : Problem V} (g : Gradient p H) (flux : H) : V →L[ℝ] ℝ :=
  (innerSL ℝ flux).comp g.map

def Gradient.defect {p : Problem V} (g : Gradient p H) (flux : H) : V →L[ℝ] ℝ :=
  p.load-g.fluxLoad flux

theorem Gradient.residual_pairing {p : Problem V} (g : Gradient p H) (flux : H) (candidate v : V) :
    p.residual candidate v = ⟪flux-g.map candidate,g.map v⟫_ℝ+g.defect flux v := by
  change p.load v-p.form candidate v =
    ⟪flux-g.map candidate,g.map v⟫_ℝ+(p.load v-⟪flux,g.map v⟫_ℝ)
  rw [inner_sub_left,g.constitutive]
  ring

theorem Gradient.energy_identity {p : Problem V} (g : Gradient p H) (defined : p.Defined)
    (candidate : V) :
    ‖g.map (p.value defined-candidate)‖^2 = p.residual candidate (p.value defined-candidate) := by
  rw [← real_inner_self_eq_norm_sq,← g.constitutive,p.residual_identity]

theorem Gradient.state_from_energy {p : Problem V} (g : Gradient p H) (stable : Stable p) (v : V) :
    ‖v‖ ≤ ‖g.map v‖/Real.sqrt stable.alpha := by
  have coercive := stable.coercive v
  rw [g.constitutive,real_inner_self_eq_norm_sq] at coercive
  have square : (Real.sqrt stable.alpha*‖v‖)^2 ≤ ‖g.map v‖^2 := by
    rw [mul_pow,Real.sq_sqrt stable.positive.le]
    exact coercive
  have first : Real.sqrt stable.alpha*‖v‖ ≤ ‖g.map v‖ :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp square
  exact (le_div_iff₀ (Real.sqrt_pos.mpr stable.positive)).mpr (by simpa [mul_comm] using first)

theorem Gradient.injective_of_coercive {p : Problem V} (g : Gradient p H) (stable : Stable p) :
    Function.Injective g.map := by
  intro u v same
  have bound := g.state_from_energy stable (u-v)
  rw [map_sub,same,sub_self,norm_zero,zero_div] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

/-- A non-equilibrated flux pays its full dual defect, scaled in the energy norm. -/
theorem Gradient.energy_error {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) :
    ‖g.map (p.value defined-candidate)‖ ≤
      ‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha := by
  let e := p.value defined-candidate
  have initial : ‖g.map e‖^2 ≤ ‖flux-g.map candidate‖*‖g.map e‖+‖g.defect flux‖*‖e‖ := by
    rw [g.energy_identity defined candidate,g.residual_pairing]
    exact add_le_add (real_inner_le_norm _ _) ((le_abs_self _).trans ((g.defect flux).le_opNorm e))
  have state := g.state_from_energy stable e
  have enlarged := initial.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left state (norm_nonneg (g.defect flux))) _)
  have product : ‖g.map e‖^2 ≤
      (‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha)*‖g.map e‖ := by
    calc
      ‖g.map e‖^2 ≤ ‖flux-g.map candidate‖*‖g.map e‖+
          ‖g.defect flux‖*(‖g.map e‖/Real.sqrt stable.alpha) := enlarged
      _ = _ := by ring
  by_cases zero : ‖g.map e‖=0
  · change ‖g.map e‖ ≤ _
    rw [zero]
    exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  · have positive := lt_of_le_of_ne (norm_nonneg (g.map e)) (Ne.symm zero)
    apply (mul_le_mul_iff_left₀ positive).mp
    nlinarith [product]

theorem Gradient.energy_error_of_bounds {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) (majorant defect : ℝ)
    (majorantBound : ‖flux-g.map candidate‖ ≤ majorant) (defectBound : ‖g.defect flux‖ ≤ defect) :
    ‖g.map (p.value defined-candidate)‖ ≤ majorant+defect/Real.sqrt stable.alpha :=
  (g.energy_error stable defined flux candidate).trans
    (add_le_add majorantBound (div_le_div_of_nonneg_right defectBound (Real.sqrt_nonneg _)))

theorem Gradient.state_error {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) :
    ‖p.value defined-candidate‖ ≤
      (‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha)/Real.sqrt stable.alpha :=
  (g.state_from_energy stable _).trans (div_le_div_of_nonneg_right
    (g.energy_error stable defined flux candidate) (Real.sqrt_nonneg _))

structure Equilibrated {p : Problem V} (g : Gradient p H) where
  flux : H
  equation : g.fluxLoad flux=p.load

/-- Equality on a declared dense test class lifts by continuity, not enumeration. -/
theorem Gradient.equilibrium_from_dense {p : Problem V} (g : Gradient p H) (flux : H)
    {D : Type*} (embed : D → V) (dense : DenseRange embed)
    (agreement : ∀ v, ⟪flux,g.map (embed v)⟫_ℝ=p.load (embed v)) : g.fluxLoad flux=p.load := by
  apply DFunLike.ext'
  exact dense.equalizer (g.fluxLoad flux).continuous p.load.continuous (funext agreement)

theorem Equilibrated.defect_zero {p : Problem V} {g : Gradient p H} (flux : Equilibrated g) :
    g.defect flux.flux=0 := by simp [Gradient.defect,flux.equation]

theorem Equilibrated.orthogonal {p : Problem V} {g : Gradient p H} (flux : Equilibrated g)
    (defined : p.Defined) (v : V) : ⟪flux.flux-g.map (p.value defined),g.map v⟫_ℝ=0 := by
  rw [inner_sub_left,← g.constitutive,p.value_spec defined v]
  change g.fluxLoad flux.flux v-p.load v=0
  rw [flux.equation,sub_self]

theorem Equilibrated.hypercircle {p : Problem V} {g : Gradient p H} (flux : Equilibrated g)
    (defined : p.Defined) (candidate : V) :
    ‖flux.flux-g.map candidate‖^2 = ‖g.map (p.value defined-candidate)‖^2+
      ‖flux.flux-g.map (p.value defined)‖^2 := by
  have split : flux.flux-g.map candidate =
      (flux.flux-g.map (p.value defined))+g.map (p.value defined-candidate) := by rw [map_sub]; abel
  rw [split,norm_add_sq_real,flux.orthogonal defined]
  ring

theorem Equilibrated.energy_error {p : Problem V} {g : Gradient p H} (flux : Equilibrated g)
    (stable : Stable p) (defined : p.Defined) (candidate : V) :
    ‖g.map (p.value defined-candidate)‖ ≤ ‖flux.flux-g.map candidate‖ := by
  have bound := g.energy_error stable defined flux.flux candidate
  simpa [flux.defect_zero] using bound

theorem Equilibrated.zero_majorant {p : Problem V} {g : Gradient p H} (flux : Equilibrated g)
    (stable : Stable p) (defined : p.Defined) (candidate : V) (zero : flux.flux=g.map candidate) :
    candidate=p.value defined := by
  have bound := g.state_error stable defined flux.flux candidate
  rw [flux.defect_zero,norm_zero,zero_div,add_zero,zero,sub_self,norm_zero,zero_div] at bound
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))).symm

/-- A decomposition must equal the actual defect functional, not a list of labels. -/
theorem Gradient.defect_budget {p : Problem V} (g : Gradient p H) (flux : H)
    {ι : Type*} [Fintype ι] (piece : ι → V →L[ℝ] ℝ) (amount : ι → ℝ)
    (identity : g.defect flux=∑ i,piece i) (bounds : ∀ i, ‖piece i‖ ≤ amount i) :
    ‖g.defect flux‖ ≤ ∑ i,amount i := by
  rw [identity]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => bounds i))

theorem Gradient.dual_output_error {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) (output : V →L[ℝ] ℝ) (dual : H)
    (representation : ∀ v,output v=⟪dual,g.map v⟫_ℝ) (reported evaluation : ℝ)
    (evaluationBound : |output candidate-reported| ≤ evaluation) :
    |output (p.value defined)-reported| ≤ ‖dual‖*
      (‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha)+evaluation := by
  have first : |output (p.value defined)-output candidate| ≤ ‖dual‖*
      (‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha) := by
    rw [← map_sub,representation]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (g.energy_error stable defined flux candidate) (norm_nonneg _))
  have sum := abs_add_le (output (p.value defined)-output candidate) (output candidate-reported)
  have same : output (p.value defined)-reported =
      (output (p.value defined)-output candidate)+(output candidate-reported) := by ring
  rw [same]
  exact sum.trans (add_le_add first evaluationBound)

#print axioms Gradient.residual_pairing
#print axioms Gradient.energy_identity
#print axioms Gradient.state_from_energy
#print axioms Gradient.injective_of_coercive
#print axioms Gradient.energy_error
#print axioms Gradient.energy_error_of_bounds
#print axioms Gradient.state_error
#print axioms Gradient.equilibrium_from_dense
#print axioms Equilibrated.defect_zero
#print axioms Equilibrated.orthogonal
#print axioms Equilibrated.hypercircle
#print axioms Equilibrated.energy_error
#print axioms Equilibrated.zero_majorant
#print axioms Gradient.defect_budget
#print axioms Gradient.dual_output_error
end
end SciCert.FEM.Variational
