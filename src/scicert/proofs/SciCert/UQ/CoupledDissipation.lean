import SciCert.UQ.CoupledFlowCalculus

/-! A signed diagonal row bound controls Euler errors on a dissipative step
of any length, measured in the original state scales. -/
namespace SciCert.UQ.CoupledFlowCalculus

open scoped BigOperators

/-- A continuous velocity cannot be negative at a maximum attained after the
initial time: integrating it on a sufficiently short left interval would give
a strictly negative increment to the maximum. -/
theorem velocity_at_max {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (cont : ContinuousOn g (Set.Icc 0 t))
    (increment : ∀ a ∈ Set.Icc 0 t, f t - f a = ∫ v in a..t, g v)
    (maximum : ∀ a ∈ Set.Icc 0 t, f a ≤ f t) : 0 ≤ g t := by
  apply le_of_not_gt
  intro negative
  obtain ⟨ρ,hρ,close⟩ := Metric.continuousWithinAt_iff.mp (cont t ⟨ht.le,le_rfl⟩)
    (-(g t)/2) (by linarith)
  let a := max 0 (t-ρ/2)
  have a0 : 0 ≤ a := le_max_left _ _
  have at' : a < t := max_lt ht (by linarith)
  have near : t-ρ/2 ≤ a := le_max_right _ _
  have sub : Set.Icc a t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left a0
  have upper (v : ℝ) (hv : v ∈ Set.Icc a t) : g v ≤ g t/2 := by
    have dist : dist v t < ρ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)]
      linarith [hv.1]
    have diff := close (sub hv) dist
    rw [Real.dist_eq] at diff
    linarith [(le_abs_self (g v-g t)).trans_lt diff]
  have bound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) at'.le
    ((cont.mono sub).intervalIntegrable_of_Icc at'.le) (g := fun _ => g t/2)
    intervalIntegrable_const upper
  rw [intervalIntegral.integral_const,smul_eq_mul,← increment a ⟨a0,at'.le⟩] at bound
  have drop := mul_neg_of_pos_of_neg (sub_pos.mpr at') (show g t/2 < 0 by linarith)
  linarith [maximum a ⟨a0,at'.le⟩]

/-- The diagonal has a known sign relative to the maximizing component; only
the couplings to the other states require their absolute magnitudes. -/
theorem row_at_max {m : Nat} (a v scale : Fin m → ℝ) (i : Fin m) (σ M δ : ℝ)
    (unit : |σ| = 1) (nonnegative : 0 ≤ M)
    (row : a i*scale i + (∑ j ∈ Finset.univ.erase i, |a j| * scale j) ≤ -δ*scale i)
    (active : σ*v i = scale i*M) (bound : ∀ j, |v j| ≤ scale j*M) :
    σ*(∑ j, a j*v j) ≤ (-δ*scale i)*M := by
  classical
  have off (j : Fin m) : σ*(a j*v j) ≤ (|a j| * scale j)*M := calc
    _ ≤ |σ*(a j*v j)| := le_abs_self _
    _ = |a j| * |v j| := by rw [abs_mul,unit,one_mul,abs_mul]
    _ ≤ |a j| * (scale j*M) := mul_le_mul_of_nonneg_left (bound j) (abs_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
  have diag : σ*(a i*v i) = a i*(scale i*M) := by rw [← active]; ring
  calc
    σ*(∑ j, a j*v j) = ∑ j, σ*(a j*v j) := Finset.mul_sum _ _ _
    _ = σ*(a i*v i) + ∑ j ∈ Finset.univ.erase i, σ*(a j*v j) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    _ ≤ a i*(scale i*M) + ∑ j ∈ Finset.univ.erase i, (|a j| * scale j)*M := by
      rw [diag]
      exact add_le_add_left (Finset.sum_le_sum fun j _ => off j) _
    _ = (a i*scale i + ∑ j ∈ Finset.univ.erase i, |a j| * scale j)*M := by
      rw [← Finset.sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right row nonnegative

private theorem signed_euler_increment (x F : ℝ → ℝ) (U D σ r a t : ℝ)
    (ht : t ∈ Set.Icc 0 r) (ha : a ∈ Set.Icc 0 t) (cont : ContinuousOn F (Set.Icc 0 r))
    (ode : ∀ v ∈ Set.Icc 0 r, x v = x 0 + ∫ s in (0:ℝ)..v, F s) :
    σ*(x t-(U+t*D))-σ*(x a-(U+a*D)) = ∫ s in a..t, σ*(F s-D) := by
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 r := Set.Icc_subset_Icc_right ht.2
  have full : IntervalIntegrable F MeasureTheory.volume 0 t := (cont.mono sub).intervalIntegrable_of_Icc ht.1
  have prefixIntegral : IntervalIntegrable F MeasureTheory.volume 0 a :=
    ((cont.mono sub).mono (Set.Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
  have ending : IntervalIntegrable F MeasureTheory.volume a t :=
    ((cont.mono sub).mono (Set.Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ending intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,← intervalIntegral.integral_interval_sub_left full prefixIntegral,
    ode t ht,ode a (sub ha)]
  ring

private theorem euler_velocity {m : Nat} (a x U D : Fin m → ℝ) (b d t : ℝ)
    (slope : d = (∑ k, a k*U k)+b) :
    ((∑ k, a k*x k)+b)-d = (∑ k, a k*(x k-(U k+t*D k))) + t*(∑ k, a k*D k) := by
  rw [slope]
  simp only [Finset.mul_sum,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have eq : (∑ k, a k*(t*D k)) = ∑ k, t*(a k*D k) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]; ring

/-- The registered weighted diagonal damping `δ` offsets the Euler defect.
If the scaled error exceeds both its initial bound and `r*K/δ`, the signed
velocity at a largest scaled error is strictly negative, contradicting the
original integral equation at that maximum. -/
theorem dissipative_step_bound {m : Nat} (A : Fin m → Fin m → ℝ) (b U D scale : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (r e δ K : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (hδ : 0 < δ) (hK : 0 ≤ K)
    (scale_pos : ∀ i, 0 < scale i)
    (row : ∀ i, A i i*scale i + (∑ j ∈ Finset.univ.erase i, |A i j| * scale j) ≤ -δ*scale i)
    (slope : ∀ i, D i = (∑ j, A i j*U j) + b i)
    (defect : ∀ i, |∑ j, A i j*D j| ≤ scale i*K)
    (start : ∀ i, |X 0 i-U i| ≤ scale i*e)
    (cont : ∀ i, ContinuousOn (fun t => X t i) (Set.Icc 0 r))
    (ode : ∀ i t, t ∈ Set.Icc 0 r →
      X t i = X 0 i + ∫ u in (0:ℝ)..t, (∑ j, A i j*X u j) + b i)
    (i : Fin m) (u : ℝ) (hu : u ∈ Set.Icc 0 r) :
    |X u i-(U i+u*D i)| ≤ scale i * max e (r*K/δ) := by
  classical
  let V := fun (j : Fin m) (t : ℝ) => X t j-(U j+t*D j)
  let E := fun (j : Fin m) (t : ℝ) => |V j t|/scale j
  have continuousE (j : Fin m) : ContinuousOn (E j) (Set.Icc 0 r) :=
    (((cont j).sub (continuous_const.add (continuous_id.mul continuous_const)).continuousOn).abs).div_const _
  choose time member localMax using fun j => isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hr) (continuousE j)
  obtain ⟨j,_,largest⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun k => E k (time k)) ⟨i,Finset.mem_univ _⟩
  let t := time j
  let M := E j t
  have ht : t ∈ Set.Icc 0 r := member j
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (scale_pos j).le
  have atMost (k : Fin m) (v : ℝ) (hv : v ∈ Set.Icc 0 r) : |V k v| ≤ scale k*M := by
    have upper : E k v ≤ M := (isMaxOn_iff.mp (localMax k) v hv).trans (largest k (Finset.mem_univ k))
    simpa only [mul_comm M] using (div_le_iff₀ (scale_pos k)).mp upper
  have reached : |V j t| = scale j*M := by
    change |V j t| = scale j*(|V j t|/scale j)
    rw [mul_comm (scale j),div_mul_cancel₀ _ (scale_pos j).ne']
  suffices enough : M ≤ max e (r*K/δ) from
    (atMost i u hu).trans (mul_le_mul_of_nonneg_left enough (scale_pos i).le)
  apply le_of_not_gt
  intro exceeds
  have aboveStart := (le_max_left e (r*K/δ)).trans_lt exceeds
  have aboveDefect := (div_lt_iff₀ hδ).mp ((le_max_right e (r*K/δ)).trans_lt exceeds)
  have tpos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro zero
    have initial : E j 0 ≤ e := by
      apply (div_le_iff₀ (scale_pos j)).mpr
      simpa only [V,zero_mul,add_zero,mul_comm e] using start j
    exact aboveStart.not_ge (show M ≤ e by change E j t ≤ e; rw [← zero]; exact initial))
  let σ : ℝ := if 0 ≤ V j t then 1 else -1
  have unit : |σ| = 1 := by by_cases h : 0 ≤ V j t <;> simp [σ,h]
  have active : σ*V j t = scale j*M := by
    rw [← reached]
    by_cases h : 0 ≤ V j t
    · simp [σ,h,abs_of_nonneg h]
    · simp [σ,h,abs_of_neg (lt_of_not_ge h)]
  let F := fun v : ℝ => (∑ k, A j k*X v k) + b j
  have cF : ContinuousOn F (Set.Icc 0 r) := by
    apply ContinuousOn.add _ continuousOn_const
    exact continuousOn_finset_sum _ fun k _ => continuousOn_const.mul (cont k)
  have sub : Set.Icc 0 t ⊆ Set.Icc 0 r := Set.Icc_subset_Icc_right ht.2
  have maximum (a : ℝ) (ha : a ∈ Set.Icc 0 t) : σ*V j a ≤ σ*V j t := calc
    _ ≤ |σ*V j a| := le_abs_self _
    _ = |V j a| := by rw [abs_mul,unit,one_mul]
    _ ≤ scale j*M := atMost j a (sub ha)
    _ = _ := active.symm
  have increment (a : ℝ) (ha : a ∈ Set.Icc 0 t) :
      σ*V j t-σ*V j a = ∫ v in a..t, σ*(F v-D j) :=
    signed_euler_increment (fun v => X v j) F (U j) (D j) σ r a t ht ha cF (ode j)
  have velocity : 0 ≤ σ*(F t-D j) :=
    velocity_at_max (f := fun v => σ*V j v) (g := fun v => σ*(F v-D j)) tpos
      (continuousOn_const.mul ((cF.mono sub).sub continuousOn_const)) increment maximum
  have decompose : F t-D j = (∑ k, A j k*V k t) + t*(∑ k, A j k*D k) :=
    euler_velocity (A j) (X t) U D (b j) (D j) t (slope j)
  have diagonal := row_at_max (A j) (fun k => V k t) scale j σ M δ unit hM (row j) active (fun k => atMost k t ht)
  have residual : σ*(t*(∑ k, A j k*D k)) ≤ r*(scale j*K) := calc
    _ ≤ |σ*(t*(∑ k, A j k*D k))| := le_abs_self _
    _ = t*|∑ k, A j k*D k| := by rw [abs_mul,unit,one_mul,abs_mul,abs_of_nonneg ht.1]
    _ ≤ t*(scale j*K) := mul_le_mul_of_nonneg_left (defect j) ht.1
    _ ≤ _ := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (scale_pos j).le hK)
  rw [decompose,mul_add] at velocity
  have inward := mul_pos (scale_pos j) (sub_pos.mpr aboveDefect)
  nlinarith only [velocity,diagonal,residual,inward]

/-- With nonpositive signed row sums the only increase in the scaled Euler
error comes from the integrated local defect. This also covers a zero margin
and arbitrary elapsed step length. -/
theorem nonexpansive_step_bound {m : Nat} (A : Fin m → Fin m → ℝ) (b U D scale : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (r e K : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (hK : 0 ≤ K)
    (scale_pos : ∀ i, 0 < scale i)
    (row : ∀ i, A i i*scale i + (∑ j ∈ Finset.univ.erase i, |A i j| * scale j) ≤ 0)
    (slope : ∀ i, D i = (∑ j, A i j*U j) + b i)
    (defect : ∀ i, |∑ j, A i j*D j| ≤ scale i*K)
    (start : ∀ i, |X 0 i-U i| ≤ scale i*e)
    (cont : ∀ i, ContinuousOn (fun t => X t i) (Set.Icc 0 r))
    (ode : ∀ i t, t ∈ Set.Icc 0 r →
      X t i = X 0 i + ∫ u in (0:ℝ)..t, (∑ j, A i j*X u j) + b i)
    (i : Fin m) (u : ℝ) (hu : u ∈ Set.Icc 0 r) :
    |X u i-(U i+u*D i)| ≤ scale i*(e+r^2*K/2) := by
  classical
  let V := fun (k : Fin m) (v : ℝ) => X v k-(U k+v*D k)
  let E := fun (k : Fin m) (v : ℝ) => |V k v|/scale k
  have cE (k : Fin m) : ContinuousOn (E k) (Set.Icc 0 r) :=
    (((cont k).sub (continuous_const.add (continuous_id.mul continuous_const)).continuousOn).abs).div_const _
  have scaled (k : Fin m) (v : ℝ) : scale k*E k v = |V k v| := by
    change scale k*(|V k v|/scale k) = |V k v|
    rw [mul_comm (scale k),div_mul_cancel₀ _ (scale_pos k).ne']
  let tolerances := {ε : ℝ | E i u ≤ e + (u^2*K/2+ε*u)}
  have closed : IsClosed tolerances := isClosed_le continuous_const (by fun_prop)
  have positive : Set.Ioi (0:ℝ) ⊆ tolerances := by
    intro ε hε
    change 0 < ε at hε
    let B := fun v : ℝ => v^2*K/2+ε*v
    have cB : Continuous B := by dsimp only [B]; fun_prop
    choose time member localMax using fun k => isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hr) ((cE k).sub cB.continuousOn)
    obtain ⟨j,_,largest⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun k => E k (time k)-B (time k)) ⟨i,Finset.mem_univ _⟩
    let t := time j
    have ht : t ∈ Set.Icc 0 r := member j
    have dominates (k : Fin m) (v : ℝ) (hv : v ∈ Set.Icc 0 r) :
        E k v-B v ≤ E j t-B t :=
      (isMaxOn_iff.mp (localMax k) v hv).trans (largest k (Finset.mem_univ k))
    change E i u ≤ e+B u
    suffices below : E j t-B t ≤ e by linarith only [dominates i u hu,below]
    apply le_of_not_gt
    intro exceeds
    have tpos : 0 < t := lt_of_le_of_ne ht.1 (by
      intro zero
      have initial : E j 0 ≤ e := by
        apply (div_le_iff₀ (scale_pos j)).mpr
        simpa only [V,zero_mul,add_zero,mul_comm e] using start j
      rw [← zero] at exceeds
      exact (not_lt_of_ge initial) (by simpa [B] using exceeds))
    let σ : ℝ := if 0 ≤ V j t then 1 else -1
    have unit : |σ| = 1 := by by_cases h : 0 ≤ V j t <;> simp [σ,h]
    have active : σ*V j t = |V j t| := by
      by_cases h : 0 ≤ V j t
      · simp [σ,h,abs_of_nonneg h]
      · simp [σ,h,abs_of_neg (lt_of_not_ge h)]
    have atTime (k : Fin m) : |V k t| ≤ scale k*E j t := by
      rw [← scaled k t]
      exact mul_le_mul_of_nonneg_left (by linarith only [dominates k t ht]) (scale_pos k).le
    have diagonal : σ*(∑ k, A j k*V k t) ≤ 0 := by
      have h := row_at_max (A j) (fun k => V k t) scale j σ (E j t) 0 unit
        (div_nonneg (abs_nonneg _) (scale_pos j).le) (by simpa using row j)
        (active.trans (scaled j t).symm) atTime
      simpa using h
    have sub : Set.Icc 0 t ⊆ Set.Icc 0 r := Set.Icc_subset_Icc_right ht.2
    have maximum (a : ℝ) (ha : a ∈ Set.Icc 0 t) :
        σ*V j a-scale j*B a ≤ σ*V j t-scale j*B t := by
      have h := mul_le_mul_of_nonneg_left (dominates j a (sub ha)) (scale_pos j).le
      simp only [mul_sub,scaled] at h
      have signed : σ*V j a ≤ |V j a| := calc
        σ*V j a ≤ |σ*V j a| := le_abs_self _
        _ = |V j a| := by rw [abs_mul,unit,one_mul]
      rw [active]
      exact (sub_le_sub_right signed _).trans h
    let F := fun v : ℝ => (∑ k, A j k*X v k) + b j
    have cF : ContinuousOn F (Set.Icc 0 r) :=
      (continuousOn_finset_sum _ fun k _ => continuousOn_const.mul (cont k)).add continuousOn_const
    let g := fun v : ℝ => σ*(F v-D j)
    let q := fun v : ℝ => scale j*(v*K+ε)
    have cg : ContinuousOn g (Set.Icc 0 t) := continuousOn_const.mul ((cF.mono sub).sub continuousOn_const)
    have cq : Continuous q := by dsimp only [q]; fun_prop
    have increment (a : ℝ) (ha : a ∈ Set.Icc 0 t) :
        (σ*V j t-scale j*B t)-(σ*V j a-scale j*B a) = ∫ v in a..t, g v-q v := by
      have signed : σ*V j t-σ*V j a = ∫ v in a..t, g v :=
        signed_euler_increment (fun v => X v j) F (U j) (D j) σ r a t ht ha cF (ode j)
      have barrier : (∫ v in a..t, q v) = scale j*(B t-B a) := by
        dsimp only [q,B]
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
          intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
        ring
      rw [intervalIntegral.integral_sub ((cg.mono (Set.Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2)
        (cq.intervalIntegrable a t),← signed,barrier]
      ring
    have velocity := velocity_at_max (f := fun v => σ*V j v-scale j*B v) (g := fun v => g v-q v)
      tpos (cg.sub cq.continuousOn) increment maximum
    have rhs : F t-D j = (∑ k, A j k*V k t) + t*(∑ k, A j k*D k) :=
      euler_velocity (A j) (X t) U D (b j) (D j) t (slope j)
    have residual : σ*(t*(∑ k, A j k*D k)) ≤ t*(scale j*K) := calc
      _ ≤ |σ*(t*(∑ k, A j k*D k))| := le_abs_self _
      _ = t*|∑ k, A j k*D k| := by rw [abs_mul,unit,one_mul,abs_mul,abs_of_nonneg ht.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (defect j) ht.1
    dsimp only [g,q] at velocity
    rw [rhs,mul_add] at velocity
    nlinarith only [velocity,diagonal,residual,mul_pos (scale_pos j) hε]
  have origin : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have zero : (0 : ℝ) ∈ tolerances := closure_minimal positive closed origin
  change E i u ≤ e+(u^2*K/2+0*u) at zero
  have square : u^2 ≤ r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (add_nonneg hu.1 hr)]
  change |V i u| ≤ scale i*(e+r^2*K/2)
  rw [← scaled i u]
  apply mul_le_mul_of_nonneg_left _ (scale_pos i).le
  linarith only [zero,mul_le_mul_of_nonneg_right square hK]

#print axioms dissipative_step_bound
#print axioms nonexpansive_step_bound
end SciCert.UQ.CoupledFlowCalculus
