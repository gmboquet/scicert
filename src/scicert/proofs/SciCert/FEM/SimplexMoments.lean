import SciCert.FEM.SimplexIntegration

/-! Exact polynomial moments on actual reference simplices, derived by the
fundamental theorem of calculus and the actual Lebesgue slicing theorem. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
noncomputable section

theorem shifted_power_integral (k : Nat) (h : ℝ) :
    (∫ t in (0 : ℝ)..h,(h-t)^k)=h^(k+1)/((k : ℝ)+1) := by
  have denominator : (k : ℝ)+1 ≠ 0 := by positivity
  have derivative (t : ℝ) :
      HasDerivAt (fun s : ℝ => -(h-s)^(k+1)/((k : ℝ)+1)) ((h-t)^k) t := by
    have result := (((hasDerivAt_const t h).sub (hasDerivAt_id t)).pow (k+1)).neg.div_const ((k : ℝ)+1)
    convert result using 1 <;> simp only [Pi.sub_apply,id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp [denominator] <;> ring
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivative t) (((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 h)
  simpa [neg_div] using result

/-- Polynomial beta recurrence, proved directly from the derivative of a
product. Both endpoint products vanish; no special-function oracle is used. -/
theorem beta_recurrence (a k : Nat) (h : ℝ) :
    (∫ t in (0 : ℝ)..h,t^(a+1)*(h-t)^k) =
      ((a : ℝ)+1)/((k : ℝ)+1)*(∫ t in (0 : ℝ)..h,t^a*(h-t)^(k+1)) := by
  have firstIntegrable : IntervalIntegrable (fun t : ℝ => t^a*(h-t)^(k+1)) volume 0 h := by
    apply Continuous.intervalIntegrable
    fun_prop
  have secondIntegrable : IntervalIntegrable (fun t : ℝ => t^(a+1)*(h-t)^k) volume 0 h := by
    apply Continuous.intervalIntegrable
    fun_prop
  have derivative (t : ℝ) : HasDerivAt (fun s : ℝ => s^(a+1)*(h-s)^(k+1))
      (((a : ℝ)+1)*(t^a*(h-t)^(k+1))-((k : ℝ)+1)*(t^(a+1)*(h-t)^k)) t := by
    have result := ((hasDerivAt_id t).pow (a+1)).mul
      (((hasDerivAt_const t h).sub (hasDerivAt_id t)).pow (k+1))
    convert result using 1 <;> simp only [Pi.pow_apply,Pi.sub_apply,id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] <;> ring
  have continuous : Continuous (fun t : ℝ =>
      ((a : ℝ)+1)*(t^a*(h-t)^(k+1))-((k : ℝ)+1)*(t^(a+1)*(h-t)^k)) := by fun_prop
  have identity := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivative t) (continuous.intervalIntegrable 0 h)
  rw [intervalIntegral.integral_sub (firstIntegrable.const_mul _) (secondIntegrable.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at identity
  have zero : ((a : ℝ)+1)*(∫ t in (0 : ℝ)..h,t^a*(h-t)^(k+1))-
      ((k : ℝ)+1)*(∫ t in (0 : ℝ)..h,t^(a+1)*(h-t)^k)=0 := by
    simpa using identity
  have denominator : (k : ℝ)+1 ≠ 0 := by positivity
  calc
    (∫ t in (0 : ℝ)..h,t^(a+1)*(h-t)^k) =
        (((a : ℝ)+1)*(∫ t in (0 : ℝ)..h,t^a*(h-t)^(k+1)))/((k : ℝ)+1) :=
      (eq_div_iff denominator).mpr (by linarith [zero])
    _ = _ := by ring

/-- An exact elementary polynomial beta integral for arbitrary natural degrees. -/
theorem beta_moment (a k : Nat) (h : ℝ) :
    (∫ t in (0 : ℝ)..h,t^a*(h-t)^k) =
      (a.factorial : ℝ)*(k.factorial : ℝ)/((a+k+1).factorial : ℝ)*h^(a+k+1) := by
  induction a generalizing k with
  | zero =>
    simp only [pow_zero,one_mul,zero_add,Nat.factorial_zero,Nat.cast_one]
    rw [shifted_power_integral,Nat.factorial_succ]
    push_cast
    have nonzero : (k.factorial : ℝ) ≠ 0 := by positivity
    have denominator : (k : ℝ)+1 ≠ 0 := by positivity
    field_simp
  | succ a induction =>
    rw [beta_recurrence,induction]
    have exponent : a+(k+1)+1=a+1+k+1 := by omega
    rw [exponent]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have nonzero : ((a+1+k+1).factorial : ℝ) ≠ 0 := by positivity
    have denominator : (k : ℝ)+1 ≠ 0 := by positivity
    field_simp


theorem height_insert {n : Nat} (i : Fin (n+1)) (t : ℝ) (x : Coordinates n) :
    height (i.insertNth t x)=height x-t := by
  unfold height
  rw [sum_insert]
  ring

def monomial {n : Nat} (powers : Fin n → Nat) (x : Coordinates n) : ℝ :=
  ∏ i,(x i)^(powers i)

theorem monomial_continuous {n : Nat} (powers : Fin n → Nat) : Continuous (monomial powers) := by
  unfold monomial
  fun_prop

theorem monomial_insert {n : Nat} (powers : Fin (n+1) → Nat) (i : Fin (n+1)) (t : ℝ) (x : Coordinates n) :
    monomial powers (i.insertNth t x)=t^(powers i)*monomial (fun j => powers (i.succAbove j)) x := by
  unfold monomial
  rw [Fin.prod_univ_succAbove _ i]
  simp

def monomialMoment {n : Nat} (powers : Fin n → Nat) (k : Nat) : ℝ :=
  ∫ x in reference n,monomial powers x*(height x)^k

theorem monomialMoment_zero (powers : Fin 0 → Nat) (k : Nat) : monomialMoment powers k=1 := by
  have whole : reference 0=Set.univ := by ext x; simp [reference]
  rw [monomialMoment,whole]
  simp [monomial,height]
  change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal=1
  simp

/-- The exact moment recurrence follows actual geometric slicing and the
proved elementary beta integral, not an asserted cubature table. -/
theorem monomialMoment_succ {n : Nat} (powers : Fin (n+1) → Nat) (k : Nat) :
    monomialMoment powers k =
      ((powers 0).factorial : ℝ)*(k.factorial : ℝ)/((powers 0+k+1).factorial : ℝ)*
        monomialMoment (fun j : Fin n => powers j.succ) (powers 0+k+1) := by
  unfold monomialMoment
  rw [integral_slice (0 : Fin (n+1)) _ (continuous_integrable
    ((monomial_continuous powers).mul ((height_continuous (n+1)).pow k)))]
  have pointwise (x : Coordinates n) :
      (∫ t in (0 : ℝ)..height x,
        monomial powers ((0 : Fin (n+1)).insertNth t x)*(height ((0 : Fin (n+1)).insertNth t x))^k) =
      ((powers 0).factorial : ℝ)*(k.factorial : ℝ)/((powers 0+k+1).factorial : ℝ)*
        (monomial (fun j : Fin n => powers j.succ) x*(height x)^(powers 0+k+1)) := by
    simp only [monomial_insert,height_insert,Fin.zero_succAbove]
    calc
      (∫ t in (0 : ℝ)..height x,t^(powers 0)*monomial (fun j : Fin n => powers j.succ) x*(height x-t)^k) =
          monomial (fun j : Fin n => powers j.succ) x*
            (∫ t in (0 : ℝ)..height x,t^(powers 0)*(height x-t)^k) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext t
        ring
      _ = _ := by rw [beta_moment];ring
  simp_rw [pointwise]
  rw [integral_const_mul]

/-- Full barycentric monomial formula in every finite dimension and degree. -/
theorem monomialMoment_formula (n : Nat) (powers : Fin n → Nat) (k : Nat) :
    monomialMoment powers k =
      (∏ i : Fin n,((powers i).factorial : ℝ))*(k.factorial : ℝ)/
        ((n+k+∑ i : Fin n,powers i).factorial : ℝ) := by
  induction n generalizing k with
  | zero =>
    rw [monomialMoment_zero]
    simp [show (k.factorial : ℝ) ≠ 0 from by positivity]
  | succ n induction =>
    rw [monomialMoment_succ,induction,Fin.prod_univ_succ,Fin.sum_univ_succ]
    have degree : n+(powers 0+k+1)+(∑ i : Fin n,powers i.succ)=
        n+1+k+(powers 0+∑ i : Fin n,powers i.succ) := by omega
    rw [degree]
    have firstNonzero : ((powers 0+k+1).factorial : ℝ) ≠ 0 := by positivity
    have secondNonzero : ((n+1+k+(powers 0+∑ i : Fin n,powers i.succ)).factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem reference_integral_one (n : Nat) :
    (∫ z in reference n,(1 : ℝ))=1/(n.factorial : ℝ) := by
  simpa [monomialMoment,monomial] using monomialMoment_formula n (fun _ => 0) 0

theorem reference_volume (n : Nat) :
    volume.real (reference n)=1/(n.factorial : ℝ) := by
  simpa [Measure.real] using reference_integral_one n

#print axioms shifted_power_integral
#print axioms beta_recurrence
#print axioms beta_moment
#print axioms height_insert
#print axioms monomial_continuous
#print axioms monomial_insert
#print axioms monomialMoment_zero
#print axioms monomialMoment_succ
#print axioms monomialMoment_formula
#print axioms reference_integral_one
#print axioms reference_volume
end
end SciCert.FEM.SimplexIntegration
