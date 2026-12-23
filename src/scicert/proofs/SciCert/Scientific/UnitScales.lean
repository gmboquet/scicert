import SciCert.Scientific.Dimensions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Coherent unit scales for rational dimension indices.
This changes readings in a fixed mathematical reference system. It does not
assert empirical calibration or change spatial coordinates or PDE models. -/
namespace SciCert.Scientific.UnitScales
open Dimensions
open scoped BigOperators
noncomputable section

structure System where
  base : Fin 7 → ℝ
  positive : ∀ i,0<base i

def System.scale (system : System) (dimension : Exponents) : ℝ :=
  ∏ i : Fin 7,(system.base i)^((dimension i : ℚ) : ℝ)

theorem System.scale_positive (system : System) (dimension : Exponents) :
    0<system.scale dimension := Finset.prod_pos (fun i _ => Real.rpow_pos_of_pos (system.positive i) _)

theorem System.scale_zero (system : System) : system.scale 0=1 := by
  simp [System.scale]

theorem System.scale_add (system : System) (first second : Exponents) :
    system.scale (first+second)=system.scale first*system.scale second := by
  simp only [System.scale,Pi.add_apply,Rat.cast_add,Real.rpow_add (system.positive _),Finset.prod_mul_distrib]

theorem System.scale_neg (system : System) (dimension : Exponents) :
    system.scale (-dimension)=(system.scale dimension)⁻¹ := by
  simp only [System.scale,Pi.neg_apply,Rat.cast_neg,Real.rpow_neg (system.positive _).le,Finset.prod_inv_distrib]

theorem System.scale_sub (system : System) (first second : Exponents) :
    system.scale (first-second)=system.scale first/system.scale second := by
  rw [sub_eq_add_neg,system.scale_add,system.scale_neg,div_eq_mul_inv]

theorem System.scale_twice (system : System) (dimension : Exponents) :
    system.scale ((2 : ℚ) • dimension)=(system.scale dimension)^2 := by
  rw [two_smul,system.scale_add,pow_two]

theorem System.scale_half (system : System) (dimension : Exponents) :
    system.scale ((1/2 : ℚ) • dimension)=Real.sqrt (system.scale dimension) := by
  have twice : (2 : ℚ) • ((1/2 : ℚ) • dimension)=dimension := by
    rw [smul_smul];norm_num
  have square := system.scale_twice ((1/2 : ℚ) • dimension)
  rw [twice] at square
  rw [square,Real.sqrt_sq (system.scale_positive _).le]

theorem System.energy_scale (system : System) (signature : Elliptic) :
    (system.scale signature.energy)^2=
      system.scale signature.diffusion*(system.scale signature.gradient)^2*system.scale signature.volume := by
  rw [← system.scale_twice,signature.square_energy]
  simp only [Elliptic.energySquared,system.scale_add,system.scale_twice]

theorem System.output_error_scale (system : System) (signature : Elliptic) :
    system.scale signature.slope*system.scale signature.energy=system.scale signature.output := by
  rw [← system.scale_add,signature.output_transport_coherent]

theorem System.scale_nat (system : System) (dimension : Exponents) (n : Nat) :
    system.scale ((n : ℚ) • dimension)=(system.scale dimension)^n := by
  induction n with
  | zero => simp [system.scale_zero]
  | succ n ih =>
    have units : ((n+1 : Nat) : ℚ) • dimension=(n : ℚ) • dimension+dimension := by
      simp [add_smul]
    rw [units,system.scale_add,ih,pow_succ]

/-- A finite algebraic witness for a rational-exponent scale. The strictly
positive degree and positive unit bases fix the actual positive-root branch. -/
structure RootWitness (dimension : Exponents) where
  degree : Nat
  positive : 0<degree
  powers : Fin 7 → Int
  exact : ∀ i,(degree : ℚ)*dimension i=(powers i : ℚ)

theorem RootWitness.scale_power {dimension} (witness : RootWitness dimension) (system : System) :
    (system.scale dimension)^witness.degree=∏ i : Fin 7,(system.base i)^(witness.powers i) := by
  rw [← system.scale_nat]
  unfold System.scale
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,witness.exact,Rat.cast_intCast,Real.rpow_intCast]

structure RationalSystem where
  base : Fin 7 → ℚ
  positive : ∀ i,0<base i

def RationalSystem.actual (system : RationalSystem) : System :=
  ⟨fun i => (system.base i : ℝ),fun i => by
    change (0 : ℝ)<(system.base i : ℝ)
    exact_mod_cast system.positive i⟩

def RationalSystem.product (system : RationalSystem) {dimension} (witness : RootWitness dimension) : ℚ :=
  ∏ i : Fin 7,(system.base i)^(witness.powers i)

theorem RationalSystem.actual_power (system : RationalSystem) {dimension} (witness : RootWitness dimension) :
    (system.actual.scale dimension)^witness.degree=(system.product witness : ℝ) := by
  rw [witness.scale_power]
  simp [RationalSystem.product,RationalSystem.actual]

structure BoundCertificate (system : RationalSystem) (dimension : Exponents) where
  witness : RootWitness dimension
  lower : ℚ
  upper : ℚ
  lower_nonnegative : 0≤lower
  upper_nonnegative : 0≤upper
  checked_lower : lower^witness.degree≤system.product witness
  checked_upper : system.product witness≤upper^witness.degree

theorem BoundCertificate.sound {system dimension} (certificate : BoundCertificate system dimension) :
    (certificate.lower : ℝ)≤system.actual.scale dimension ∧
    system.actual.scale dimension≤(certificate.upper : ℝ) := by
  have positive := system.actual.scale_positive dimension
  have degree := ne_of_gt certificate.witness.positive
  have lower : (0 : ℝ)≤(certificate.lower : ℝ) := by exact_mod_cast certificate.lower_nonnegative
  have upper : (0 : ℝ)≤(certificate.upper : ℝ) := by exact_mod_cast certificate.upper_nonnegative
  constructor
  · apply (pow_le_pow_iff_left₀ lower positive.le degree).mp
    rw [system.actual_power]
    exact_mod_cast certificate.checked_lower
  · apply (pow_le_pow_iff_left₀ positive.le upper degree).mp
    rw [system.actual_power]
    exact_mod_cast certificate.checked_upper

structure Reading (system : System) (dimension : Exponents) where
  value : ℝ

structure MagnitudeReading (system : System) (dimension : Exponents) where
  value : ℝ
  nonnegative : 0≤value

def fromMagnitude (system : System) {dimension} (value : Magnitude dimension) :
    MagnitudeReading system dimension :=
  ⟨value.value/system.scale dimension,div_nonneg value.nonnegative (system.scale_positive dimension).le⟩

def toReference {system dimension} (reading : Reading system dimension) : Difference dimension :=
  ⟨system.scale dimension*reading.value⟩

def fromReference (system : System) {dimension} (value : Difference dimension) : Reading system dimension :=
  ⟨value.value/system.scale dimension⟩

theorem reference_roundtrip {system dimension} (value : Difference dimension) :
    toReference (fromReference system value)=value := by
  have nonzero := ne_of_gt (system.scale_positive dimension)
  cases value
  dsimp [toReference,fromReference]
  congr 1
  field_simp [nonzero]

theorem reading_roundtrip {system dimension} (reading : Reading system dimension) :
    fromReference system (toReference reading)=reading := by
  have nonzero := ne_of_gt (system.scale_positive dimension)
  cases reading
  simp [toReference,fromReference,nonzero]

def convert (source target : System) {dimension} (reading : Reading source dimension) :
    Reading target dimension := fromReference target (toReference reading)

theorem convert_composes (first second third : System) {dimension} (reading : Reading first dimension) :
    convert second third (convert first second reading)=convert first third reading := by
  unfold convert
  rw [reference_roundtrip]

theorem error_scales (system : System) {dimension} (first second : Difference dimension) :
    |(fromReference system first).value-(fromReference system second).value|=
      |first.value-second.value|/system.scale dimension := by
  simp only [fromReference]
  rw [← sub_div,abs_div,abs_of_pos (system.scale_positive dimension)]

theorem BoundCertificate.error_bound {system dimension} (certificate : BoundCertificate system dimension)
    (positive : 0<certificate.lower) (first second : Difference dimension) (radius : ℝ)
    (nonnegative : 0≤radius) (error : |first.value-second.value|≤radius) :
    |(fromReference system.actual first).value-(fromReference system.actual second).value|≤
      radius/(certificate.lower : ℝ) := by
  rw [error_scales]
  have positiveReal : (0 : ℝ)<(certificate.lower : ℝ) := by exact_mod_cast positive
  exact (div_le_div_of_nonneg_right error (system.actual.scale_positive _).le).trans
    (div_le_div_of_nonneg_left nonnegative positiveReal certificate.sound.1)

def thermalUnits : RationalSystem where
  base := ![1000,4,1,1,9,1,1]
  positive := by intro i;fin_cases i <;> norm_num

def thermalRoot : RootWitness thermal.energy where
  degree := 2
  positive := by norm_num
  powers := ![2,1,-3,0,1,0,0]
  exact := by intro i;rw [thermal_energy];fin_cases i <;> norm_num

def thermalBound : BoundCertificate thermalUnits thermal.energy where
  witness := thermalRoot
  lower := 6000
  upper := 6000
  lower_nonnegative := by norm_num
  upper_nonnegative := by norm_num
  checked_lower := by norm_num [RationalSystem.product,thermalUnits,thermalRoot,Fin.prod_univ_succ]
  checked_upper := by norm_num [RationalSystem.product,thermalUnits,thermalRoot,Fin.prod_univ_succ]

theorem thermal_scale : thermalUnits.actual.scale thermal.energy=6000 := by
  have bounds := thermalBound.sound
  change (6000 : ℝ)≤thermalUnits.actual.scale thermal.energy ∧
    thermalUnits.actual.scale thermal.energy≤(6000 : ℝ) at bounds
  exact le_antisymm bounds.2 bounds.1

theorem understated_thermal_scale_rejected :
    ¬ thermalUnits.product thermalRoot≤(5999 : ℚ)^thermalRoot.degree := by
  norm_num [RationalSystem.product,thermalUnits,thermalRoot,Fin.prod_univ_succ]

theorem thermal_fractional_exponents_retained :
    thermal.energy 1=1/2 ∧ thermal.energy 4=1/2 := by
  rw [thermal_energy]
  decide +kernel

#print axioms System.scale_positive
#print axioms System.scale_zero
#print axioms System.scale_add
#print axioms System.scale_neg
#print axioms System.scale_sub
#print axioms System.scale_twice
#print axioms System.scale_half
#print axioms System.energy_scale
#print axioms System.output_error_scale
#print axioms System.scale_nat
#print axioms RootWitness.scale_power
#print axioms RationalSystem.actual_power
#print axioms BoundCertificate.sound
#print axioms reference_roundtrip
#print axioms reading_roundtrip
#print axioms convert_composes
#print axioms error_scales
#print axioms BoundCertificate.error_bound
#print axioms thermal_scale
#print axioms understated_thermal_scale_rejected
#print axioms thermal_fractional_exponents_retained
end
end SciCert.Scientific.UnitScales
