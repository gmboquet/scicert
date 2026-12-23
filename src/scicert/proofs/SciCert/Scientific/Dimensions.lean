import SciCert.Scientific.Measures

/-! Rational SI indices and actual magnitude arithmetic, consolidated from
the ScientificDimensions development. Physical charts/scales and source
admission are separate from dimensional homogeneity. -/
namespace SciCert.Scientific.Dimensions
noncomputable section

abbrev Exponents := Fin 7 → ℚ

def embed (d : SciCert.Dimension) : Exponents :=
  ![(d.length : ℚ),(d.mass : ℚ),(d.time : ℚ),(d.current : ℚ),
    (d.temperature : ℚ),(d.amount : ℚ),(d.luminousIntensity : ℚ)]

theorem embed_product (a b : SciCert.Dimension) : embed (a.product b)=embed a+embed b := by
  funext i
  fin_cases i <;> simp [embed,SciCert.Dimension.product]

theorem embed_injective : Function.Injective embed := by
  intro a b same
  have component (i : Fin 7) := congrFun same i
  have length : a.length=b.length := by
    have h := component 0
    change (a.length : ℚ)=(b.length : ℚ) at h
    exact_mod_cast h
  have mass : a.mass=b.mass := by
    have h := component 1
    change (a.mass : ℚ)=(b.mass : ℚ) at h
    exact_mod_cast h
  have time : a.time=b.time := by
    have h := component 2
    change (a.time : ℚ)=(b.time : ℚ) at h
    exact_mod_cast h
  have current : a.current=b.current := by
    have h := component 3
    change (a.current : ℚ)=(b.current : ℚ) at h
    exact_mod_cast h
  have temperature : a.temperature=b.temperature := by
    have h := component 4
    change (a.temperature : ℚ)=(b.temperature : ℚ) at h
    exact_mod_cast h
  have amount : a.amount=b.amount := by
    have h := component 5
    change (a.amount : ℚ)=(b.amount : ℚ) at h
    exact_mod_cast h
  have luminous : a.luminousIntensity=b.luminousIntensity := by
    have h := component 6
    change (a.luminousIntensity : ℚ)=(b.luminousIntensity : ℚ) at h
    exact_mod_cast h
  cases a;cases b
  simp_all

/-- The historical declaration wire is exactly seven bounded integers in SI
axis order. It is checked before reusing the canonical integer embedding. -/
def integerWire (dimension : SciCert.Dimension) : List Int :=
  [dimension.length,dimension.mass,dimension.time,dimension.current,
    dimension.temperature,dimension.amount,dimension.luminousIntensity]

def integerWireBounded (dimension : SciCert.Dimension) : Prop :=
  ∀ exponent ∈ integerWire dimension, -127 ≤ exponent ∧ exponent ≤ 127

def fromIntegerWire (wire : List Int) : Option Exponents :=
  match wire with
  | [length,mass,time,current,temperature,amount,luminousIntensity] =>
      if -127 ≤ length ∧ length ≤ 127 ∧
          -127 ≤ mass ∧ mass ≤ 127 ∧
          -127 ≤ time ∧ time ≤ 127 ∧
          -127 ≤ current ∧ current ≤ 127 ∧
          -127 ≤ temperature ∧ temperature ≤ 127 ∧
          -127 ≤ amount ∧ amount ≤ 127 ∧
          -127 ≤ luminousIntensity ∧ luminousIntensity ≤ 127 then
        some (embed ⟨length,mass,time,current,temperature,amount,luminousIntensity⟩)
      else none
  | _ => none

theorem fromIntegerWire_integerWire (dimension : SciCert.Dimension)
    (bounded : integerWireBounded dimension) :
    fromIntegerWire (integerWire dimension) = some (embed dimension) := by
  cases dimension with
  | mk length mass time current temperature amount luminousIntensity =>
      have length_bounds := bounded length (by simp [integerWireBounded,integerWire])
      have mass_bounds := bounded mass (by simp [integerWireBounded,integerWire])
      have time_bounds := bounded time (by simp [integerWireBounded,integerWire])
      have current_bounds := bounded current (by simp [integerWireBounded,integerWire])
      have temperature_bounds := bounded temperature (by simp [integerWireBounded,integerWire])
      have amount_bounds := bounded amount (by simp [integerWireBounded,integerWire])
      have luminous_bounds := bounded luminousIntensity (by simp [integerWireBounded,integerWire])
      simp [fromIntegerWire,integerWire,length_bounds.1,length_bounds.2,
        mass_bounds.1,mass_bounds.2,time_bounds.1,time_bounds.2,
        current_bounds.1,current_bounds.2,temperature_bounds.1,temperature_bounds.2,
        amount_bounds.1,amount_bounds.2,luminous_bounds.1,luminous_bounds.2]

theorem fromIntegerWire_injective {first second : SciCert.Dimension}
    (first_bounded : integerWireBounded first) (second_bounded : integerWireBounded second)
    (same : fromIntegerWire (integerWire first) = fromIntegerWire (integerWire second)) :
    first = second := by
  rw [fromIntegerWire_integerWire first first_bounded,
    fromIntegerWire_integerWire second second_bounded] at same
  exact embed_injective (Option.some.inj same)

theorem fromIntegerWire_rejects_short_wire :
    fromIntegerWire [1,0,-1] = none := by decide +kernel

theorem fromIntegerWire_rejects_extra_axis :
    fromIntegerWire [0,0,0,0,0,0,0,0] = none := by decide +kernel

theorem fromIntegerWire_rejects_out_of_range :
    fromIntegerWire [128,0,0,0,0,0,0] = none := by decide +kernel

theorem fromIntegerWire_changed_exponent_is_not_identified :
    fromIntegerWire [1,0,-1,0,0,0,0] ≠ fromIntegerWire [1,1,-1,0,0,0,0] := by
  decide +kernel

structure Difference (unit : Exponents) where
  value : ℝ

structure Point (unit : Exponents) (origin : String) where
  coordinate : ℝ

def Difference.ofLegacy {d} (x : Measures.Value (.difference d) ℝ) : Difference (embed d) := ⟨x.value⟩
def Difference.add {d} (x y : Difference d) : Difference d := ⟨x.value+y.value⟩
def Difference.multiply {d e} (x : Difference d) (y : Difference e) : Difference (d+e) := ⟨x.value*y.value⟩
def Point.subtract {d origin} (x y : Point d origin) : Difference d := ⟨x.coordinate-y.coordinate⟩
def Point.translate {d origin} (x : Point d origin) (v : Difference d) : Point d origin := ⟨x.coordinate+v.value⟩

theorem point_translation {d origin} (x y : Point d origin) :
    y.translate (x.subtract y)=x := by cases x;cases y;simp [Point.translate,Point.subtract]

/-- Magnitudes are nonnegative differences, never affine points. -/
structure Magnitude (unit : Exponents) where
  value : ℝ
  nonnegative : 0≤value

def Magnitude.square {d} (x : Magnitude d) : Magnitude ((2 : ℚ) • d) := ⟨x.value^2,sq_nonneg _⟩
def Magnitude.sqrtSquared {d} (x : Magnitude ((2 : ℚ) • d)) : Magnitude d :=
  ⟨Real.sqrt x.value,Real.sqrt_nonneg _⟩

theorem Magnitude.sqrt_square {d} (x : Magnitude d) : (x.square.sqrtSquared).value=x.value := by
  simp [Magnitude.square,Magnitude.sqrtSquared,Real.sqrt_sq,x.nonnegative]

theorem Magnitude.square_sqrt {d} (x : Magnitude ((2 : ℚ) • d)) : (x.sqrtSquared.square).value=x.value := by
  exact Real.sq_sqrt x.nonnegative

/-- All Cartesian axes have one commensurate length dimension. A real frame,
measure and source interpretation are separate obligations. -/
structure Elliptic where
  spatialDimension : Nat
  length : Exponents
  state : Exponents
  diffusion : Exponents
  density : Exponents
  deriving DecidableEq

def Elliptic.volume (s : Elliptic) : Exponents := (s.spatialDimension : ℚ) • s.length
def Elliptic.gradient (s : Elliptic) : Exponents := s.state-s.length
def Elliptic.source (s : Elliptic) : Exponents := s.diffusion+s.state-(2 : ℚ) • s.length
def Elliptic.energySquared (s : Elliptic) : Exponents := s.diffusion+(2 : ℚ) • s.gradient+s.volume
def Elliptic.energy (s : Elliptic) : Exponents := (1/2 : ℚ) • s.energySquared
def Elliptic.output (s : Elliptic) : Exponents := s.density+s.state+s.volume
def Elliptic.densityL2 (s : Elliptic) : Exponents := s.density+(1/2 : ℚ) • s.volume
def Elliptic.slope (s : Elliptic) : Exponents := s.densityL2+s.length-(1/2 : ℚ) • s.diffusion

theorem Elliptic.weak_form_coherent (s : Elliptic) :
    s.energySquared=s.source+s.state+s.volume := by
  funext i
  simp [Elliptic.energySquared,Elliptic.gradient,Elliptic.source,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Elliptic.square_energy (s : Elliptic) : (2 : ℚ) • s.energy=s.energySquared := by
  funext i
  simp [Elliptic.energy,Pi.smul_apply,smul_eq_mul]

theorem Elliptic.output_transport_coherent (s : Elliptic) : s.slope+s.energy=s.output := by
  funext i
  simp [Elliptic.slope,Elliptic.densityL2,Elliptic.energy,Elliptic.energySquared,Elliptic.gradient,
    Elliptic.output,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Elliptic.slope_square_coherent (s : Elliptic) :
    (2 : ℚ) • s.slope=(2 : ℚ) • s.densityL2+(2 : ℚ) • s.length-s.diffusion := by
  funext i
  simp [Elliptic.slope,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Thermal conductivity, temperature difference, and an inverse-volume
density dimension. A spatial average additionally needs density normalization.
The 3D energy norm has fractional mass/time/temperature
indices; it cannot be faithfully represented by the old integer wire type. -/
def thermal : Elliptic :=
  ⟨3,embed ⟨1,0,0,0,0,0,0⟩,embed ⟨0,0,0,0,1,0,0⟩,
    embed ⟨1,1,-3,0,-1,0,0⟩,embed ⟨-3,0,0,0,0,0,0⟩⟩

theorem thermal_energy : thermal.energy=![1,1/2,-3/2,0,1/2,0,0] := by
  funext i
  fin_cases i <;> norm_num [thermal,embed,Elliptic.energy,Elliptic.energySquared,Elliptic.gradient,
    Elliptic.volume,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem thermal_output : thermal.output=embed ⟨0,0,0,0,1,0,0⟩ := by
  funext i
  fin_cases i <;> norm_num [thermal,embed,Elliptic.output,Elliptic.volume,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem thermal_energy_is_not_an_integer_dimension : ∀ d : SciCert.Dimension,thermal.energy≠embed d := by
  intro d same
  have h := congrFun (thermal_energy.symm.trans same) (1 : Fin 7)
  change (1/2 : ℚ)=(d.mass : ℚ) at h
  have twice : (2 : ℚ)*(d.mass : ℚ)=1 := by linarith
  have impossible : (2 : Int)*d.mass=1 := by exact_mod_cast twice
  omega

#print axioms embed_product
#print axioms embed_injective
#print axioms fromIntegerWire_integerWire
#print axioms fromIntegerWire_injective
#print axioms fromIntegerWire_rejects_short_wire
#print axioms fromIntegerWire_rejects_extra_axis
#print axioms fromIntegerWire_rejects_out_of_range
#print axioms fromIntegerWire_changed_exponent_is_not_identified
#print axioms point_translation
#print axioms Magnitude.sqrt_square
#print axioms Magnitude.square_sqrt
#print axioms Elliptic.weak_form_coherent
#print axioms Elliptic.square_energy
#print axioms Elliptic.output_transport_coherent
#print axioms Elliptic.slope_square_coherent
#print axioms thermal_energy
#print axioms thermal_output
#print axioms thermal_energy_is_not_an_integer_dimension
end
end SciCert.Scientific.Dimensions
