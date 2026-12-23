import Mathlib.Tactic

/-! Owned typed target-transport semantics, promoted from the bounded research
prototype. Display names are deliberately absent from scientific descriptions. -/
namespace SciCert.TargetTransport

structure Description (Model Regime Instrument Domain Unit : Type*) where
  model : Model
  regime : Regime
  instrument : Instrument
  domain : Domain
  outputUnit : Unit
  values : ℚ → Prop

structure AffineCorrespondence {Model Regime Instrument Domain Unit : Type*}
    (source destination : Description Model Regime Instrument Domain Unit) where
  modelMap : Model → Model
  regimeMap : Regime → Regime
  instrumentMap : Instrument → Instrument
  domainMap : Domain → Domain
  scale : ℚ
  offset : ℚ
  model_correspondence : modelMap source.model = destination.model
  regime_correspondence : regimeMap source.regime = destination.regime
  instrument_correspondence : instrumentMap source.instrument = destination.instrument
  domain_correspondence : domainMap source.domain = destination.domain
  unit_correspondence : source.outputUnit = destination.outputUnit
  values_correspondence : ∀ value, source.values value →
    destination.values (scale * value + offset)

def AffineCorrespondence.comp {Model Regime Instrument Domain Unit : Type*}
    {source middle destination : Description Model Regime Instrument Domain Unit}
    (first : AffineCorrespondence source middle)
    (second : AffineCorrespondence middle destination) :
    AffineCorrespondence source destination where
  modelMap := second.modelMap ∘ first.modelMap
  regimeMap := second.regimeMap ∘ first.regimeMap
  instrumentMap := second.instrumentMap ∘ first.instrumentMap
  domainMap := second.domainMap ∘ first.domainMap
  scale := second.scale * first.scale
  offset := second.scale * first.offset + second.offset
  model_correspondence := by
    change second.modelMap (first.modelMap source.model) = destination.model
    rw [first.model_correspondence, second.model_correspondence]
  regime_correspondence := by
    change second.regimeMap (first.regimeMap source.regime) = destination.regime
    rw [first.regime_correspondence, second.regime_correspondence]
  instrument_correspondence := by
    change second.instrumentMap (first.instrumentMap source.instrument) = destination.instrument
    rw [first.instrument_correspondence, second.instrument_correspondence]
  domain_correspondence := by
    change second.domainMap (first.domainMap source.domain) = destination.domain
    rw [first.domain_correspondence, second.domain_correspondence]
  unit_correspondence := first.unit_correspondence.trans second.unit_correspondence
  values_correspondence := by
    intro value membership
    have transported := second.values_correspondence (first.scale * value + first.offset)
      (first.values_correspondence value membership)
    rw [show second.scale * first.scale * value +
      (second.scale * first.offset + second.offset) =
      second.scale * (first.scale * value + first.offset) + second.offset by ring]
    exact transported

theorem transport_membership {Model Regime Instrument Domain Unit : Type*}
    {source destination : Description Model Regime Instrument Domain Unit}
    (correspondence : AffineCorrespondence source destination) {value : ℚ}
    (membership : source.values value) :
    destination.values (correspondence.scale * value + correspondence.offset) :=
  correspondence.values_correspondence value membership

theorem affine_error_bound (scale offset estimate sourceValue radius : ℚ)
    (source_error : |estimate - sourceValue| ≤ radius) :
    |scale * estimate + offset - (scale * sourceValue + offset)| ≤ |scale| * radius := by
  rw [show scale * estimate + offset - (scale * sourceValue + offset) =
    scale * (estimate - sourceValue) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left source_error (abs_nonneg scale)

theorem transported_error_bound {Model Regime Instrument Domain Unit : Type*}
    {source destination : Description Model Regime Instrument Domain Unit}
    (correspondence : AffineCorrespondence source destination)
    (estimate sourceValue radius : ℚ)
    (membership : source.values sourceValue)
    (source_error : |estimate - sourceValue| ≤ radius) :
    destination.values (correspondence.scale * sourceValue + correspondence.offset) ∧
      |correspondence.scale * estimate + correspondence.offset -
        (correspondence.scale * sourceValue + correspondence.offset)| ≤
          |correspondence.scale| * radius :=
  ⟨transport_membership correspondence membership,
    affine_error_bound correspondence.scale correspondence.offset
      estimate sourceValue radius source_error⟩

theorem transported_composition {Model Regime Instrument Domain Unit : Type*}
    {source middle destination : Description Model Regime Instrument Domain Unit}
    (first : AffineCorrespondence source middle)
    (second : AffineCorrespondence middle destination)
    (estimate sourceValue radius : ℚ)
    (membership : source.values sourceValue)
    (source_error : |estimate - sourceValue| ≤ radius) :
    destination.values ((first.comp second).scale * sourceValue + (first.comp second).offset) ∧
      |(first.comp second).scale * estimate + (first.comp second).offset -
        ((first.comp second).scale * sourceValue + (first.comp second).offset)| ≤
          |(first.comp second).scale| * radius :=
  transported_error_bound (first.comp second) estimate sourceValue radius membership source_error

theorem transported_finite_membership {Model Regime Instrument Domain Unit : Type*}
    {source destination : Description Model Regime Instrument Domain Unit}
    (correspondence : AffineCorrespondence source destination)
    (sourceValues destinationValues : List ℚ)
    (source_membership : ∀ value ∈ sourceValues, source.values value)
    (destination_values : destinationValues = sourceValues.map
      (fun value => correspondence.scale * value + correspondence.offset)) :
    ∀ value ∈ destinationValues, destination.values value := by
  subst destinationValues
  intro transported membership
  rcases List.mem_map.mp membership with ⟨sourceValue, sourceMembership, rfl⟩
  exact transport_membership correspondence (source_membership sourceValue sourceMembership)

/-- The finite-set interface used by original-byte identification replay. -/
theorem transported_finite_list_membership (scale offset : ℚ)
    (sourceValues destinationValues : List ℚ)
    (membership : ∀ value ∈ sourceValues, scale * value + offset ∈ destinationValues) :
    ∀ value ∈ sourceValues.map (fun item => scale * item + offset),
      value ∈ destinationValues := by
  let source : Description Unit Unit Unit Unit Unit :=
    ⟨(), (), (), (), (), fun value => value ∈ sourceValues⟩
  let destination : Description Unit Unit Unit Unit Unit :=
    ⟨(), (), (), (), (), fun value => value ∈ destinationValues⟩
  let correspondence : AffineCorrespondence source destination :=
    ⟨id, id, id, id, scale, offset, rfl, rfl, rfl, rfl, rfl, membership⟩
  exact transported_finite_membership correspondence sourceValues
    (sourceValues.map (fun item => scale * item + offset))
    (fun _ proof => proof) rfl

#print axioms transport_membership
#print axioms affine_error_bound
#print axioms transported_error_bound
#print axioms transported_composition
#print axioms transported_finite_membership
#print axioms transported_finite_list_membership

end SciCert.TargetTransport
