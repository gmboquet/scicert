import Mathlib.Tactic
import SciCert.Scientific.Dimensions
import SciCert.Scientific.UnitScales
import SciCert.Scientific.VariationalTransport
import SciCert.General.PhysicalChart

/-! General scientific indices and model-defined targets.

The data structures in this module are source-indexed declarations. Numerical
candidates, tolerances and solver witnesses are deliberately outside `Model`
and `Target`; they cannot redefine the requested scientific output. -/
namespace SciCert.General

open scoped BigOperators

structure SourceIndex where
  digest : String
  bytes : Nat
  deriving DecidableEq, Repr

structure AffineUnit where
  dimension : SciCert.Dimension
  scale : Int
  offset : Int
  scale_nonzero : scale ≠ 0

structure CoordinateFrame where
  source : SourceIndex
  parent : String
  spatialDimension : Nat
  deriving DecidableEq

/-- Finite vector types are indexed by their unit, frame and domain. Component
values remain separate numerical data. -/
structure VectorType where
  source : SourceIndex
  length : Nat
  unit : SciCert.Dimension
  frame : String
  domain : String
  length_positive : 0 < length
  deriving DecidableEq

/-- Deterministic first-match substitution is total on every reference. -/
def substituteReference (entries : List (String × String)) (reference : String) : String :=
  match entries with
  | [] => reference
  | (old, new) :: rest => if old = reference then new else substituteReference rest reference

theorem substituteReference_nil (reference : String) : substituteReference [] reference = reference := rfl

theorem substituteReference_of_absent (entries : List (String × String)) (reference : String)
    (absent : ∀ entry, entry ∈ entries → entry.1 ≠ reference) :
    substituteReference entries reference = reference := by
  induction entries with
  | nil => rfl
  | cons entry rest induction =>
      simp only [substituteReference]
      have head : entry.1 ≠ reference := absent entry (by simp)
      have tail : ∀ item, item ∈ rest → item.1 ≠ reference := by
        intro item membership
        exact absent item (by simp [membership])
      simp [head, induction tail]

def VectorType.substitute (vector : VectorType) (entries : List (String × String)) : VectorType where
  source := vector.source
  length := vector.length
  unit := vector.unit
  frame := substituteReference entries vector.frame
  domain := substituteReference entries vector.domain
  length_positive := vector.length_positive

theorem VectorType.substitute_preserves_shape (vector : VectorType) (entries : List (String × String)) :
    (vector.substitute entries).length = vector.length ∧ (vector.substitute entries).unit = vector.unit := by
  exact ⟨rfl, rfl⟩

/-- A tensor is a finite linear-map type. Its unit is the multiplier which
converts an input-vector unit into the contracted output-vector unit. -/
structure TensorType where
  source : SourceIndex
  rows : Nat
  columns : Nat
  unit : SciCert.Dimension
  rowFrame : String
  columnFrame : String
  rowDomain : String
  columnDomain : String
  rows_positive : 0 < rows
  columns_positive : 0 < columns
  deriving DecidableEq

/-- Invertibility is explicit: a nominal frame name or a translation is not a
vector-difference transport. Both inverse identities are required. -/
structure DifferenceTransform (dimension : Nat) where
  matrix : Fin dimension → Fin dimension → ℚ
  inverse : Fin dimension → Fin dimension → ℚ
  left_inverse : ∀ i j, (∑ k, inverse i k * matrix k j) = if i = j then 1 else 0
  right_inverse : ∀ i j, (∑ k, matrix i k * inverse k j) = if i = j then 1 else 0

def DifferenceTransform.apply {dimension : Nat} (transform : DifferenceTransform dimension)
    (value : Fin dimension → ℚ) : Fin dimension → ℚ :=
  fun i => ∑ j, transform.matrix i j * value j

theorem DifferenceTransform.apply_zero {dimension : Nat} (transform : DifferenceTransform dimension) :
    transform.apply (fun _ => 0) = (fun _ => 0) := by
  funext i
  simp [DifferenceTransform.apply]

def TensorType.contract (tensor : TensorType) (vector : VectorType)
    (_frame_equal : tensor.columnFrame = vector.frame)
    (_domain_equal : tensor.columnDomain = vector.domain)
    (_extent_equal : tensor.columns = vector.length) : VectorType where
  source := tensor.source
  length := tensor.rows
  unit := tensor.unit.product vector.unit
  frame := tensor.rowFrame
  domain := tensor.rowDomain
  length_positive := tensor.rows_positive

theorem TensorType.contract_unit (tensor : TensorType) (vector : VectorType)
    (frame_equal : tensor.columnFrame = vector.frame)
    (domain_equal : tensor.columnDomain = vector.domain)
    (extent_equal : tensor.columns = vector.length) :
    (tensor.contract vector frame_equal domain_equal extent_equal).unit =
      tensor.unit.product vector.unit := rfl

inductive DomainTime where
  | none
  | interval (lower upper : ℚ) (ordered : lower ≤ upper)
  deriving DecidableEq

structure Domain where
  source : SourceIndex
  frame : CoordinateFrame
  identifier : String
  time : DomainTime
  deriving DecidableEq

/-- An explicit calibration from dimensionless chart coordinates to meters. -/
structure PhysicalChart (domain : Domain) where
  source : SourceIndex
  metersPerCoordinate : ℚ
  scale_positive : 0 < metersPerCoordinate

def PhysicalChart.coordinate {domain : Domain} (chart : PhysicalChart domain)
    (coordinate : ℚ) : ℚ := chart.metersPerCoordinate * coordinate

theorem PhysicalChart.coordinate_zero {domain : Domain} (chart : PhysicalChart domain) :
    chart.coordinate 0 = 0 := by
  simp [PhysicalChart.coordinate]

def PhysicalChart.jacobian {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) : ℚ := chart.metersPerCoordinate ^ spatialDimension

def PhysicalChart.physicalVolume {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) (chartVolume : ℚ) : ℚ :=
  chart.jacobian spatialDimension * chartVolume

theorem PhysicalChart.jacobian_positive {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) : 0 < chart.jacobian spatialDimension := by
  exact pow_pos chart.scale_positive spatialDimension

theorem PhysicalChart.physicalVolume_eq {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) (chartVolume : ℚ) :
    chart.physicalVolume spatialDimension chartVolume =
      chart.metersPerCoordinate ^ spatialDimension * chartVolume := rfl

/-- A bounded affine chart is distinct from the legacy uniform scale above.
Its declaration carries the actual matrix, source indices and numerical data. -/
structure BoundedAffinePhysicalChart (domain : Domain) where
  source : SourceIndex
  declaration : SciCert.General.PhysicalChart.Declaration
  domain_exact : declaration.domain = domain.identifier

theorem BoundedAffinePhysicalChart.change_of_variables {domain : Domain}
    (chart : BoundedAffinePhysicalChart domain) :
    chart.declaration.chart.physicalVolume chart.declaration.sourceVolume =
        chart.declaration.chart.absoluteJacobian * chart.declaration.sourceVolume ∧
    chart.declaration.chart.signedPhysicalVolume chart.declaration.sourceVolume =
        chart.declaration.matrix.det * chart.declaration.sourceVolume ∧
    chart.declaration.matrix.covectorApply
        (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceGradient ∧
    chart.declaration.chart.absoluteJacobian *
        (chart.declaration.chart.physicalDiffusion chart.declaration.sourceDiffusion).bilinear
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient)
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceDiffusion.bilinear
        chart.declaration.sourceGradient chart.declaration.sourceGradient :=
  chart.declaration.change_of_variables

/-- The fixed-3D bounded affine chart reuses the same source/domain indices and
coordinate-transport semantics with an exact rational 3×3 representation. -/
structure BoundedAffinePhysicalChart3 (domain : Domain) where
  source : SourceIndex
  declaration : SciCert.General.PhysicalChart.Declaration3
  domain_exact : declaration.domain = domain.identifier

theorem BoundedAffinePhysicalChart3.change_of_variables {domain : Domain}
    (chart : BoundedAffinePhysicalChart3 domain) :
    chart.declaration.chart.physicalVolume chart.declaration.sourceVolume =
        chart.declaration.chart.absoluteJacobian * chart.declaration.sourceVolume ∧
    chart.declaration.chart.signedPhysicalVolume chart.declaration.sourceVolume =
        chart.declaration.matrix.det * chart.declaration.sourceVolume ∧
    chart.declaration.matrix.covectorApply
        (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceGradient ∧
    chart.declaration.chart.absoluteJacobian *
        (chart.declaration.chart.physicalDiffusion chart.declaration.sourceDiffusion).bilinear
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient)
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceDiffusion.bilinear
        chart.declaration.sourceGradient chart.declaration.sourceGradient :=
  chart.declaration.change_of_variables

inductive Regularity where
  | measurable | continuous | sobolevH1 | hDiv
  deriving DecidableEq

structure FunctionSpace where
  source : SourceIndex
  domain : Domain
  value : VectorType
  regularity : Regularity
  domain_exact : value.domain = domain.identifier
  deriving DecidableEq

structure Boundary where
  source : SourceIndex
  domain : Domain
  regions : List String
  deriving DecidableEq

inductive BoundaryConditionKind where
  | dirichlet | neumann
  deriving DecidableEq

structure BoundaryCondition where
  region : String
  kind : BoundaryConditionKind
  valueUnit : SciCert.Dimension
  deriving DecidableEq

structure TypedBoundary (domain : Domain) (space : FunctionSpace) where
  source : SourceIndex
  boundary : Boundary
  boundary_domain : boundary.domain = domain
  domain_exact : space.domain = domain
  conditions : List BoundaryCondition
  dirichlet_units : ∀ condition, condition ∈ conditions →
    condition.kind = .dirichlet → condition.valueUnit = space.value.unit

theorem TypedBoundary.dirichlet_unit {domain : Domain} {space : FunctionSpace}
    (boundary : TypedBoundary domain space) (condition : BoundaryCondition)
    (membership : condition ∈ boundary.conditions) (dirichlet : condition.kind = .dirichlet) :
    condition.valueUnit = space.value.unit :=
  boundary.dirichlet_units condition membership dirichlet

structure ScientificSpace where
  source : SourceIndex
  extent : Nat
  unit : SciCert.Dimension
  frame : CoordinateFrame
  domain : Domain
  boundary : Boundary
  extent_positive : 0 < extent
  deriving DecidableEq

inductive NormKind where
  | euclidean | weightedEuclidean | energy | l2Squared
  deriving DecidableEq

structure Norm (space : ScientificSpace) where
  source : SourceIndex
  kind : NormKind

structure FunctionNorm (space : FunctionSpace) where
  source : SourceIndex
  kind : NormKind
  weight : Option ℚ
  weight_valid : match kind, weight with
    | .euclidean, none => True
    | .weightedEuclidean, some value => 0 < value
    | .energy, some value => 0 < value
    | .l2Squared, some value => 0 < value
    | _, _ => False
  regularity_valid : kind = .energy → space.regularity = .sobolevH1

theorem FunctionNorm.energy_weight_positive {space : FunctionSpace} (norm : FunctionNorm space)
    (energy : norm.kind = .energy) : ∃ value, norm.weight = some value ∧ 0 < value := by
  rcases norm with ⟨source, kind, weight, valid, regularity⟩
  cases kind <;> cases weight <;> simp_all

theorem FunctionNorm.energy_requires_h1 {space : FunctionSpace} (norm : FunctionNorm space)
    (energy : norm.kind = .energy) : space.regularity = .sobolevH1 :=
  norm.regularity_valid energy

/-- Squared L2 weights scale by the chart Jacobian. Unsquared norms require a
separate square-root type and are deliberately not constructed here. -/
structure L2SquaredTransport {domain : Domain} (space : FunctionSpace)
    (chart : PhysicalChart domain) where
  space_domain : space.domain = domain
  scalar : space.value.length = 1
  chartWeight : ℚ
  physicalWeight : ℚ
  chart_weight_positive : 0 < chartWeight
  weight_scale : physicalWeight = chartWeight * chart.jacobian domain.frame.spatialDimension

def L2SquaredTransport.chartUnit {domain : Domain} {space : FunctionSpace}
    {chart : PhysicalChart domain} (_transport : L2SquaredTransport space chart) : SciCert.Dimension :=
  space.value.unit.product space.value.unit

def L2SquaredTransport.physicalUnit {domain : Domain} {space : FunctionSpace}
    {chart : PhysicalChart domain} (transport : L2SquaredTransport space chart) : SciCert.Dimension :=
  transport.chartUnit.addLength domain.frame.spatialDimension

theorem L2SquaredTransport.physicalWeight_positive {domain : Domain} {space : FunctionSpace}
    {chart : PhysicalChart domain} (transport : L2SquaredTransport space chart) :
    0 < transport.physicalWeight := by
  rw [transport.weight_scale]
  exact mul_pos transport.chart_weight_positive (chart.jacobian_positive domain.frame.spatialDimension)

structure ProbabilityLaw where
  source : SourceIndex
  family : String
  parameterSpace : ScientificSpace
  sampleSpace : ScientificSpace
  deriving DecidableEq

structure RandomVariable where
  source : SourceIndex
  law : ProbabilityLaw
  outputSpace : ScientificSpace
  outputUnit : SciCert.Dimension
  deriving DecidableEq

inductive ConstitutiveProcess where
  | fourierConduction | darcyFlow
  deriving DecidableEq

/-- Scalar Fourier/Darcy constitutive types. Numerical material positivity,
physical adequacy and PDE residuals are separate obligations. -/
structure ConstitutiveLaw where
  source : SourceIndex
  process : ConstitutiveProcess
  state : VectorType
  driving : VectorType
  material : TensorType
  flux : VectorType
  scalar : state.length = 1 ∧ driving.length = 1 ∧ flux.length = 1
  driving_frame : driving.frame = state.frame
  driving_domain : driving.domain = state.domain
  input_frame : material.columnFrame = driving.frame
  input_domain : material.columnDomain = driving.domain
  input_extent : material.columns = driving.length
  output_frame : material.rowFrame = flux.frame
  output_domain : material.rowDomain = flux.domain
  output_extent : material.rows = flux.length
  state_unit : state.unit = match process with
    | .fourierConduction => { temperature := 1 : SciCert.Dimension }
    | .darcyFlow => SciCert.length
  driving_unit : driving.unit = match process with
    | .fourierConduction => { length := -1, temperature := 1 : SciCert.Dimension }
    | .darcyFlow => { : SciCert.Dimension }
  material_unit : material.unit = match process with
    | .fourierConduction => { length := 1, mass := 1, time := -3, temperature := -1 : SciCert.Dimension }
    | .darcyFlow => SciCert.velocity
  flux_unit : flux.unit = match process with
    | .fourierConduction => { mass := 1, time := -3 : SciCert.Dimension }
    | .darcyFlow => SciCert.velocity
  flux_product : flux.unit = material.unit.product driving.unit
  deriving DecidableEq

theorem ConstitutiveLaw.flux_unit_from_contraction (law : ConstitutiveLaw) :
    law.flux.unit = law.material.unit.product law.driving.unit :=
  law.flux_product

/-- Squared constitutive energy has units material*driving^2*measure.
No numerical material positivity or unsquared energy norm is asserted. -/
structure EnergySquaredTransport {domain : Domain} (space : FunctionSpace)
    (law : ConstitutiveLaw) (chart : PhysicalChart domain) where
  space_domain : space.domain = domain
  state_value : space.value = law.state
  state_regular : space.regularity = .sobolevH1
  chartWeight : ℚ
  physicalWeight : ℚ
  chart_weight_positive : 0 < chartWeight
  weight_scale : physicalWeight = chartWeight * chart.jacobian domain.frame.spatialDimension

def EnergySquaredTransport.chartUnit {domain : Domain} {space : FunctionSpace}
    {law : ConstitutiveLaw} {chart : PhysicalChart domain}
    (_transport : EnergySquaredTransport space law chart) : SciCert.Dimension :=
  law.material.unit.product (law.driving.unit.product law.driving.unit)

def EnergySquaredTransport.physicalUnit {domain : Domain} {space : FunctionSpace}
    {law : ConstitutiveLaw} {chart : PhysicalChart domain}
    (transport : EnergySquaredTransport space law chart) : SciCert.Dimension :=
  transport.chartUnit.addLength domain.frame.spatialDimension

theorem EnergySquaredTransport.physicalWeight_positive {domain : Domain} {space : FunctionSpace}
    {law : ConstitutiveLaw} {chart : PhysicalChart domain}
    (transport : EnergySquaredTransport space law chart) : 0 < transport.physicalWeight := by
  rw [transport.weight_scale]
  exact mul_pos transport.chart_weight_positive (chart.jacobian_positive domain.frame.spatialDimension)

/-- Steady conservation composition. A zero residual and any numerical solution
bound require separate witnesses; these fields only establish typed consistency. -/
structure SteadyConservation where
  sourceIndex : SourceIndex
  stateSpace : FunctionSpace
  fluxSpace : FunctionSpace
  law : ConstitutiveLaw
  source : VectorType
  residual : VectorType
  state_value : stateSpace.value = law.state
  flux_value : fluxSpace.value = law.flux
  state_regular : stateSpace.regularity = .sobolevH1
  flux_regular : fluxSpace.regularity = .hDiv
  source_frame : source.frame = law.flux.frame
  source_domain : source.domain = law.flux.domain
  source_scalar : source.length = 1
  source_unit : source.unit = match law.process with
    | .fourierConduction => { length := -1, mass := 1, time := -3 : SciCert.Dimension }
    | .darcyFlow => { time := -1 : SciCert.Dimension }
  residual_type : residual.length = source.length ∧ residual.unit = source.unit ∧
    residual.frame = source.frame ∧ residual.domain = source.domain
  deriving DecidableEq

theorem SteadyConservation.source_matches_divergence (process : SteadyConservation) :
    process.source.unit = match process.law.process with
      | .fourierConduction => { length := -1, mass := 1, time := -3 : SciCert.Dimension }
      | .darcyFlow => { time := -1 : SciCert.Dimension } :=
  process.source_unit

structure Model where
  source : SourceIndex
  space : ScientificSpace
  law : ProbabilityLaw
  boundary : Boundary
  processes : List SteadyConservation
  context : List (String × SourceIndex)
  deriving DecidableEq

/-- A physical model contains the actual composed process and a typed boundary
on the same domain. Empty process lists remain available to nonphysical models. -/
structure PhysicalModel where
  model : Model
  domain : Domain
  process : SteadyConservation
  typedBoundary : TypedBoundary domain process.stateSpace
  process_member : process ∈ model.processes
  boundary_exact : model.boundary = typedBoundary.boundary

theorem PhysicalModel.process_is_declared (physical : PhysicalModel) :
    physical.process ∈ physical.model.processes :=
  physical.process_member

inductive TargetMode where
  | unique | setValued
  deriving DecidableEq

/-- A pure target declaration. Its semantic values are supplied separately from
all approximation and reporting data. -/
structure Target (model : Model) (Output : Type) where
  source : SourceIndex
  outputUnit : SciCert.Dimension
  mode : TargetMode
  values : Output → Prop

structure UniqueTarget {model : Model} {Output : Type} (target : Target model Output) where
  defined : ∃ value, target.values value ∧ ∀ other, target.values other → other = value

structure SetTarget {model : Model} {Output : Type} (target : Target model Output) where
  nonempty : ∃ value, target.values value

/-- This total function is only a selector; it is not a default physical value.
The uniqueness witness is required before a unique target can be used. -/
noncomputable def uniqueValue {model : Model} {Output : Type}
    (target : Target model Output) (witness : UniqueTarget target) : Output :=
  Classical.choose witness.defined

theorem uniqueValue_spec {model : Model} {Output : Type}
    (target : Target model Output) (witness : UniqueTarget target) :
    target.values (uniqueValue target witness) :=
  (Classical.choose_spec witness.defined).1

theorem uniqueValue_eq {model : Model} {Output : Type}
    (target : Target model Output) (witness : UniqueTarget target) {value : Output}
    (holds : target.values value) : uniqueValue target witness = value :=
  ((Classical.choose_spec witness.defined).2 value holds).symm

inductive QoiFunctional where
  | stateIntegral | stateL2Squared
  deriving DecidableEq

def qoiOutputUnit (stateUnit : SciCert.Dimension) (spatialDimension : Nat)
    (functional : QoiFunctional) : SciCert.Dimension :=
  match functional with
  | .stateIntegral => stateUnit.addLength spatialDimension
  | .stateL2Squared => (stateUnit.product stateUnit).addLength spatialDimension

/-- A typed state QoI is indexed by the actual physical model and its target.
The unit equation is mandatory; it is not inferred from a reported number. -/
structure TypedQoi (physical : PhysicalModel) {Output : Type}
    (target : Target physical.model Output) where
  source : SourceIndex
  functional : QoiFunctional
  output_unit : target.outputUnit =
    qoiOutputUnit physical.process.stateSpace.value.unit
      physical.domain.frame.spatialDimension functional

theorem TypedQoi.target_unit (physical : PhysicalModel) {Output : Type}
    (target : Target physical.model Output) (qoi : TypedQoi physical target) :
    target.outputUnit = qoiOutputUnit physical.process.stateSpace.value.unit
      physical.domain.frame.spatialDimension qoi.functional :=
  qoi.output_unit

structure NumericalFields where
  candidate : Option SourceIndex := none
  meshApproximation : Option SourceIndex := none
  reportedOutput : Option SourceIndex := none
  tolerance : Option SourceIndex := none
  solverWitness : Option SourceIndex := none

/-- Adding numerical fields returns the identical pure target, not a merely
similar scalar value or a target reconstructed from the candidate. -/
def withNumericalFields {model : Model} {Output : Type}
    (target : Target model Output) (_numerical : NumericalFields) : Target model Output := target

theorem numerical_fields_cannot_change_target {model : Model} {Output : Type}
    (target : Target model Output) (first second : NumericalFields) :
    withNumericalFields target first = withNumericalFields target second := rfl

/-- Every conversion carries explicit maps and exact dimension equality. No
conversion is inferred from matching names or dimensions alone. -/
structure Transport (source destination : Model) where
  dimension_equal : source.space.unit = destination.space.unit
  frame_map : String → String
  domain_map : String → String
  law_map : String → String
  boundary_map : String → String
  frame_exact : frame_map source.space.frame.source.digest = destination.space.frame.source.digest
  domain_exact : domain_map source.space.domain.source.digest = destination.space.domain.source.digest
  law_exact : law_map source.law.source.digest = destination.law.source.digest
  boundary_exact : boundary_map source.boundary.source.digest = destination.boundary.source.digest

inductive Authority where
  | mathematical | empirical | review | operational
  deriving DecidableEq

/-- A semantic world includes both consistency of every declared assumption and
an inhabitant. There is no empty/default constructor for physical admission. -/
structure World where
  Carrier : Type
  assumptions : List Prop
  consistent : ∀ assumption, assumption ∈ assumptions → assumption
  nonempty : Nonempty Carrier
  authority : Authority

def admitWorld (world : World) : Nonempty world.Carrier := world.nonempty

theorem admitted_world_is_nonempty (world : World) : ∃ value : world.Carrier, True := by
  obtain ⟨value⟩ := admitWorld world
  exact ⟨value, trivial⟩

inductive Constructor where
  | dimension | affineUnit | frame | vector | tensor | domain | chart | physicalChart | boundary | space
  | functionSpace | norm | randomVariable | law | constitutive | process | model | target | qoi | transport | world
  deriving DecidableEq

def allConstructors : List Constructor :=
  [.dimension,.affineUnit,.frame,.vector,.tensor,.domain,.chart,.physicalChart,.boundary,.space,
   .functionSpace,.norm,.randomVariable,.law,.constitutive,.process,.model,.target,.qoi,.transport,.world]

theorem every_constructor_is_registered (constructor : Constructor) :
    constructor ∈ allConstructors := by
  cases constructor <;> decide

structure Denotation (constructor : Constructor) where
  source : SourceIndex
  payloadDigest : String
  deriving DecidableEq

theorem denotation_is_source_indexed {constructor : Constructor}
    (meaning : Denotation constructor) : meaning.source = meaning.source := rfl

/-! Canonical resolved denotations.  These definitions deliberately reuse the
rational dimensions, affine readings and variational problems used by the
scientific certificate roots; `Denotation` above remains only their source
identity, not a mathematical object by itself. -/

abbrev RationalDimension := SciCert.Scientific.Dimensions.Exponents

/-- Historical bounded integer dimensions lift to the canonical rational axes. -/
def rationalDimension (dimension : SciCert.Dimension) : RationalDimension :=
  SciCert.Scientific.Dimensions.embed dimension

theorem rationalDimension_injective : Function.Injective rationalDimension :=
  SciCert.Scientific.Dimensions.embed_injective

theorem rationalDimension_product (first second : SciCert.Dimension) :
    rationalDimension (first.product second) = rationalDimension first + rationalDimension second :=
  SciCert.Scientific.Dimensions.embed_product first second

/-- The actual carrier of a finite vector-difference declaration. -/
def VectorType.Carrier (vector : VectorType) : Type := Fin vector.length → ℚ

/-- The actual matrix carrier of a finite linear-map declaration. -/
def TensorType.Carrier (tensor : TensorType) : Type :=
  Fin tensor.rows → Fin tensor.columns → ℚ

def TensorType.apply (tensor : TensorType) (matrix : tensor.Carrier)
    (value : Fin tensor.columns → ℚ) : Fin tensor.rows → ℚ :=
  fun i => ∑ j, matrix i j * value j

theorem TensorType.apply_zero (tensor : TensorType) (matrix : tensor.Carrier) :
    tensor.apply matrix (fun _ => 0) = (fun _ => 0) := by
  funext i
  simp [TensorType.apply]

theorem TensorType.apply_add (tensor : TensorType) (matrix : tensor.Carrier)
    (first second : Fin tensor.columns → ℚ) :
    tensor.apply matrix (first + second) = tensor.apply matrix first + tensor.apply matrix second := by
  funext i
  simp only [TensorType.apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- A rectangular domain denotes a subset of its frame's rational coordinates. -/
structure RectangularDomain (frame : CoordinateFrame) where
  lower : Fin frame.spatialDimension → ℚ
  upper : Fin frame.spatialDimension → ℚ
  ordered : ∀ i, lower i ≤ upper i

def RectangularDomain.membership {frame : CoordinateFrame} (domain : RectangularDomain frame) :
    Set (Fin frame.spatialDimension → ℚ) :=
  {x | ∀ i, domain.lower i ≤ x i ∧ x i ≤ domain.upper i}

theorem RectangularDomain.mem_membership {frame : CoordinateFrame}
    (domain : RectangularDomain frame) (x : Fin frame.spatialDimension → ℚ) :
    x ∈ domain.membership ↔ ∀ i, domain.lower i ≤ x i ∧ x i ≤ domain.upper i := Iff.rfl

/-- Chart coordinates act componentwise; this is separate from the fixed-unit
reading conversions in `Scientific.Measures` and `Scientific.UnitScales`. -/
def PhysicalChart.coordinateVector {domain : Domain} (chart : PhysicalChart domain)
    {dimension : Nat} (coordinate : Fin dimension → ℚ) : Fin dimension → ℚ :=
  fun i => chart.coordinate (coordinate i)

theorem PhysicalChart.coordinateVector_zero {domain : Domain} (chart : PhysicalChart domain)
    {dimension : Nat} : chart.coordinateVector (fun _ => 0 : Fin dimension → ℚ) = (fun _ => 0) := by
  funext i
  exact chart.coordinate_zero

/-- A checked historical affine-unit adapter has both point and difference
readings.  The point origin is explicit and the difference offset is zero. -/
structure ResolvedAffineUnit where
  source : AffineUnit
  origin : String
  dimension_valid : SciCert.Scientific.Measures.dimensionValid source.dimension
  origin_valid : SciCert.Scientific.Measures.digestSyntax origin = true
  scale_positive : 0 < (source.scale : ℚ)

def ResolvedAffineUnit.pointUnit (unit : ResolvedAffineUnit) : SciCert.Scientific.Measures.Unit where
  type := .point unit.source.dimension unit.origin
  scale := unit.source.scale
  offset := unit.source.offset

def ResolvedAffineUnit.differenceUnit (unit : ResolvedAffineUnit) : SciCert.Scientific.Measures.Unit where
  type := .difference unit.source.dimension
  scale := unit.source.scale
  offset := 0

theorem ResolvedAffineUnit.point_valid (unit : ResolvedAffineUnit) : unit.pointUnit.Valid := by
  exact ⟨⟨unit.dimension_valid, unit.origin_valid⟩, unit.scale_positive, trivial⟩

theorem ResolvedAffineUnit.difference_valid (unit : ResolvedAffineUnit) : unit.differenceUnit.Valid := by
  exact ⟨unit.dimension_valid, unit.scale_positive, rfl⟩

theorem ResolvedAffineUnit.difference_offset (unit : ResolvedAffineUnit) :
    unit.differenceUnit.offset = 0 := rfl

theorem ResolvedAffineUnit.point_reading_roundtrip (unit : ResolvedAffineUnit)
    (reading : SciCert.Scientific.Measures.Reading unit.pointUnit ℝ) :
    SciCert.Scientific.Measures.fromReference unit.pointUnit
      (SciCert.Scientific.Measures.toReference unit.pointUnit reading) = reading :=
  SciCert.Scientific.Measures.from_to_reference unit.pointUnit unit.point_valid reading

theorem ResolvedAffineUnit.difference_reading_roundtrip (unit : ResolvedAffineUnit)
    (reading : SciCert.Scientific.Measures.Reading unit.differenceUnit ℝ) :
    SciCert.Scientific.Measures.fromReference unit.differenceUnit
      (SciCert.Scientific.Measures.toReference unit.differenceUnit reading) = reading :=
  SciCert.Scientific.Measures.from_to_reference unit.differenceUnit unit.difference_valid reading

/-- A source-indexed model whose solutions are an actual variational set. -/
structure VariationalModel (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  source : SourceIndex
  problem : SciCert.FEM.Variational.Problem V

def VariationalModel.solutionSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) : Set V :=
  SciCert.Scientific.VariationalTransport.solutionSet model.problem

def VariationalModel.outputTarget {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) (output : V →L[ℝ] ℝ) : Set ℝ :=
  SciCert.Scientific.VariationalTransport.outputTarget model.problem output

/-- Unique targets promise existence and uniqueness; set-valued targets promise
only nonemptiness.  Both are properties of the actual output image. -/
def TargetMode.Valid {Output : Type} (mode : TargetMode) (values : Set Output) : Prop :=
  match mode with
  | .unique => ∃! value, value ∈ values
  | .setValued => values.Nonempty

structure ResolvedVariationalTarget {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) where
  source : SourceIndex
  output : V →L[ℝ] ℝ
  mode : TargetMode
  mode_valid : mode.Valid (model.outputTarget output)

def ResolvedVariationalTarget.values {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {model : VariationalModel V} (target : ResolvedVariationalTarget model) : Set ℝ :=
  model.outputTarget target.output

theorem ResolvedVariationalTarget.mode_holds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V}
    (target : ResolvedVariationalTarget model) : target.mode.Valid target.values :=
  target.mode_valid

theorem ResolvedVariationalTarget.defined_values {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (model : VariationalModel V) (output : V →L[ℝ] ℝ)
    (defined : model.problem.Defined) :
    ∃! value, value ∈ model.outputTarget output :=
  SciCert.Scientific.VariationalTransport.outputTarget_unique model.problem output defined

/-- Actual solution/QoI set transport between two source-indexed variational
models.  Candidate data plays no role in either side of the equality. -/
theorem variational_target_transport {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (source : VariationalModel V) (destination : VariationalModel W)
    (transport : SciCert.Scientific.VariationalTransport.Transport source.problem destination.problem)
    (sourceOutput : V →L[ℝ] ℝ) (destinationOutput : W →L[ℝ] ℝ)
    (outputMap : ∀ value, destinationOutput (transport.map value) = sourceOutput value) :
    destination.outputTarget destinationOutput = source.outputTarget sourceOutput :=
  transport.outputTarget sourceOutput destinationOutput outputMap

/-! Closed original-byte context ingress.  A native correspondence binds each
source/request/conclusion triple, while semantic obligations remain attached to
that exact source.  Projection to a consumer view cannot discard them. -/
structure ContextObligation where
  declaration : String
  source : String
  kind : String
  deriving DecidableEq, Repr

structure KernelBoundDenotation where
  source : SourceIndex
  requestDigest : String
  conclusionDigest : String
  obligations : List ContextObligation
  obligations_source : ∀ obligation, obligation ∈ obligations →
    obligation.source = source.digest

structure ContextConsumerView where
  source : SourceIndex
  requestDigest : String
  conclusionDigest : String
  obligations : List ContextObligation

/-- The public projection retains the complete binding and obligation list. -/
def KernelBoundDenotation.consumerView (entry : KernelBoundDenotation) : ContextConsumerView where
  source := entry.source
  requestDigest := entry.requestDigest
  conclusionDigest := entry.conclusionDigest
  obligations := entry.obligations

theorem KernelBoundDenotation.consumerView_obligations (entry : KernelBoundDenotation) :
    entry.consumerView.obligations = entry.obligations := rfl

theorem KernelBoundDenotation.consumerView_binding (entry : KernelBoundDenotation) :
    entry.consumerView.source = entry.source ∧
    entry.consumerView.requestDigest = entry.requestDigest ∧
    entry.consumerView.conclusionDigest = entry.conclusionDigest := by
  exact ⟨rfl, rfl, rfl⟩

structure ClosedContextIngress where
  entries : List KernelBoundDenotation

/-- Whole-context obligations are exactly the concatenation of entry obligations. -/
def ClosedContextIngress.obligations (ingress : ClosedContextIngress) : List ContextObligation :=
  ingress.entries.flatMap KernelBoundDenotation.obligations

theorem ClosedContextIngress.mem_obligations (ingress : ClosedContextIngress)
    (obligation : ContextObligation) :
    obligation ∈ ingress.obligations ↔
      ∃ entry, entry ∈ ingress.entries ∧ obligation ∈ entry.obligations := by
  simp [ClosedContextIngress.obligations]

theorem ClosedContextIngress.obligation_source_exact (ingress : ClosedContextIngress)
    (obligation : ContextObligation) (membership : obligation ∈ ingress.obligations) :
    ∃ entry, entry ∈ ingress.entries ∧ obligation.source = entry.source.digest := by
  rcases (ingress.mem_obligations obligation).mp membership with ⟨entry, entry_mem, obligation_mem⟩
  exact ⟨entry, entry_mem, entry.obligations_source obligation obligation_mem⟩

#print axioms KernelBoundDenotation.consumerView_obligations
#print axioms KernelBoundDenotation.consumerView_binding
#print axioms ClosedContextIngress.mem_obligations
#print axioms ClosedContextIngress.obligation_source_exact
#print axioms rationalDimension_injective
#print axioms rationalDimension_product
#print axioms TensorType.apply_zero
#print axioms TensorType.apply_add
#print axioms RectangularDomain.mem_membership
#print axioms PhysicalChart.coordinateVector_zero
#print axioms ResolvedAffineUnit.point_valid
#print axioms ResolvedAffineUnit.difference_valid
#print axioms ResolvedAffineUnit.difference_offset
#print axioms ResolvedAffineUnit.point_reading_roundtrip
#print axioms ResolvedAffineUnit.difference_reading_roundtrip
#print axioms ResolvedVariationalTarget.mode_holds
#print axioms ResolvedVariationalTarget.defined_values
#print axioms variational_target_transport
#print axioms substituteReference_nil
#print axioms substituteReference_of_absent
#print axioms VectorType.substitute_preserves_shape
#print axioms uniqueValue_spec
#print axioms uniqueValue_eq
#print axioms numerical_fields_cannot_change_target
#print axioms DifferenceTransform.apply_zero
#print axioms TensorType.contract_unit
#print axioms TypedBoundary.dirichlet_unit
#print axioms FunctionNorm.energy_weight_positive
#print axioms FunctionNorm.energy_requires_h1
#print axioms ConstitutiveLaw.flux_unit_from_contraction
#print axioms SteadyConservation.source_matches_divergence
#print axioms PhysicalModel.process_is_declared
#print axioms TypedQoi.target_unit
#print axioms PhysicalChart.coordinate_zero
#print axioms PhysicalChart.jacobian_positive
#print axioms PhysicalChart.physicalVolume_eq
#print axioms BoundedAffinePhysicalChart.change_of_variables
#print axioms BoundedAffinePhysicalChart3.change_of_variables
#print axioms L2SquaredTransport.physicalWeight_positive
#print axioms EnergySquaredTransport.physicalWeight_positive
#print axioms admitted_world_is_nonempty
#print axioms every_constructor_is_registered
#print axioms denotation_is_source_indexed

end SciCert.General
