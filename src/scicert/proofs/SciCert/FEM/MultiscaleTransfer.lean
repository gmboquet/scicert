import SciCert.FEM.AnisotropicSource

/-! Exact finite checks for the bounded two-component nonmatching-line profile.
Every interface facet has one positively oriented triangle with declared P1,
diffusion and reference RT0 data. Exact constitutive and load identities are
checked before integrated exchanges are derived from the RT0 trace. This is a
retained zero-residual finite profile, not general FEM or continuum closure. -/
namespace SciCert.FEM.MultiscaleTransfer

open SciCert.FEM.AnisotropicSource

/-- Resource bounds are the same finite profile bounds as the host checker. -/
def maxFacetsPerComponent : Nat := 128
def maxExchanges : Nat := 4096

structure Segment where
  first : Vec2
  second : Vec2
  deriving DecidableEq, Repr, Inhabited

structure ComponentBudget where
  production : ℚ
  consumption : ℚ
  storage : ℚ
  otherOutflow : ℚ
  deriving DecidableEq, Repr, Inhabited

structure NodalValues where
  first : ℚ
  second : ℚ
  third : ℚ
  deriving DecidableEq, Repr, Inhabited

structure ReferenceRT0Flux where
  constant : Vec2
  drift : ℚ
  deriving DecidableEq, Repr, Inhabited

structure RT0Cell where
  cell : AnisotropicSource.Cell
  candidate : NodalValues
  diffusion : Mat2
  flux : ReferenceRT0Flux
  load : ℚ
  energyPerMass : ℚ
  deriving DecidableEq, Repr, Inhabited

structure Component where
  facets : List Segment
  rt0Cells : List RT0Cell
  massBudget : ComponentBudget
  energyBudget : ComponentBudget
  deriving DecidableEq, Repr, Inhabited

structure Flux where
  left : ℚ
  right : ℚ
  deriving DecidableEq, Repr, Inhabited

structure Exchange where
  leftFacet : Nat
  rightFacet : Nat
  leftInterval : ℚ × ℚ
  rightInterval : ℚ × ℚ
  overlapVertices : Vec2 × Vec2
  overlapMeasureSquared : ℚ
  mass : Flux
  energy : Flux
  deriving DecidableEq, Repr, Inhabited

structure Packet where
  left : Component
  right : Component
  exchanges : List Exchange
  deriving DecidableEq, Repr, Inhabited

structure Overlap where
  leftInterval : ℚ × ℚ
  rightInterval : ℚ × ℚ
  vertices : Vec2 × Vec2
  measureSquared : ℚ
  deriving DecidableEq, Repr, Inhabited

def subtract (left right : Vec2) : Vec2 :=
  ⟨left.x-right.x,left.y-right.y⟩

def direction (facet : Segment) : Vec2 := subtract facet.second facet.first

def cross (left right : Vec2) : ℚ := left.x*right.y-left.y*right.x

def lengthSquared (facet : Segment) : ℚ := distanceSquared facet.first facet.second

def RT0Cell.determinant (data : RT0Cell) : ℚ := AnisotropicSource.determinant data.cell

def RT0Cell.gradient (data : RT0Cell) : Vec2 :=
  let cell := data.cell
  let det := AnisotropicSource.determinant cell
  let first := data.candidate.second-data.candidate.first
  let second := data.candidate.third-data.candidate.first
  ⟨(first*(cell.p2.y-cell.p0.y)-second*(cell.p1.y-cell.p0.y))/det,
   (second*(cell.p1.x-cell.p0.x)-first*(cell.p2.x-cell.p0.x))/det⟩

def RT0Cell.transportConstant (data : RT0Cell) : Vec2 :=
  let cell := data.cell
  ⟨(cell.p1.x-cell.p0.x)*data.flux.constant.x+
      (cell.p2.x-cell.p0.x)*data.flux.constant.y,
   (cell.p1.y-cell.p0.y)*data.flux.constant.x+
      (cell.p2.y-cell.p0.y)*data.flux.constant.y⟩

def RT0Cell.constitutiveTarget (data : RT0Cell) : Vec2 :=
  let flux := materialApply data.diffusion data.gradient
  ⟨data.determinant*flux.x,data.determinant*flux.y⟩

def interfaceMatches (facet : Segment) (data : RT0Cell) : Bool :=
  decide ((facet.first=facet.first ∧ facet.second=facet.second) ∧
    ((facet.first=data.cell.p0 ∧ facet.second=data.cell.p1) ∨
      (facet.first=data.cell.p1 ∧ facet.second=data.cell.p0)))

def diffusionValid (material : Mat2) : Bool :=
  decide (material.b=material.c) && decide (0<material.a) &&
  decide (0<materialDeterminant material) && decide (InverseValid material)

def rt0CellBool (facet : Segment) (data : RT0Cell) : Bool :=
  interfaceMatches facet data && decide (0<data.determinant) &&
  diffusionValid data.diffusion && decide (data.flux.drift=0) &&
  decide (data.transportConstant=data.constitutiveTarget) &&
  decide (data.determinant*data.load+2*data.flux.drift=0)

/-- Bottom reference facet 2 is exactly cell edge p0 -> p1. The existing real
simplex integral theorem identifies this value with its full outward flux. -/
def RT0Cell.fullFacetOutflow (data : RT0Cell) : ℚ := -data.flux.constant.y

def RT0Cell.overlapOutflow (data : RT0Cell) (interval : ℚ × ℚ) : ℚ :=
  (interval.2-interval.1)*data.fullFacetOutflow

/-- The dominant coordinate is exactly the axis used by the host parameterization. -/
def parameter (origin direction point : Vec2) : ℚ :=
  if |direction.x| ≥ |direction.y| then
    (point.x-origin.x)/direction.x
  else
    (point.y-origin.y)/direction.y

def pointAt (facet : Segment) (value : ℚ) : Vec2 :=
  ⟨facet.first.x+value*(facet.second.x-facet.first.x),
    facet.first.y+value*(facet.second.y-facet.first.y)⟩

/-- Recompute a positive-length collinear overlap, including absolute endpoints,
normalized parameters on both orientations and the exact squared length. -/
def overlap? (left right : Segment) : Option Overlap :=
  let leftDirection := direction left
  let rightDirection := direction right
  if cross leftDirection rightDirection ≠ 0 ∨
      cross leftDirection (subtract right.first left.first) ≠ 0 then
    none
  else
    let firstParameter := parameter left.first leftDirection right.first
    let secondParameter := parameter left.first leftDirection right.second
    let lower := max 0 (min firstParameter secondParameter)
    let upper := min 1 (max firstParameter secondParameter)
    if upper ≤ lower then
      none
    else
      let firstPoint := pointAt left lower
      let secondPoint := pointAt left upper
      let rightFirst := parameter right.first rightDirection firstPoint
      let rightSecond := parameter right.first rightDirection secondPoint
      let rightLower := min rightFirst rightSecond
      let rightUpper := max rightFirst rightSecond
      let leftMeasure := (upper-lower)^2*lengthSquared left
      let rightMeasure := (rightUpper-rightLower)^2*lengthSquared right
      if leftMeasure = rightMeasure ∧ 0 < leftMeasure then
        some ⟨⟨lower,upper⟩,⟨rightLower,rightUpper⟩,⟨firstPoint,secondPoint⟩,leftMeasure⟩
      else
        none

def Exchange.witness (exchange : Exchange) : Overlap :=
  ⟨exchange.leftInterval,exchange.rightInterval,exchange.overlapVertices,
    exchange.overlapMeasureSquared⟩

def intervalValid (interval : ℚ × ℚ) : Bool :=
  decide (0 ≤ interval.1 ∧ interval.1 < interval.2 ∧ interval.2 ≤ 1)

def componentShapeBool (component : Component) : Bool :=
  decide (0 < component.facets.length) &&
  decide (component.facets.length ≤ maxFacetsPerComponent) &&
  decide (component.rt0Cells.length=component.facets.length) &&
  component.facets.all (fun facet => decide (0 < lengthSquared facet)) &&
  (component.facets.zip component.rt0Cells).all (fun pair => rt0CellBool pair.1 pair.2)

def selfDisjointBool (facets : List Segment) : Bool :=
  (List.range facets.length).all fun left =>
    (List.range left).all fun right => (overlap? facets[left]! facets[right]!).isNone

def exchangeBool (packet : Packet) (exchange : Exchange) : Bool :=
  let leftCell := packet.left.rt0Cells[exchange.leftFacet]!
  let rightCell := packet.right.rt0Cells[exchange.rightFacet]!
  decide (exchange.leftFacet < packet.left.facets.length) &&
  decide (exchange.rightFacet < packet.right.facets.length) &&
  intervalValid exchange.leftInterval && intervalValid exchange.rightInterval &&
  decide (overlap? packet.left.facets[exchange.leftFacet]!
    packet.right.facets[exchange.rightFacet]! = some exchange.witness) &&
  decide (exchange.mass.left=leftCell.overlapOutflow exchange.leftInterval) &&
  decide (exchange.mass.right=rightCell.overlapOutflow exchange.rightInterval) &&
  decide (exchange.energy.left=leftCell.energyPerMass*
    leftCell.overlapOutflow exchange.leftInterval) &&
  decide (exchange.energy.right=rightCell.energyPerMass*
    rightCell.overlapOutflow exchange.rightInterval) &&
  decide (exchange.mass.left+exchange.mass.right = 0) &&
  decide (exchange.energy.left+exchange.energy.right = 0)

/-- Structural insertion sort avoids well-founded recursion during kernel replay.
Only lower endpoints are compared; equal lower endpoints fail coverage either way. -/
def insertInterval (interval : ℚ × ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => [interval]
  | next::rest =>
    if interval.1 ≤ next.1 then interval::next::rest
    else next::insertInterval interval rest

def sortIntervals : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => []
  | interval::rest => insertInterval interval (sortIntervals rest)

def coverageFrom (cursor : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (cursor = 1)
  | interval::rest =>
    intervalValid interval && decide (interval.1 = cursor) && coverageFrom interval.2 rest

def completePartition (intervals : List (ℚ × ℚ)) : Bool :=
  coverageFrom 0 (sortIntervals intervals)

def leftCoverage (packet : Packet) (facet : Nat) : List (ℚ × ℚ) :=
  packet.exchanges.filterMap fun exchange =>
    if exchange.leftFacet = facet then
      (overlap? packet.left.facets[facet]! packet.right.facets[exchange.rightFacet]!).map
        Overlap.leftInterval
    else
      none

def rightCoverage (packet : Packet) (facet : Nat) : List (ℚ × ℚ) :=
  packet.exchanges.filterMap fun exchange =>
    if exchange.rightFacet = facet then
      (overlap? packet.left.facets[exchange.leftFacet]! packet.right.facets[facet]!).map
        Overlap.rightInterval
    else
      none

def partitionsBool (packet : Packet) : Bool :=
  (List.range packet.left.facets.length).all fun facet =>
    completePartition (leftCoverage packet facet) &&
  (List.range packet.right.facets.length).all fun facet =>
    completePartition (rightCoverage packet facet)

def exchangeOutflow (packet : Packet) (right energy : Bool) : ℚ :=
  (packet.exchanges.map fun exchange =>
    if energy then
      if right then exchange.energy.right else exchange.energy.left
    else
      if right then exchange.mass.right else exchange.mass.left).sum

def budgetBool (submitted : ComponentBudget) (exchange : ℚ) : Bool :=
  decide (submitted.storage+submitted.otherOutflow+submitted.consumption+
    exchange-submitted.production = 0)

def componentBudgetsBool (packet : Packet) : Bool :=
  budgetBool packet.left.massBudget (exchangeOutflow packet false false) &&
  budgetBool packet.left.energyBudget (exchangeOutflow packet false true) &&
  budgetBool packet.right.massBudget (exchangeOutflow packet true false) &&
  budgetBool packet.right.energyBudget (exchangeOutflow packet true true)

/-- Every check is independent and finite.  In particular, mass and energy close
on every exchange before either component sum is admitted to a budget equation. -/
def numericBool (packet : Packet) : Bool :=
  componentShapeBool packet.left && componentShapeBool packet.right &&
  selfDisjointBool packet.left.facets && selfDisjointBool packet.right.facets &&
  decide (0 < packet.exchanges.length) && decide (packet.exchanges.length ≤ maxExchanges) &&
  noDup (packet.exchanges.map fun exchange => (exchange.leftFacet,exchange.rightFacet)) &&
  packet.exchanges.all (exchangeBool packet) && partitionsBool packet && componentBudgetsBool packet

def FiniteValid (packet : Packet) : Prop := numericBool packet = true

instance (packet : Packet) : Decidable (FiniteValid packet) := by
  unfold FiniteValid
  infer_instance

end SciCert.FEM.MultiscaleTransfer
