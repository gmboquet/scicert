import SciCert.Wire.Fields
import Mathlib.Algebra.Order.Field.Rat

/-! Bounded finite SPD/affine-scalar RT0 replay for a 2D oriented index mesh.
Facets are discovered from cell indices, including interior facets. Affine
scalar coefficients carry exact oriented vertex identities and checked uniform
lower/upper witnesses on each closed cell. These are exact rational finite
checks, not a proof of geometric nonoverlap, a continuum weak solution, or a
uniform load/output family. -/
namespace SciCert.FEM.AnisotropicSource

/-- Explicit finite resource bounds shared with the original-byte decoder. -/
def maxCells : Nat := 16
def maxVertices : Nat := 32
def maxBoundaryRecords : Nat := 32
def maxDirichletRecords : Nat := 32

structure Vec2 where
  x : ℚ
  y : ℚ
  deriving DecidableEq, Repr, Inhabited

structure Mat2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr, Inhabited

structure Scalar3 where
  first : ℚ
  second : ℚ
  third : ℚ
  deriving DecidableEq, Repr, Inhabited

structure CellIndices where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Affine scalar data are tied to the oriented cell's three global vertex IDs.
The bounds are checked below, rather than trusted as JSON metadata. -/
structure AffineScalar where
  vertices : CellIndices
  values : Scalar3
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr, Inhabited

inductive Material where
  | constant (tensor : Mat2)
  | affine (scalar : AffineScalar)
  deriving DecidableEq, Repr, Inhabited

structure Cell where
  p0 : Vec2
  p1 : Vec2
  p2 : Vec2
  deriving DecidableEq, Repr, Inhabited

inductive BoundaryKind where
  | dirichlet
  | neumann
  deriving DecidableEq, Repr, BEq

structure BoundaryRecord where
  first : Nat
  second : Nat
  kind : BoundaryKind
  deriving DecidableEq, Repr

structure DirichletRecord where
  vertex : Nat
  value : ℚ
  deriving DecidableEq, Repr

structure Mesh where
  vertices : List Vec2
  elements : List CellIndices
  materials : List Material
  shapeRegularity : ℚ
  boundaries : List BoundaryRecord
  deriving DecidableEq, Repr

structure Model where
  mesh : Mesh
  loads : List ℚ
  candidate : List ℚ
  dirichlet : List DirichletRecord
  deriving DecidableEq, Repr

structure Flux where
  offset : Vec2
  scale : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- The already host-recognized cellwise constant energy-dual data.  The
candidate value and dual norm are recomputed below; neither is trusted input. -/
structure EnergyDual where
  offset : ℚ
  weights : List Vec2
  dualBound : ℚ
  outputRadius : ℚ
  deriving DecidableEq, Repr

structure Packet where
  model : Model
  flux : List Flux
  energyRadius : ℚ
  qoi : Option EnergyDual
  deriving DecidableEq, Repr

structure Request where
  model : Model
  energyRadius : ℚ
  qoi : Option EnergyDual
  deriving DecidableEq, Repr

/-- One oriented facet of one cell.  Positively oriented cells use cyclic edges,
so the opposite cell of a conforming interior facet has the reversed edge. -/
structure Facet where
  cell : Nat
  first : Nat
  second : Nat
  deriving DecidableEq, Repr

def noDup [BEq α] : List α → Bool
  | [] => true
  | x::xs => !xs.contains x && noDup xs

def CellIndices.inRange (count : Nat) (cell : CellIndices) : Bool :=
  cell.v0 < count && cell.v1 < count && cell.v2 < count

def CellIndices.distinct (cell : CellIndices) : Bool :=
  cell.v0 != cell.v1 && cell.v0 != cell.v2 && cell.v1 != cell.v2

/-- Canonical unordered triangle key, used only to reject repeated cells. -/
def CellIndices.key (cell : CellIndices) : Nat × Nat × Nat :=
  let low := min cell.v0 (min cell.v1 cell.v2)
  let high := max cell.v0 (max cell.v1 cell.v2)
  (low,cell.v0+cell.v1+cell.v2-low-high,high)

def cellFacets (index : Nat) (cell : CellIndices) : List Facet :=
  [⟨index,cell.v0,cell.v1⟩,⟨index,cell.v1,cell.v2⟩,⟨index,cell.v2,cell.v0⟩]

def meshFacets (mesh : Mesh) : List Facet :=
  (mesh.elements.mapIdx fun index cell => cellFacets index cell).flatten

def facetKey (facet : Facet) : Nat × Nat :=
  (min facet.first facet.second,max facet.first facet.second)

def boundaryKey (boundary : BoundaryRecord) : Nat × Nat :=
  (min boundary.first boundary.second,max boundary.first boundary.second)

def facetCount (mesh : Mesh) (key : Nat × Nat) : Nat :=
  (meshFacets mesh).countP fun facet => facetKey facet == key

def neighbor? (mesh : Mesh) (facet : Facet) : Option Facet :=
  (meshFacets mesh).find? fun other =>
    other.cell != facet.cell && facetKey other == facetKey facet

def boundaryFor? (mesh : Mesh) (facet : Facet) : Option BoundaryRecord :=
  mesh.boundaries.find? fun boundary => boundaryKey boundary == facetKey facet

def physicalCell (mesh : Mesh) (indices : CellIndices) : Cell :=
  ⟨mesh.vertices[indices.v0]!,mesh.vertices[indices.v1]!,mesh.vertices[indices.v2]!⟩

def determinant (cell : Cell) : ℚ :=
  (cell.p1.x-cell.p0.x)*(cell.p2.y-cell.p0.y)-
    (cell.p2.x-cell.p0.x)*(cell.p1.y-cell.p0.y)

def materialDeterminant (a : Mat2) : ℚ := a.a*a.d-a.b*a.c

/-- The exact inverse used by both the coercivity recipe and residual moment. -/
def materialInverse (a : Mat2) : Mat2 :=
  let determinant := materialDeterminant a
  ⟨a.d/determinant,-a.b/determinant,-a.c/determinant,a.a/determinant⟩

def inverseEntrySum (a : Mat2) : ℚ :=
  let inverse := materialInverse a
  |inverse.a|+|inverse.b|+|inverse.c|+|inverse.d|

def constantMaterialCoercivity (a : Mat2) : ℚ := (inverseEntrySum a)⁻¹

def materialCoercivity (material : Material) : ℚ :=
  match material with
  | .constant tensor => constantMaterialCoercivity tensor
  | .affine scalar => scalar.lower

/-- Independent inverse identities, in addition to the positive Sylvester
minors.  The residual below nevertheless recomputes with `materialInverse`. -/
def InverseValid (a : Mat2) : Prop :=
  let inverse := materialInverse a
  inverse.a*a.a+inverse.b*a.c=1 ∧ inverse.a*a.b+inverse.b*a.d=0 ∧
  inverse.c*a.a+inverse.d*a.c=0 ∧ inverse.c*a.b+inverse.d*a.d=1

instance (a : Mat2) : Decidable (InverseValid a) := by
  unfold InverseValid
  infer_instance

def distanceSquared (p q : Vec2) : ℚ := (p.x-q.x)^2+(p.y-q.y)^2

def diameterSquared (cell : Cell) : ℚ :=
  max (distanceSquared cell.p0 cell.p1)
    (max (distanceSquared cell.p0 cell.p2) (distanceSquared cell.p1 cell.p2))

def cellNumericBool (mesh : Mesh) (indices : CellIndices) (material : Material) : Bool :=
  let cell := physicalCell mesh indices
  let materialValid :=
    match material with
    | .constant tensor =>
      decide (tensor.b=tensor.c) && decide (0<tensor.a) &&
      decide (0<materialDeterminant tensor) && decide (InverseValid tensor) &&
      decide (0<constantMaterialCoercivity tensor)
    | .affine scalar =>
      decide (scalar.vertices=indices) && decide (0<scalar.lower) &&
      decide (scalar.lower≤min scalar.values.first (min scalar.values.second scalar.values.third)) &&
      decide (max scalar.values.first (max scalar.values.second scalar.values.third)≤scalar.upper)
  decide (0<determinant cell) &&
  decide (diameterSquared cell^2≤mesh.shapeRegularity^2*(determinant cell)^2) &&
  materialValid

/-- Length, index, duplicate-cell, used-vertex and per-cell numeric guards. -/
def meshNumericBool (mesh : Mesh) : Bool :=
  decide (0<mesh.elements.length) && decide (mesh.elements.length≤maxCells) &&
  decide (mesh.vertices.length≤maxVertices) &&
  decide (mesh.boundaries.length≤maxBoundaryRecords) &&
  decide (mesh.materials.length=mesh.elements.length) &&
  decide (0<mesh.shapeRegularity) &&
  mesh.elements.all (fun cell => CellIndices.inRange mesh.vertices.length cell && cell.distinct) &&
  noDup (mesh.elements.map CellIndices.key) &&
  (List.range mesh.vertices.length).all (fun vertex => mesh.elements.any fun cell =>
    cell.v0 == vertex || cell.v1 == vertex || cell.v2 == vertex) &&
  (mesh.elements.zip mesh.materials).all (fun pair => cellNumericBool mesh pair.1 pair.2)

def facetMultiplicityBool (mesh : Mesh) : Bool :=
  (meshFacets mesh).all fun facet =>
    let count := facetCount mesh (facetKey facet)
    count == 1 || count == 2

/-- Declared boundaries are unique and exactly cover singleton facets. -/
def boundaryShapeBool (mesh : Mesh) : Bool :=
  noDup (mesh.boundaries.map boundaryKey) &&
  mesh.boundaries.all (fun boundary => facetCount mesh (boundaryKey boundary) == 1) &&
  (meshFacets mesh).all (fun facet => facetCount mesh (facetKey facet) != 1 ||
    mesh.boundaries.any (fun boundary => boundaryKey boundary == facetKey facet))

def taggedVertices (mesh : Mesh) : List Nat :=
  (mesh.boundaries.filter fun boundary => boundary.kind == BoundaryKind.dirichlet).flatMap fun boundary =>
    [boundary.first,boundary.second]

/-- Dirichlet records are unique, range-checked, exactly cover tagged vertices,
and agree with the supplied P1 nodal candidate. -/
def candidateBool (model : Model) : Bool :=
  decide (model.dirichlet.length≤maxDirichletRecords) &&
  noDup (model.dirichlet.map DirichletRecord.vertex) &&
  model.dirichlet.all (fun record => record.vertex < model.candidate.length &&
    model.candidate[record.vertex]! == record.value &&
    (taggedVertices model.mesh).contains record.vertex) &&
  (taggedVertices model.mesh).all (fun vertex => model.dirichlet.any fun record =>
    record.vertex == vertex)

def fluxAt (offset : Vec2) (scale : ℚ) (point : Vec2) : Vec2 :=
  ⟨offset.x+scale*point.x,offset.y+scale*point.y⟩

/-- Unnormalised outward rotated-edge conormal on a cyclic positively oriented
cell edge.  Checking both endpoints retains the complete affine RT0 trace. -/
def rotatedTrace (p q : Vec2) (offset : Vec2) (scale : ℚ) : ℚ :=
  let flux := fluxAt offset scale p
  (q.y-p.y)*flux.x-(q.x-p.x)*flux.y

def facetTrace (mesh : Mesh) (_facet : Facet) (first second : Nat) (flux : Flux) : ℚ :=
  rotatedTrace mesh.vertices[first]! mesh.vertices[second]! flux.offset flux.scale

def interiorTraceBool (packet : Packet) : Bool :=
  let mesh := packet.model.mesh
  (meshFacets mesh).all fun facet =>
    if facetCount mesh (facetKey facet) == 2 then
      match neighbor? mesh facet with
      | some other =>
        let left := packet.flux[facet.cell]!
        let right := packet.flux[other.cell]!
        facetTrace mesh facet facet.first facet.second left +
          facetTrace mesh other other.first other.second right == 0 &&
        facetTrace mesh facet facet.second facet.first left +
          facetTrace mesh other other.second other.first right == 0
      | none => false
    else true

def neumannTraceBool (packet : Packet) : Bool :=
  let mesh := packet.model.mesh
  (meshFacets mesh).all fun facet =>
    match boundaryFor? mesh facet with
    | some boundary =>
      if boundary.kind == BoundaryKind.neumann then
        let flux := packet.flux[facet.cell]!
        facetTrace mesh facet facet.first facet.second flux == 0 &&
        facetTrace mesh facet facet.second facet.first flux == 0
      else true
    | none => true

def fluxBool (packet : Packet) : Bool :=
  (packet.model.loads.zip packet.flux).all (fun pair => 2*pair.2.scale == -pair.1) &&
  interiorTraceBool packet && neumannTraceBool packet

def dirichletFacet (mesh : Mesh) (facet : Facet) : Bool :=
  facetCount mesh (facetKey facet) == 1 &&
    match boundaryFor? mesh facet with
    | some boundary => boundary.kind == BoundaryKind.dirichlet
    | none => false

def linked (mesh : Mesh) (left right : Nat) : Bool :=
  (meshFacets mesh).any fun facet =>
    facet.cell == left && facetCount mesh (facetKey facet) == 2 &&
      match neighbor? mesh facet with
      | some other => other.cell == right
      | none => false

/-- Finite graph propagation from cells incident on Dirichlet facets.  After at
most one step per cell, every marked component must include every cell. -/
def propagate (mesh : Mesh) (marked : List Bool) : List Bool :=
  (List.range mesh.elements.length).map fun cell =>
    marked[cell]! || (List.range mesh.elements.length).any (fun other =>
      marked[other]! && linked mesh cell other)

def connectedCells (mesh : Mesh) : List Bool :=
  let initial := (List.range mesh.elements.length).map fun cell =>
    (meshFacets mesh).any (fun facet => facet.cell == cell && dirichletFacet mesh facet)
  (List.range mesh.elements.length).foldl (fun marked _ => propagate mesh marked) initial

def connectivityBool (mesh : Mesh) : Bool := (connectedCells mesh).all id

def NumericValid (packet : Packet) : Prop :=
  meshNumericBool packet.model.mesh = true ∧
  packet.model.loads.length = packet.model.mesh.elements.length ∧
  packet.model.candidate.length = packet.model.mesh.vertices.length ∧
  packet.flux.length = packet.model.mesh.elements.length ∧
  facetMultiplicityBool packet.model.mesh = true ∧
  boundaryShapeBool packet.model.mesh = true ∧
  candidateBool packet.model = true ∧
  fluxBool packet = true ∧ connectivityBool packet.model.mesh = true

def candidateGradient (model : Model) (indices : CellIndices) : Vec2 :=
  let cell := physicalCell model.mesh indices
  let jacobianDeterminant := determinant cell
  let first := model.candidate[indices.v1]!-model.candidate[indices.v0]!
  let second := model.candidate[indices.v2]!-model.candidate[indices.v0]!
  ⟨(first*(cell.p2.y-cell.p0.y)-second*(cell.p1.y-cell.p0.y))/jacobianDeterminant,
   (second*(cell.p1.x-cell.p0.x)-first*(cell.p2.x-cell.p0.x))/jacobianDeterminant⟩

def residualConstant (model : Model) (indices : CellIndices) (material : Mat2) (flux : Flux) : Vec2 :=
  let gradient := candidateGradient model indices
  ⟨flux.offset.x-(material.a*gradient.x+material.b*gradient.y),
   flux.offset.y-(material.c*gradient.x+material.d*gradient.y)⟩

def coordinateSum (cell : Cell) (axis : Vec2 → ℚ) : ℚ :=
  axis cell.p0+axis cell.p1+axis cell.p2

def coordinateProduct (cell : Cell) (left right : Vec2 → ℚ) : ℚ :=
  left cell.p0*right cell.p0+left cell.p1*right cell.p1+left cell.p2*right cell.p2

/-- One ordered component pair of `measure * integral (c+s*x)_i(c+s*x)_j`.
All four pairs are retained, including both anisotropic cross terms. -/
def residualPairMoment (cell : Cell) (scale : ℚ)
    (left right : Vec2 → ℚ) (constantLeft constantRight : ℚ) : ℚ :=
  let leftSum := coordinateSum cell left
  let rightSum := coordinateSum cell right
  let first := constantLeft*constantRight
  let cross := scale*(constantLeft*rightSum+constantRight*leftSum)/3
  let second := scale^2*(coordinateProduct cell left right+leftSum*rightSum)/12
  (determinant cell/2)*(first+cross+second)

def cellConstantResidualSquared (packet : Packet) (index : Nat) (material : Mat2) : ℚ :=
  let indices := packet.model.mesh.elements[index]!
  let cell := physicalCell packet.model.mesh indices
  let flux := packet.flux[index]!
  let constant := residualConstant packet.model indices material flux
  let inverse := materialInverse material
  let xx := residualPairMoment cell flux.scale Vec2.x Vec2.x constant.x constant.x
  let xy := residualPairMoment cell flux.scale Vec2.x Vec2.y constant.x constant.y
  let yx := residualPairMoment cell flux.scale Vec2.y Vec2.x constant.y constant.x
  let yy := residualPairMoment cell flux.scale Vec2.y Vec2.y constant.y constant.y
  inverse.a*xx+inverse.b*yx+inverse.c*xy+inverse.d*yy

def dotVec (left right : Vec2) : ℚ := left.x*right.x+left.y*right.y

/-- Vertex values of the affine residual `q-a(x)*grad(u_h)`. -/
def affineResidualAt (model : Model) (indices : CellIndices) (coefficient : ℚ)
    (flux : Flux) (point : Vec2) : Vec2 :=
  let gradient := candidateGradient model indices
  let q := fluxAt flux.offset flux.scale point
  ⟨q.x-coefficient*gradient.x,q.y-coefficient*gradient.y⟩

/-- The affine residual has an exact quadratic simplex moment. Division by the
checked lower vertex witness gives a rigorous upper bound for its variable
compliance energy; no rational-function integration is claimed. -/
def cellAffineResidualSquared (packet : Packet) (index : Nat) (scalar : AffineScalar) : ℚ :=
  let indices := packet.model.mesh.elements[index]!
  let cell := physicalCell packet.model.mesh indices
  let flux := packet.flux[index]!
  let r0 := affineResidualAt packet.model indices scalar.values.first flux cell.p0
  let r1 := affineResidualAt packet.model indices scalar.values.second flux cell.p1
  let r2 := affineResidualAt packet.model indices scalar.values.third flux cell.p2
  let sum := ⟨r0.x+r1.x+r2.x,r0.y+r1.y+r2.y⟩
  let vertexSquares := dotVec r0 r0+dotVec r1 r1+dotVec r2 r2
  (determinant cell/2)*((vertexSquares+dotVec sum sum)/12)/scalar.lower

def cellResidualSquared (packet : Packet) (index : Nat) : ℚ :=
  match packet.model.mesh.materials[index]! with
  | .constant material => cellConstantResidualSquared packet index material
  | .affine scalar => cellAffineResidualSquared packet index scalar

/-- Exact constant-tensor residual or affine-scalar majorant, summed over cells. -/
def residualSquared (packet : Packet) : ℚ :=
  ((List.range packet.model.mesh.elements.length).map fun index => cellResidualSquared packet index).sum

def materialApply (material : Mat2) (vector : Vec2) : Vec2 :=
  ⟨material.a*vector.x+material.b*vector.y,material.c*vector.x+material.d*vector.y⟩

/-- Affine scalar integration against a constant P1 gradient or energy dual uses
its exact simplex average, namely the mean of the three vertex coefficients. -/
def meanMaterialApply (material : Material) (vector : Vec2) : Vec2 :=
  match material with
  | .constant tensor => materialApply tensor vector
  | .affine scalar =>
    let mean := (scalar.values.first+scalar.values.second+scalar.values.third)/3
    ⟨mean*vector.x,mean*vector.y⟩

/-- Exact candidate contribution on one oriented triangle. -/
def cellQoiCenter (packet : Packet) (weights : List Vec2) (index : Nat) : ℚ :=
  let indices := packet.model.mesh.elements[index]!
  let cell := physicalCell packet.model.mesh indices
  let material := packet.model.mesh.materials[index]!
  (determinant cell/2)*dotVec weights[index]!
    (meanMaterialApply material (candidateGradient packet.model indices))

/-- Exact squared A-energy norm of the submitted cellwise constant dual. -/
def cellDualNormSquared (packet : Packet) (weights : List Vec2) (index : Nat) : ℚ :=
  let indices := packet.model.mesh.elements[index]!
  let cell := physicalCell packet.model.mesh indices
  let material := packet.model.mesh.materials[index]!
  (determinant cell/2)*dotVec weights[index]! (meanMaterialApply material weights[index]!)

/-- Offset plus the exact candidate integral; no value is accepted from JSON. -/
def qoiCenter (packet : Packet) : ℚ :=
  match packet.qoi with
  | none => 0
  | some qoi => qoi.offset+
    ((List.range packet.model.mesh.elements.length).map fun index =>
      cellQoiCenter packet qoi.weights index).sum

def dualNormSquared (packet : Packet) : ℚ :=
  match packet.qoi with
  | none => 0
  | some qoi =>
    ((List.range packet.model.mesh.elements.length).map fun index =>
      cellDualNormSquared packet qoi.weights index).sum

/-- These are finite rational witnesses only.  No continuum or dual-PDE claim
is introduced by this bounded replay profile. -/
def QoiValid (packet : Packet) : Prop :=
  match packet.qoi with
  | none => True
  | some qoi =>
    qoi.weights.length=packet.model.mesh.elements.length ∧
    0≤qoi.dualBound ∧ 0≤qoi.outputRadius ∧
    dualNormSquared packet≤qoi.dualBound^2 ∧
    qoi.dualBound*packet.energyRadius≤qoi.outputRadius

instance (packet : Packet) : Decidable (QoiValid packet) := by
  unfold QoiValid
  split <;> infer_instance

/-- Minimum per-cell exact inverse-entry-sum lower bound. -/
def meshCoercivity (mesh : Mesh) : ℚ :=
  match mesh.materials with
  | [] => 0
  | material::rest => rest.foldl (fun lower next => min lower (materialCoercivity next))
      (materialCoercivity material)

def FiniteValid (packet : Packet) : Prop :=
  NumericValid packet ∧ 0≤packet.energyRadius ∧ residualSquared packet≤packet.energyRadius^2 ∧
    QoiValid packet

instance (packet : Packet) : Decidable (FiniteValid packet) := by
  unfold FiniteValid NumericValid
  infer_instance

/-- The enclosure is around the recomputed candidate value, with the exact
submitted output radius.  It is not a continuum qualification theorem. -/
def QoIBound (packet : Packet) : Prop :=
  match packet.qoi with
  | none => True
  | some qoi =>
    qoiCenter packet-qoi.outputRadius≤qoiCenter packet ∧
    qoiCenter packet≤qoiCenter packet+qoi.outputRadius

theorem finite_qoi_bound {packet : Packet} (valid : FiniteValid packet) : QoIBound packet := by
  have qoiValid : QoiValid packet := valid.2.2.2
  cases h : packet.qoi with
  | none => simp [QoIBound,h]
  | some qoi =>
    unfold QoiValid at qoiValid
    rw [h] at qoiValid
    have nonnegative : 0≤qoi.outputRadius := qoiValid.2.2.1
    simp only [QoIBound,h]
    exact ⟨sub_le_self _ nonnegative,le_add_of_nonneg_right nonnegative⟩

theorem requested_residual_bound {packet : Packet} {requested : Request}
    (valid : FiniteValid packet) (widening : packet.energyRadius≤requested.energyRadius) :
    0≤requested.energyRadius ∧ residualSquared packet≤requested.energyRadius^2 := by
  have nonnegative : 0≤packet.energyRadius := valid.2.1
  have requestedNonnegative : 0≤requested.energyRadius := nonnegative.trans widening
  have squared : packet.energyRadius^2≤requested.energyRadius^2 := by
    simpa only [pow_two] using mul_le_mul widening widening nonnegative requestedNonnegative
  exact ⟨requestedNonnegative,valid.2.2.1.trans squared⟩

#print axioms SciCert.FEM.AnisotropicSource.finite_qoi_bound
#print axioms SciCert.FEM.AnisotropicSource.requested_residual_bound
end SciCert.FEM.AnisotropicSource
