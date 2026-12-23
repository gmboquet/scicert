import SciCert.Statistics.StagedContinuousAttainment

/-! Replay the published stage trace against a decoded study. Every
discovered path uses either its exact affine contradiction or its exact
support range and original child roster. -/
namespace SciCert.Statistics.StagedContinuousTrace

open SciCert.Wire SciCert.Wire.Fields
open AffineMeasurementOriginals (label?)
open AffineFeasibility (DualOK)
open StagedContinuousOriginals (Stage Trajectory)
open StagedContinuousStudy (Band NamedRow Roster World)
open StagedContinuousCell (Support)
open StagedContinuousPhases (Covers FitsNamed Leaf PhaseProbe WorldProbes branchRows choices
  leaf_covers leaf_retains_prior)
open StagedContinuousProjection (Attains CellReport readSupport readWeights)
open StagedContinuousCandidate (readCell)
open StagedContinuousPhysical (LinkedCell linkCell)
open StagedContinuousAttainment (PhysicalAttains cell_encloses cell_attains_exactly)

private abbrev Prefix := List String

private structure PhaseEntry where
  probe : List String
  age : Band
  support : Value
  children : List String

private structure Trace where
  phases : List (Prefix × PhaseEntry)
  pruned : List (Prefix × Value)

private def readPrefix (fitted : List String) (entry : List (String × Value)) : Option Prefix := do
  let channels ← field? entry "channel_stages"
  let .object keys := channels | none
  let seen := fitted.take keys.length
  let stages ← object? seen channels
  let order ← seen.mapM fun name => do label? (← field? stages name)
  match ← field? entry "target_stage" with
  | .null => if order.isEmpty then some [] else none
  | raw => do return (← label? raw) :: order

private def readTrace (fitted : List String) (phases pruned : Value) : Option Trace := do
  let schedule ← array? (fun entry => do
    let fields ← object? ["target_stage", "channel_stages", "probe", "age_seconds",
      "age_extrema", "admissible_stages"] entry
    let path ← readPrefix fitted fields
    let probe ← array? label? (← field? fields "probe")
    let .array [lower, upper] ← field? fields "age_seconds" | none
    let lo ← rational? 32768 lower
    let hi ← rational? 32768 upper
    guard (lo ≤ hi)
    let support ← field? fields "age_extrema"
    let children ← array? label? (← field? fields "admissible_stages")
    return (path, PhaseEntry.mk probe (lo, hi) support children)) phases
  let exclusions ← array? (fun entry => do
    let fields ← object? ["target_stage", "channel_stages", "contradiction"] entry
    let path ← readPrefix fitted fields
    guard (!path.isEmpty)
    return (path, ← field? fields "contradiction")) pruned
  let cut := exclusions.map Prod.fst
  guard ((schedule.map Prod.fst).Nodup ∧ cut.Nodup)
  return ⟨schedule, exclusions⟩

private structure Footprint where
  phases : List Prefix
  pruned : List Prefix

private def Footprint.append (a b : Footprint) : Footprint :=
  ⟨a.phases ++ b.phases, a.pruned ++ b.pruned⟩

private def CheckBranch (d : Nat) (trajectory : Trajectory) (probes : List PhaseProbe)
    (path : Prefix) (rows : List NamedRow) (leaves : List Leaf) : Prop :=
  (leaves = [] ∧ ∃ weights, DualOK d (rows.map NamedRow.row) weights) ∨
    Covers d trajectory probes path rows leaves

private structure Child (d : Nat) (trajectory : Trajectory) (rest : List PhaseProbe)
    (path : Prefix) (rows : List NamedRow) where
  leaves : List Leaf
  checked : CheckBranch d trajectory rest path rows leaves
  footprint : Footprint

private structure Children (d : Nat) (trajectory : Trajectory) (rest : List PhaseProbe)
    (path : Prefix) (rowsFor : Stage → List NamedRow) (stages : List Stage) where
  branches : List (Stage × List Leaf)
  order : branches.map Prod.fst = stages
  checked : ∀ entry ∈ branches,
    CheckBranch d trajectory rest (path ++ [entry.1.name]) (rowsFor entry.1) entry.2
  footprint : Footprint

private def readChildren {d : Nat} {trajectory : Trajectory} {rest : List PhaseProbe}
    {path : Prefix} {rowsFor : Stage → List NamedRow}
    (next : (stage : Stage) → Option (Child d trajectory rest (path ++ [stage.name]) (rowsFor stage))) :
    (stages : List Stage) → Option (Children d trajectory rest path rowsFor stages)
  | [] => some ⟨[], rfl, by simp, ⟨[], []⟩⟩
  | stage :: stages => do
    let first ← next stage
    let tail ← readChildren next stages
    return ⟨(stage, first.leaves) :: tail.branches,
      by simp only [List.map_cons, tail.order],
      by
        intro entry h
        rcases List.mem_cons.mp h with rfl | later
        · exact first.checked
        · exact tail.checked entry later,
      first.footprint.append tail.footprint⟩

private structure Partition (d : Nat) (trajectory : Trajectory) (probes : List PhaseProbe)
    (path : Prefix) (rows : List NamedRow) where
  leaves : List Leaf
  coverage : Covers d trajectory probes path rows leaves
  footprint : Footprint

private def partition (axes : List String) (trajectory : Trajectory) (trace : Trace) :
    (probes : List PhaseProbe) → (path : Prefix) → (rows : List NamedRow) →
    Option (Partition axes.length trajectory probes path rows)
  | [], path, rows => some ⟨[⟨path, rows⟩], rfl, ⟨[], []⟩⟩
  | probe :: rest, path, rows => do
    let info ← trace.phases.lookup path
    guard ("phase" :: info.probe = probe.role)
    let support ← readSupport axes rows info.support
    let age := support.band probe.probe.age
    guard (age = info.age)
    let selected := choices trajectory age
    guard (selected.map Stage.name = info.children)
    if valid : support.Checked axes.length (rows.map NamedRow.row) probe.probe.age ∧
        trajectory.start ≤ age.1 ∧ age.2 ≤ trajectory.finish then
      let childRows := branchRows axes.length trajectory probe age rows
      let branches ← readChildren (d := axes.length) (trajectory := trajectory) (rest := rest)
        (rowsFor := childRows) (path := path) (fun stage => do
          let child := path ++ [stage.name]
          let childPrior := childRows stage
          match trace.pruned.lookup child with
          | none =>
            let next ← partition axes trajectory trace rest child childPrior
            return ⟨next.leaves, Or.inr next.coverage, next.footprint⟩
          | some rejected =>
            let weights ← readWeights childPrior rejected
            if checked : DualOK axes.length (childPrior.map NamedRow.row) weights then
              return ⟨[], Or.inl ⟨rfl, weights, checked⟩, ⟨[], [child]⟩⟩
            else none) selected
      let leaves := branches.branches.flatMap Prod.snd
      let coverage : Covers axes.length trajectory (probe :: rest) path rows leaves := by
        rw [Covers]
        exact ⟨support, branches.branches, valid.1, valid.2.1, valid.2.2, branches.order, rfl,
          branches.checked⟩
      return ⟨leaves, coverage, ⟨path :: branches.footprint.phases, branches.footprint.pruned⟩⟩
    else none

structure CheckedLeaf (world : World) where
  leaf : Leaf
  cell : LinkedCell world leaf

def CheckedLeaf.report {world : World} (leaf : CheckedLeaf world) : CellReport :=
  leaf.cell.verified.cell.report

def CheckedLeaf.exact {world : World} (leaf : CheckedLeaf world) : Bool :=
  leaf.cell.verified.cell.exact (world.trajectory.dimension + 1)

private def readLeaves (roster : Roster) (world : World) :
    (leaves : List Leaf) → List Value →
      Option { checked : List (CheckedLeaf world) // checked.map CheckedLeaf.leaf = leaves }
  | [], [] => some ⟨[], rfl⟩
  | leaf :: rest, raw :: rows => do
    let cell ← readCell roster world leaf raw
    let linked ← linkCell world leaf cell
    let checked ← readLeaves roster world rest rows
    return ⟨⟨leaf, linked⟩ :: checked.val, by simp only [List.map_cons, checked.property]⟩
  | _, _ => none

structure WorldTrace (roster : Roster) (world : World) (prior : List NamedRow) where
  dimension : world.trajectory.dimension = roster.axes.length
  leaves : List Leaf
  coverage : Covers (world.trajectory.dimension + 1) world.trajectory (WorldProbes world) [] prior leaves
  checked : List (CheckedLeaf world)
  rosterMatches : checked.map CheckedLeaf.leaf = leaves

theorem WorldTrace.projectionDimension {roster : Roster} {world : World} {prior : List NamedRow}
    (trace : WorldTrace roster world prior) :
    world.trajectory.dimension + 1 = roster.projectionAxes.length := by
  simp [Roster.projectionAxes, trace.dimension]

def readWorld (roster : Roster) (world : World) (prior : List NamedRow) (raw pruned : Value) :
    Option (WorldTrace roster world prior) := do
  let fields ← object? ["phase_coverage", "cells"] raw
  let axes := roster.projectionAxes
  let trace ← readTrace (world.fitted.map Prod.fst) (← field? fields "phase_coverage") pruned
  let plan ← partition axes world.trajectory trace (WorldProbes world) [] prior
  guard (plan.footprint.phases.Perm (trace.phases.map Prod.fst) ∧
    plan.footprint.pruned.Perm (trace.pruned.map Prod.fst))
  let .array records ← field? fields "cells" | none
  let cells ← readLeaves roster world plan.leaves records
  if dimension : world.trajectory.dimension = roster.axes.length then
    have same : world.trajectory.dimension + 1 = axes.length := by
      simp [axes, Roster.projectionAxes, dimension]
    have coverage : Covers (world.trajectory.dimension + 1) world.trajectory (WorldProbes world)
        [] prior plan.leaves := by
      rw [same]
      exact plan.coverage
    return ⟨dimension, plan.leaves, coverage, cells.val, cells.property⟩
  else none

def AffineAttains {roster : Roster} {world : World} {prior : List NamedRow}
    (trace : WorldTrace roster world prior) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ cell ∈ trace.checked, Attains (d := world.trajectory.dimension + 1)
    (cell.report.rows conditioned) cell.report.objective y

theorem world_encloses {roster : Roster} {world : World} {prior : List NamedRow}
    (trace : WorldTrace roster world prior) (conditioned : Bool) (y : ℝ) :
    PhysicalAttains world prior conditioned y → AffineAttains trace conditioned y := by
  rintro ⟨x, available, target, readings⟩
  obtain ⟨leaf, member, within⟩ := leaf_covers trace.coverage available
  rw [← trace.rosterMatches] at member
  obtain ⟨cell, covered, rfl⟩ := List.mem_map.mp member
  exact ⟨cell, covered, cell_encloses cell.cell conditioned y ⟨x, within, target, readings⟩⟩

theorem world_attains_exactly {roster : Roster} {world : World} {prior : List NamedRow}
    (trace : WorldTrace roster world prior) (conditioned : Bool) (y : ℝ)
    (exactWorld : ∀ leaf ∈ trace.checked, leaf.exact = true) :
    AffineAttains trace conditioned y ↔ PhysicalAttains world prior conditioned y := by
  refine ⟨?_, world_encloses trace conditioned y⟩
  rintro ⟨cell, member, affine⟩
  obtain ⟨x, cellFits, target, readings⟩ :=
    (cell_attains_exactly cell.cell conditioned y (exactWorld cell member)).mp affine
  have leafMember : cell.leaf ∈ trace.leaves := by
    rw [← trace.rosterMatches]
    exact List.mem_map.mpr ⟨cell, member, rfl⟩
  exact ⟨x, fun row enrolled => cellFits row (leaf_retains_prior trace.coverage leafMember enrolled),
    target, readings⟩

#print axioms world_encloses
#print axioms world_attains_exactly
end SciCert.Statistics.StagedContinuousTrace
