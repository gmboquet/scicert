import GeneratedRoot
import UniqueAdjacency
namespace SciCert.Wire.Graph

/- Explicit cache DATA prevents query-arity expansion from moving table creation
   into each lookup. The builder is total; noinline affects execution only. The
   exact reference witness equality and all foundation axioms remain audited. -/
structure MemoTable (α : Type) where
  rows : List (Ref × α)
  fallback : Ref → α

@[noinline] def buildMemoTable {α : Type} (keys : List Ref) (f : Ref → α) : MemoTable α :=
  ⟨keys.map (fun r => (r,f r)),f⟩

def memoRead {α : Type} (table : MemoTable α) (r : Ref) : α :=
  match lookupWitness table.rows r with | some value => value | none => table.fallback r

private theorem lookup_member {α : Type} (keys : List Ref) (f : Ref → α) {r : Ref} (member : r ∈ keys) :
    lookupWitness (keys.map (fun r => (r,f r))) r=some (f r) := by
  induction keys with
  | nil => simp at member
  | cons head tail ih =>
    by_cases same : head=r
    · subst r; simp [lookupWitness]
    · have inside := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simpa only [List.map_cons,lookupWitness,if_neg same] using ih inside

private theorem lookup_absent {α : Type} (keys : List Ref) (f : Ref → α) {r : Ref} (absent : r ∉ keys) :
    lookupWitness (keys.map (fun r => (r,f r))) r=none := by
  induction keys with
  | nil => rfl
  | cons head tail ih =>
    have different : head ≠ r := by intro same; subst r; exact absent (by simp)
    have rest : r ∉ tail := fun member => absent (by simp [member])
    simpa only [List.map_cons,lookupWitness,if_neg different] using ih rest

theorem memoized_eq {α : Type} (keys : List Ref) (f : Ref → α) : memoRead (buildMemoTable keys f)=f := by
  funext r
  by_cases member : r ∈ keys
  · simp only [memoRead,buildMemoTable,lookup_member keys f member]
  · simp only [memoRead,buildMemoTable,lookup_absent keys f member]

def fuelMemoRank (keys : List Ref) (neighbors : Ref → Option (List Ref)) : Nat → MemoTable Nat
  | 0 => buildMemoTable keys (fun _ => 0)
  | fuel+1 =>
    let previous := fuelMemoRank keys neighbors fuel
    buildMemoTable keys (fun r => match neighbors r with
      | none => 0
      | some children => maximumRankFast (children.map (fun child => memoRead previous child+1)))

theorem fuelMemoRank_eq (keys : List Ref) (neighbors : Ref → Option (List Ref)) (fuel : Nat) :
    memoRead (fuelMemoRank keys neighbors fuel)=boundedRank neighbors fuel := by
  induction fuel with
  | zero => simp only [fuelMemoRank,memoized_eq]; rfl
  | succ fuel ih =>
    simp only [fuelMemoRank,memoized_eq,ih,maximumRankFast_eq]
    funext r
    simp only [boundedRank]
    cases neighbors r <;> rfl

def fuelMemoPaths (keys : List Ref) (present : Ref → Bool) (neighbors : Ref → Option (List Ref)) (target : Ref) : Nat → MemoTable (Option (List Ref))
  | 0 => buildMemoTable keys (fun start => if start=target ∧ present start=true then some [] else none)
  | fuel+1 =>
    let previous := fuelMemoPaths keys present neighbors target fuel
    buildMemoTable keys (fun start => if start=target ∧ present start=true then some [] else
      match neighbors start with | none => none | some children => firstPath (memoRead previous) children)

theorem fuelMemoPaths_eq (keys : List Ref) (present : Ref → Bool) (neighbors : Ref → Option (List Ref)) (target : Ref) (fuel : Nat) :
    memoRead (fuelMemoPaths keys present neighbors target fuel)=(fun start => findBoundedPath present neighbors fuel start target) := by
  induction fuel with
  | zero => simp only [fuelMemoPaths,memoized_eq]; rfl
  | succ fuel ih =>
    simp only [fuelMemoPaths,memoized_eq,ih]
    funext start
    simp only [findBoundedPath]
    by_cases done : start=target ∧ present start=true
    · simp only [if_pos done]
    · simp only [if_neg done]
      cases neighbors start <;> rfl

def generateRootWitnessFast (entries : List Entry) (root : Ref) : RootWitness :=
  let keys := entries.map entryRef
  let neighborTable := buildMemoTable keys (uniqueAdjacency (referenceNeighbors entries))
  let neighbors := memoRead neighborTable
  let pathTable := buildMemoTable keys (fun r => memoRead (fuelMemoPaths keys (referencePresent entries) neighbors r entries.length) root)
  let paths := memoRead pathTable
  let candidates := keys.filter (fun r => (paths r).isSome)
  let rankTable := fuelMemoRank candidates neighbors entries.length
  let ranks := memoRead rankTable
  let order := Canonical.sortSteps (fun a b => decide (ranks a ≤ ranks b)) candidates.length candidates
  ⟨order,order.map (fun r => (r,(paths r).getD [])),order.map (fun r => (r,ranks r))⟩

theorem generateRootWitnessFast_eq (entries : List Entry) (root : Ref) :
    generateRootWitnessFast entries root=generateRootWitness entries root := by
  simp only [generateRootWitnessFast,memoized_eq,fuelMemoPaths_eq,fuelMemoRank_eq,findBoundedPath_unique_eq,boundedRank_unique_eq,generateRootWitness,generatedOrder,reachableCandidates,generatedRank,discoverReferencePath]


theorem checkRoot_generated_fast {packet : Packet} {selector : RootSelector} {depth : Nat}
    (valid : AdmissibleRoot packet selector depth) :
    checkRoot packet selector (generateRootWitnessFast packet.objects selector.expected) depth=
      some (generatedOrder packet.objects selector.expected) := by
  rw [generateRootWitnessFast_eq]
  exact checkRoot_generated valid

theorem every_finite_root_dag_has_fast_witness {packet : Packet} {selector : RootSelector} (valid : RootDag packet selector) :
    checkRoot packet selector (generateRootWitnessFast packet.objects selector.expected) packet.objects.length=
      some (generatedOrder packet.objects selector.expected) :=
  checkRoot_generated_fast (rootDag_cardinality_depth valid)

#print axioms memoized_eq
#print axioms fuelMemoRank_eq
#print axioms fuelMemoPaths_eq
#print axioms generateRootWitnessFast_eq
#print axioms checkRoot_generated_fast
#print axioms every_finite_root_dag_has_fast_witness
end SciCert.Wire.Graph
