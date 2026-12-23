import BoundedPaths
namespace SciCert.Wire.Graph

/-- Independent syntax contract for every exact-shaped reference occurrence. -/
def ReferencesWellFormed (payload : Value) : Prop :=
  ∀ raw, ReferenceNode payload raw → ∃ r, raw=refValue r ∧ RefValid r

private theorem mapM_exists {α β : Type} (f : α → Option β) (values : List α)
    (all : ∀ value ∈ values, ∃ decoded, f value=some decoded) : ∃ decoded, values.mapM f=some decoded := by
  induction values with
  | nil => exact ⟨[],rfl⟩
  | cons head tail ih =>
    obtain ⟨value,first⟩ := all head (by simp)
    obtain ⟨rest,remaining⟩ := ih (fun x member => all x (by simp [member]))
    exact ⟨value::rest,by simp [first,remaining]⟩

theorem scanRefs_of_well_formed {payload : Value} (valid : ReferencesWellFormed payload) :
    ∃ refs, scanRefs payload=some refs := by
  apply mapM_exists decodeRef (referenceNodes payload)
  intro raw member
  obtain ⟨r,rfl,allowed⟩ := valid raw ((referenceNodes_iff _ _).mp member)
  exact ⟨r,decodeRef_complete r allowed⟩

theorem scanRefs_implies_well_formed {payload : Value} {refs : List Ref} (scanned : scanRefs payload=some refs) :
    ReferencesWellFormed payload := by
  intro raw occurs
  obtain ⟨r,member,same,valid⟩ := scanRefs_complete scanned raw occurs
  exact ⟨r,same,valid⟩

theorem walk_source_resolves {entries : List Entry} {a b : Ref} {n : Nat} (walk : Walk entries a b n) :
    ∃ entry, resolve entries a=some entry := by
  cases walk with
  | refl resolved => exact ⟨_,resolved⟩
  | step edge rest => obtain ⟨parent,resolved,occurs,valid⟩ := edge; exact ⟨parent,resolved⟩

theorem walk_target_resolves {entries : List Entry} {a b : Ref} {n : Nat} (walk : Walk entries a b n) :
    ∃ entry, resolve entries b=some entry := by
  induction walk with
  | refl resolved => exact ⟨_,resolved⟩
  | step edge rest ih => exact ih

theorem walk_append {entries : List Entry} {a b c : Ref} {n m : Nat}
    (first : Walk entries a b n) (second : Walk entries b c m) : Walk entries a c (n+m) := by
  induction first with
  | refl resolved => simpa only [Nat.zero_add] using second
  | step edge rest ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Walk.step edge (ih second)

def referencePresent (entries : List Entry) (r : Ref) : Bool := (resolve entries r).isSome

def referenceNeighbors (entries : List Entry) (r : Ref) : Option (List Ref) := do
  let parent ← resolve entries r
  scanRefs parent.object.payload

theorem referenceNeighbors_some {entries : List Entry} {r : Ref} {children : List Ref}
    (neighbors : referenceNeighbors entries r=some children) :
    ∃ parent, resolve entries r=some parent ∧ scanRefs parent.object.payload=some children := by
  unfold referenceNeighbors at neighbors
  cases resolved : resolve entries r with
  | none => simp [resolved] at neighbors
  | some parent => exact ⟨parent,rfl,by simpa [resolved] using neighbors⟩

theorem reference_source_present (entries : List Entry) (a b : Ref)
    (edge : SearchEdge (referenceNeighbors entries) a b) : referencePresent entries a=true := by
  obtain ⟨children,found,member⟩ := edge
  obtain ⟨parent,resolved,scanned⟩ := referenceNeighbors_some found
  simp [referencePresent,resolved]

theorem reference_present_recorded (entries : List Entry) (r : Ref) (present : referencePresent entries r=true) :
    r ∈ entries.map entryRef := by
  unfold referencePresent at present
  cases resolved : resolve entries r with
  | none => simp [resolved] at present
  | some entry =>
    obtain ⟨member,same⟩ := resolve_sound resolved
    exact List.mem_map.mpr ⟨entry,member,same⟩

theorem reference_search_edge {entries : List Entry} {a b : Ref}
    (edge : SearchEdge (referenceNeighbors entries) a b) : Edge entries a b := by
  obtain ⟨children,found,member⟩ := edge
  obtain ⟨parent,resolved,scanned⟩ := referenceNeighbors_some found
  have facts := scanRefs_sound scanned b member
  exact ⟨parent,resolved,facts.1,facts.2⟩

theorem reference_path_to_walk {entries : List Entry} {a b : Ref} {steps : List Ref}
    (path : VertexPath (SearchEdge (referenceNeighbors entries)) (fun r => referencePresent entries r=true) a steps b) :
    Walk entries a b steps.length := by
  induction path with
  | @done a present =>
    unfold referencePresent at present
    cases resolved : resolve entries a with
    | none => simp [resolved] at present
    | some entry => exact Walk.refl resolved
  | step edge rest ih => exact Walk.step (reference_search_edge edge) ih

def RootSyntax (entries : List Entry) (root : Ref) : Prop :=
  ∀ r n, Walk entries root r n → ∀ parent, resolve entries r=some parent → ReferencesWellFormed parent.object.payload

theorem walk_to_reference_path {entries : List Entry} {root a b : Ref} {prefixLength n : Nat}
    (syntaxValid : RootSyntax entries root) (prefixWalk : Walk entries root a prefixLength)
    (walk : Walk entries a b n) :
    ∃ steps, VertexPath (SearchEdge (referenceNeighbors entries)) (fun r => referencePresent entries r=true) a steps b ∧ steps.length=n := by
  induction walk generalizing prefixLength with
  | @refl r entry resolved => exact ⟨[],VertexPath.done (by simp [referencePresent,resolved]),rfl⟩
  | @step a via b n edge tail ih =>
    obtain ⟨parent,resolved,occurs,allowed⟩ := edge
    obtain ⟨refs,scanned⟩ := scanRefs_of_well_formed (syntaxValid a prefixLength prefixWalk parent resolved)
    obtain ⟨actual,member,same,valid⟩ := scanRefs_complete scanned (refValue via) occurs
    have equal : actual=via := (refValue_injective same).symm
    subst actual
    have found : referenceNeighbors entries a=some refs := by simp [referenceNeighbors,resolved,scanned]
    obtain ⟨viaEntry,viaResolved⟩ := walk_source_resolves tail
    have extended := walk_append prefixWalk (Walk.step ⟨parent,resolved,occurs,allowed⟩ (Walk.refl viaResolved))
    obtain ⟨steps,path,length⟩ := ih extended
    exact ⟨via::steps,VertexPath.step ⟨refs,found,member⟩ path,by simp [length]⟩

def discoverReferencePath (entries : List Entry) (root target : Ref) : Option (List Ref) :=
  findBoundedPath (referencePresent entries) (referenceNeighbors entries) entries.length root target

theorem discoverReferencePath_sound {entries : List Entry} {root target : Ref} {steps : List Ref}
    (found : discoverReferencePath entries root target=some steps) : Walk entries root target steps.length :=
  reference_path_to_walk (findBoundedPath_sound _ _ found)

theorem discoverReferencePath_complete {entries : List Entry} {root target : Ref} {n : Nat}
    (syntaxValid : RootSyntax entries root) (walk : Walk entries root target n) :
    ∃ steps, discoverReferencePath entries root target=some steps := by
  obtain ⟨entry,resolved⟩ := walk_source_resolves walk
  obtain ⟨steps,path,length⟩ := walk_to_reference_path syntaxValid (Walk.refl resolved) walk
  have found := findBoundedPath_complete_finite (referencePresent entries) (referenceNeighbors entries)
    (entries.map entryRef) (reference_source_present entries) (reference_present_recorded entries) path
  simpa only [List.length_map,discoverReferencePath] using found

theorem discoverReferencePath_iff_reachable {entries : List Entry} {root target : Ref}
    (syntaxValid : RootSyntax entries root) :
    (∃ steps, discoverReferencePath entries root target=some steps) ↔ ∃ n, Walk entries root target n :=
  ⟨fun ⟨steps,found⟩ => ⟨steps.length,discoverReferencePath_sound found⟩,
   fun ⟨_,walk⟩ => discoverReferencePath_complete syntaxValid walk⟩


theorem reference_path_follows {entries : List Entry} {start target : Ref} {steps : List Ref}
    (path : VertexPath (SearchEdge (referenceNeighbors entries)) (fun r => referencePresent entries r=true) start steps target) :
    followPath entries start steps=some target := by
  induction path with
  | @done r present =>
    unfold referencePresent at present
    cases resolved : resolve entries r with
    | none => simp [resolved] at present
    | some entry => simp [followPath,resolved]
  | @step a b c tail edge rest ih =>
    obtain ⟨children,found,member⟩ := edge
    obtain ⟨parent,resolved,scanned⟩ := referenceNeighbors_some found
    simpa [followPath,resolved,scanned,member] using ih

theorem discoverReferencePath_follows {entries : List Entry} {root target : Ref} {steps : List Ref}
    (found : discoverReferencePath entries root target=some steps) : followPath entries root steps=some target :=
  reference_path_follows (findBoundedPath_sound _ _ found)

#print axioms reference_path_follows
#print axioms discoverReferencePath_follows

#print axioms scanRefs_of_well_formed
#print axioms scanRefs_implies_well_formed
#print axioms walk_source_resolves
#print axioms walk_target_resolves
#print axioms walk_append
#print axioms referenceNeighbors_some
#print axioms reference_source_present
#print axioms reference_present_recorded
#print axioms reference_search_edge
#print axioms reference_path_to_walk
#print axioms walk_to_reference_path
#print axioms discoverReferencePath_sound
#print axioms discoverReferencePath_complete
#print axioms discoverReferencePath_iff_reachable
end SciCert.Wire.Graph
