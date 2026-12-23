import SciCert.UQ.CalibrationMixtureFamily

/-! Attainable posterior ranges for one registered probability. Two positive
generators whose reported bands bracket a value suffice. The mixture weights
can depend on the common realized physical likelihoods. -/
namespace SciCert.UQ.CalibrationMixtureAttainment

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open CalibratedPosteriorMixture (WorldId)
open CalibrationMixturePosterior (Registration Row RowBounds trueMass)
open CalibrationMixtureFamily (GenView Generators Registered generators generator Mixture
  mixedPart mixedMass numerator)
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains)
open ConvexEvidence (average vertex)
open scoped BigOperators

inductive Selector where
  | target
  | calibration (name : String)
  | world (name : String)
  | joint (calibration world : String)
  deriving DecidableEq

private def fields (req : Value) := do
  let fs ← object? ["format","protocol_digest","target_id","steps","law","joint_priors","event",
    "withheld_channels","prior_family","probability_range_query"] req
  literal? "scicert-coupled-calibration-mixture-posterior-request/3" (← field? fs "format")
  return fs

def readQuery (req : Value) : Option Selector := do
  let fs ← fields req
  let selector ← field? fs "probability_range_query"
  let .object keys := selector | none
  match ← field? keys "quantity" with
  | .string "target_event" =>
    let _ ← object? ["quantity"] selector
    return .target
  | .string "calibration" =>
    let _ ← object? ["quantity","calibration"] selector
    return .calibration (← AffineMeasurementOriginals.label? (← field? keys "calibration"))
  | .string "world" =>
    let _ ← object? ["quantity","world"] selector
    return .world (← AffineMeasurementOriginals.label? (← field? keys "world"))
  | .string "joint" =>
    let _ ← object? ["quantity","calibration","world"] selector
    return .joint (← AffineMeasurementOriginals.label? (← field? keys "calibration"))
      (← AffineMeasurementOriginals.label? (← field? keys "world"))
  | _ => none

/-- Obtain sorted nested event/prior tables from the existing original /2 decoder. -/
def baseRequest (req : Value) : Option Value := do
  let fs ← fields req
  let _ ← readQuery req
  let rest := fs.filter (fun kv => kv.1 != "format" && kv.1 != "probability_range_query")
  let parent := Value.object (("format",.string "scicert-coupled-calibration-mixture-posterior-request/2") :: rest)
  let .object child ← CalibrationMixtureFamily.baseRequest parent | none
  let tail := child.filter (fun kv => kv.1 != "format")
  return .object (([("format",Value.string "scicert-coupled-calibration-mixture-posterior-request/2"),
    ("prior_family",Value.string "convex-hull-of-joint-priors/v1")] ++ tail).mergeSort (fun a b => a.1 ≤ b.1))

def selector : CalibrationMixtureFamily.Quantity → Selector
  | .target => .target
  | .calibration c => .calibration c
  | .world w => .world w
  | .joint r => .joint r.key.1 r.key.2

private def registered? (q : Registration) (rows : List Row) (k : CalibrationMixtureFamily.Quantity) : Decidable (Registered q rows k) := by
  cases k <;> unfold Registered <;> infer_instance

def quantity? (q : Registration) (rows : List Row) (s : Selector) : Option CalibrationMixtureFamily.Quantity := do
  let candidate : Option CalibrationMixtureFamily.Quantity := match s with
    | .target => some .target
    | .calibration c => some (.calibration c)
    | .world w => some (.world w)
    | .joint c w => (rows.find? fun r => r.key == (c,w)).map CalibrationMixtureFamily.Quantity.joint
  let k ← candidate
  letI := registered? q rows k
  if s = selector k ∧ Registered q rows k then return k else none

private theorem quantity_registered (q : Registration) (rows : List Row) (s : Selector) (k : CalibrationMixtureFamily.Quantity)
    (h : quantity? q rows s = some k) : s = selector k ∧ Registered q rows k := by
  unfold quantity? at h
  obtain ⟨v,_,accepted⟩ := Option.bind_eq_some_iff.mp h
  letI := registered? q rows v
  change (if s = selector v ∧ Registered q rows v then some v else none) = some k at accepted
  split at accepted
  · rename_i proof
    exact (Option.some.inj accepted) ▸ proof
  · cases accepted

def selectedValue (s : Selector) (v : GenView) : Option Band :=
  match s with
  | .target => v.target
  | .calibration k => v.calibrations.bind (fun xs => xs.lookup k)
  | .world k => v.worlds.bind (fun xs => xs.lookup k)
  | .joint c w => v.joint.bind (fun xs => xs.lookup (c,w))

private theorem selected_value (k : CalibrationMixtureFamily.Quantity) (v : GenView) :
    selectedValue (selector k) v = v.atQuantity k := by cases k <;> rfl

abbrev Anchor := String × Band
abbrev Ends := Anchor × Anchor

def anchor (s : Selector) (g : String × GenView) : Option Anchor := do
  guard (g.2.status = "BOUNDED" ∧ 0 < g.2.evidence.1)
  return (g.1,← selectedValue s g.2)

/-- First lexical generator on ties. The lower witness has the smallest upper
bound; the upper witness has the largest lower bound. -/
private def earlierLow (x y : Anchor) : Prop := x.2.2 < y.2.2 ∨ (x.2.2 = y.2.2 ∧ x.1 ≤ y.1)
private def earlierHigh (x y : Anchor) : Prop := y.2.1 < x.2.1 ∨ (x.2.1 = y.2.1 ∧ x.1 ≤ y.1)
private instance (x y : Anchor) : Decidable (earlierLow x y) := by unfold earlierLow; infer_instance
private instance (x y : Anchor) : Decidable (earlierHigh x y) := by unfold earlierHigh; infer_instance

private def extremes : List Anchor → Option Ends
  | [] => none
  | x :: xs => some (match extremes xs with
    | none => (x,x)
    | some (l,h) => (if earlierLow x l then x else l,if earlierHigh x h then x else h))

private def bracket (gs : Generators) (s : Selector) : Option Ends := do
  let ends ← extremes (gs.filterMap (anchor s))
  guard (ends.1.2.2 ≤ ends.2.2.1)
  return ends

private theorem extremes_members {xs : List Anchor} {ends : Ends} (h : extremes xs = some ends) :
    ends.1 ∈ xs ∧ ends.2 ∈ xs := by
  induction xs generalizing ends with
  | nil => cases h
  | cons x xs ih =>
    cases tail : extremes xs with
    | none =>
      have eq : (x,x) = ends := by simpa [extremes,tail] using h
      simp [← eq]
    | some pair =>
      obtain ⟨l,u⟩ := pair
      obtain ⟨hl,hu⟩ := ih tail
      have eq : (if earlierLow x l then x else l,if earlierHigh x u then x else u) = ends := by
        simpa [extremes,tail] using h
      rw [← eq]
      constructor
      · change (if earlierLow x l then x else l) ∈ x :: xs
        split <;> simp_all
      · change (if earlierHigh x u then x else u) ∈ x :: xs
        split <;> simp_all

private theorem bracket_members {gs : Generators} {s : Selector} {ends : Ends} (h : bracket gs s = some ends) :
    ends.1 ∈ gs.filterMap (anchor s) ∧ ends.2 ∈ gs.filterMap (anchor s) := by
  obtain ⟨pair,selected,returned⟩ := Option.bind_eq_some_iff.mp h
  by_cases pass : pair.1.2.2 ≤ pair.2.2.1
  · have eq : pair = ends := by simpa [guard,pass] using returned
    exact eq ▸ extremes_members selected
  · simp [guard,pass] at returned

structure Report where
  lower : Option Band
  upper : Option Band
  lowerWitness : Option String
  upperWitness : Option String
  exact : Bool
  status : String
  deriving DecidableEq

def compute (gs : Generators) (s : Selector) : Report :=
  let points := bracket gs s
  let lower := points.map (fun p => (p.1.2.2,p.2.2.1))
  let upper := CalibrationMixtureFamily.conditional gs (selectedValue s)
  let empty := CalibrationMixtureFamily.allZero gs
  let exact := empty || (lower.isSome && lower == upper)
  let status := if empty then "zero-evidence" else if exact then "exact"
    else if CalibrationMixtureFamily.hasPositive gs then "bounded" else "positivity-unresolved"
  ⟨lower,upper,points.map (fun p => p.1.1),points.map (fun p => p.2.1),exact,status⟩

def covered (bounds : Option Band) (x : ℝ) : Prop := ∃ band, bounds = some band ∧ Contains band x

noncomputable section

def Attainable (q : Registration) (rows : List Row) (e a : WorldId → ℝ) (k : CalibrationMixtureFamily.Quantity) (x : ℝ) : Prop :=
  ∃ p : Mixture q, 0 < mixedMass rows p e ∧ mixedPart rows p e a k / mixedMass rows p e = x

def Witness (q : Registration) (rows : List Row) (e a : WorldId → ℝ) (k : CalibrationMixtureFamily.Quantity)
    (name : String) (edge : ℚ) (lower : Bool) : Prop :=
  ∃ i : Fin q.priors.length, (q.priors.get i).1 = name ∧
    let p := (q.priors.get i).2
    let z := trueMass rows p e
    let value := numerator rows p e a k / z
    (generator q rows p).status = "BOUNDED" ∧ 0 < z ∧
      (if lower then value ≤ (edge : ℝ) else (edge : ℝ) ≤ value)

/-- Universal over the shared original likelihood masses. A mixture attaining
a specified probability is allowed to depend on those physical masses. -/
structure Conclusions (q : Registration) (rows : List Row) (e a b : WorldId → ℝ)
    (s : Selector) (k : CalibrationMixtureFamily.Quantity) : Prop where
  registration : s = selector k ∧ Registered q rows k
  endpoints : ∀ lo hi left right, let r := compute (generators q rows) s
    r.lower = some (lo,hi) → r.lowerWitness = some left → r.upperWitness = some right →
    Witness q rows e a k left lo true ∧ Witness q rows e a k right hi false
  lower : ∀ x, covered (compute (generators q rows) s).lower x → Attainable q rows e a k x
  upper : ∀ x, Attainable q rows e a k x → covered (compute (generators q rows) s).upper x
  exact : (compute (generators q rows) s).exact = true →
    ∀ x, Attainable q rows e a k x ↔ covered (compute (generators q rows) s).lower x
  zero : CalibrationMixtureFamily.allZero (generators q rows) = true → ∀ x, ¬ Attainable q rows e a k x

private theorem gen_member (q : Registration) (rows : List Row) (i : Fin q.priors.length) :
    ((q.priors.get i).1,generator q rows (q.priors.get i).2) ∈ generators q rows :=
  List.mem_map.mpr ⟨q.priors.get i,List.get_mem q.priors i,by cases q.priors.get i; rfl⟩

private theorem recovered_anchor (q : Registration) (rows : List Row) (e a b : WorldId → ℝ)
    (proof : CalibrationMixtureFamily.Conclusions q rows e a b) (k : CalibrationMixtureFamily.Quantity) (admitted : Registered q rows k)
    (item : Anchor) (present : item ∈ (generators q rows).filterMap (anchor (selector k))) :
    ∃ i : Fin q.priors.length, (q.priors.get i).1 = item.1 ∧
      let p := (q.priors.get i).2
      (generator q rows p).status = "BOUNDED" ∧ 0 < trueMass rows p e ∧
        Contains item.2 (numerator rows p e a k / trueMass rows p e) := by
  obtain ⟨g,member,hit⟩ := List.mem_filterMap.mp present
  obtain ⟨prior,adopted,same⟩ := List.mem_map.mp member
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp adopted
  let v := generator q rows (q.priors.get i).2
  have hsource : ((q.priors.get i).1,v) = g := by
    dsimp only [v]
    rw [hi]
    cases prior
    exact same
  rw [← hsource] at hit
  have ok : v.status = "BOUNDED" ∧ 0 < v.evidence.1 := by
    by_contra no
    simp [anchor,guard,no] at hit
  cases picked : selectedValue (selector k) v with
  | none => simp [anchor,guard,ok,picked] at hit
  | some band =>
    have eq : ((q.priors.get i).1,band) = item := by simpa [anchor,guard,ok,picked] using hit
    have one := proof.generator_band i k admitted
    have positive := one.1.positive_of_lower ok.2
    obtain ⟨reported,chosen,inside⟩ := one.2.2 positive
    rw [selected_value,chosen] at picked
    have equal := Option.some.inj picked
    exact ⟨i,congrArg Prod.fst eq,ok.1,positive,by simpa only [← eq,← equal] using inside⟩

/-- A positive mixture has an actual positive generator. Its posterior average
uses zero weight on any generator whose evidence vanishes, including generators
whose published conditional enclosure assumed a positive normalizer. -/
private theorem upper_projection (q : Registration) (rows : List Row) (e a b : WorldId → ℝ)
    (proof : CalibrationMixtureFamily.Conclusions q rows e a b) (k : CalibrationMixtureFamily.Quantity) (admitted : Registered q rows k)
    (p : Mixture q) (positive : 0 < mixedMass rows p e) :
    covered (compute (generators q rows) (selector k)).upper (mixedPart rows p e a k / mixedMass rows p e) := by
  let gs := generators q rows
  let z := fun i : Fin q.priors.length => trueMass rows (q.priors.get i).2 e
  let n := fun i : Fin q.priors.length => numerator rows (q.priors.get i).2 e a k
  let bands := gs.filterMap (fun g => selectedValue (selector k) g.2)
  have atPositive i (hz : 0 < z i) : ∃ small ∈ bands, Contains small (n i / z i) := by
    obtain ⟨small,hv,inside⟩ := (proof.generator_band i k admitted).2.2 hz
    exact ⟨small,List.mem_filterMap.mpr ⟨_,gen_member q rows i,(selected_value k _).trans hv⟩,inside⟩
  obtain ⟨j,_,positiveJ⟩ := (proof.positive p).mp positive
  obtain ⟨small,member,_⟩ := atPositive j positiveJ
  obtain ⟨band,run⟩ : ∃ band, CalibratedPosteriorStudy.hull? bands = some band := by
    cases hb : bands with
    | nil => simp [hb] at member
    | cons head tail => exact ⟨_,rfl⟩
  have vertexBound i (answered : 0 < z i) : Contains band (n i / z i) := by
    obtain ⟨s,hs,inside⟩ := atPositive i answered
    exact CalibratedPosteriorStudy.hull_contains run hs _ inside
  have zn i : 0 ≤ z i := by
    have h := (proof.generator_band i k admitted).1
    exact (show (0:ℝ) ≤ ((generator q rows (q.priors.get i).2).evidence.1 : ℝ) by
      exact_mod_cast h.nonnegative).trans h.lower
  let w := ConvexEvidence.posteriorWeights p z zn positive
  let ratio := fun i => if 0 < z i then n i / z i else n j / z j
  have contained : Contains band (average w ratio) := ConvexEvidence.average_contains w ratio band (by
    intro i
    by_cases active : 0 < z i
    · simpa only [ratio,if_pos active] using vertexBound i active
    · simpa only [ratio,if_neg active] using vertexBound j positiveJ)
  refine ⟨band,run,?_⟩
  have mean := proof.posterior_average p k admitted positive
  rw [mean]
  have same : (∑ i, (p.value i * z i / mixedMass rows p e) * (n i / z i)) = average w ratio := by
    apply Finset.sum_congr rfl
    intro i _
    change p.value i * z i / mixedMass rows p e * (n i / z i) =
      (p.value i * z i / mixedMass rows p e) * ratio i
    by_cases active : 0 < z i
    · simp only [ratio,if_pos active]
    · have empty := le_antisymm (le_of_not_gt active) (zn i)
      simp only [empty,mul_zero,zero_div,zero_mul]
  exact same.symm ▸ contained

theorem sound (q : Registration) (rows : List Row) (ok : CalibrationMixtureFamily.checks q rows = true)
    (e a b : WorldId → ℝ) (bounds : RowBounds rows e a b) (s : Selector) (k : CalibrationMixtureFamily.Quantity)
    (selected : quantity? q rows s = some k) : Conclusions q rows e a b s k := by
  obtain ⟨same,admitted⟩ := quantity_registered q rows s k selected
  subst s
  let gs := generators q rows
  let sel := selector k
  let z := fun i : Fin q.priors.length => trueMass rows (q.priors.get i).2 e
  let n := fun i : Fin q.priors.length => numerator rows (q.priors.get i).2 e a k
  have physical := CalibrationMixtureFamily.sound q rows ok e a b bounds
  have endpoints (pair : Ends) (cut : bracket gs sel = some pair) :
      Witness q rows e a k pair.1.1 pair.1.2.2 true ∧ Witness q rows e a k pair.2.1 pair.2.2.1 false := by
    obtain ⟨first,last⟩ := bracket_members cut
    obtain ⟨i,ni,si,zi,within⟩ := recovered_anchor q rows e a b physical k admitted pair.1 first
    obtain ⟨j,nj,sj,zj,within'⟩ := recovered_anchor q rows e a b physical k admitted pair.2 last
    exact ⟨⟨i,ni,si,zi,within.2⟩,⟨j,nj,sj,zj,within'.1⟩⟩
  have lower (x) (inBand : covered (compute gs sel).lower x) : Attainable q rows e a k x := by
    obtain ⟨band,published,inside⟩ := inBand
    obtain ⟨pair,cut,interval⟩ := Option.map_eq_some_iff.mp published
    obtain ⟨left,right⟩ := endpoints pair cut
    obtain ⟨i,_,_,zi,lower⟩ := left
    obtain ⟨j,_,_,zj,upper⟩ := right
    have point : Contains (pair.1.2.2,pair.2.2.1) x := interval.symm ▸ inside
    exact ConvexEvidence.attain_between n z i j zi zj x (le_trans lower point.1) (le_trans point.2 upper)
  have upper (x) (actual : Attainable q rows e a k x) : covered (compute gs sel).upper x := by
    obtain ⟨p,positive,rfl⟩ := actual
    exact upper_projection q rows e a b physical k admitted p positive
  have empty (all : CalibrationMixtureFamily.allZero gs = true) (x) (actual : Attainable q rows e a k x) : False := by
    obtain ⟨p,positive,_⟩ := actual
    have zero i : z i = 0 := (physical.generator_band i k admitted).1.zero_of_upper (of_decide_eq_true
      (List.all_eq_true.mp all _ (gen_member q rows i)))
    obtain ⟨i,_,hi⟩ := (physical.positive p).mp positive
    exact hi.ne' (zero i)
  refine ⟨⟨rfl,admitted⟩,?_,lower,upper,?_,empty⟩
  · intro lo hi left right report published first last
    dsimp only [report] at published first last
    obtain ⟨pair,cut,interval⟩ := Option.map_eq_some_iff.mp published
    have namedLeft : pair.1.1 = left := by simpa only [compute,cut,Option.map_some,Option.some.injEq] using first
    have namedRight : pair.2.1 = right := by simpa only [compute,cut,Option.map_some,Option.some.injEq] using last
    obtain ⟨l,u⟩ := Prod.mk.inj interval
    simpa only [namedLeft,namedRight,l,u] using endpoints pair cut
  · intro exactness x
    refine ⟨?_,lower x⟩
    intro found
    by_cases isZero : CalibrationMixtureFamily.allZero gs = true
    · exact False.elim (empty isZero x found)
    · have eq : (compute gs sel).lower = (compute gs sel).upper := by
        have off : CalibrationMixtureFamily.allZero gs = false := by
          cases h : CalibrationMixtureFamily.allZero gs
          · rfl
          · exact False.elim (isZero h)
        change (CalibrationMixtureFamily.allZero gs || ((compute gs sel).lower.isSome &&
          (compute gs sel).lower == (compute gs sel).upper)) = true at exactness
        rw [off,Bool.false_or] at exactness
        exact eq_of_beq (Bool.and_eq_true_iff.mp exactness).2
      rw [eq]
      exact upper x found

end
#print axioms sound
end SciCert.UQ.CalibrationMixtureAttainment
