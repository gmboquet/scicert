import SciCert.UQ.ConvexEvidence
import SciCert.UQ.CalibrationMixturePosterior

/-! Convex families of joint calibration/world priors. The physical integrals are shared
by every generator and every real convex combination. Only positive-evidence priors
define a posterior. An uncertain normalizer still permits a conditional enclosure. -/
namespace SciCert.UQ.CalibrationMixtureFamily

open SciCert.Wire SciCert.Wire.Fields
open CalibrationMixturePosterior (Registration Row RowBounds validRows trueMass weight)
open CalibratedPosteriorBounds
open CalibratedPosteriorMixture (WorldId Prior probability subtractEndpoints)
open AffinePolygonMoments (Band)
open ConvexEvidence (Combination average vertex)
open scoped BigOperators

/-- Canonicalize the three levels of the adopted joint prior table, retaining every literal. -/
private def orderedTable : Nat → Value → Option Value
  | 0, v => some v
  | depth+1, .object fs => do
    let items ← (fs.mergeSort fun a b => a.1 ≤ b.1).mapM fun (k,v) => do
      return (k, ← orderedTable depth v)
    return .object items
  | _+1, _ => none

def baseRequest (request : Value) : Option Value := do
  let q ← object? ["format","protocol_digest","target_id","steps","law","joint_priors","event",
    "withheld_channels","prior_family"] request
  literal? "scicert-coupled-calibration-mixture-posterior-request/2" (← field? q "format")
  literal? "convex-hull-of-joint-priors/v1" (← field? q "prior_family")
  let e ← object? ["lower","upper"] (← field? q "event")
  return .object [("event",.object [("lower",← field? e "lower"),("upper",← field? e "upper")]),
    ("format",.string "scicert-coupled-calibration-mixture-posterior-request/1"),
    ("joint_priors",← orderedTable 3 (← field? q "joint_priors")),("law",← field? q "law"),
    ("protocol_digest",← field? q "protocol_digest"),("steps",← field? q "steps"),
    ("target_id",← field? q "target_id"),("withheld_channels",← field? q "withheld_channels")]

inductive Quantity where
  | target
  | calibration (name : String)
  | world (name : String)
  | joint (row : Row)
  deriving DecidableEq

def worldNames (q : Registration) := q.roster.map Prod.fst

def Registered (q : Registration) (rows : List Row) : Quantity → Prop
  | .target => True
  | .calibration k => k ∈ q.labels
  | .world k => k ∈ worldNames q
  | .joint r => r ∈ rows

def evidenceBand (rows : List Row) (p : Prior) := weightedBand rows (weight p) Row.evidence

private def selectedBand (rows : List Row) (p : Prior) (total : Band) (keep : Row → Bool) :=
  let part := evidenceBand (rows.filter keep) p
  probability part (subtractEndpoints total part)

def vertexBand (rows : List Row) (p : Prior) (total : Band) : Quantity → Band
  | .target => probability (weightedBand rows (weight p) Row.event) (weightedBand rows (weight p) Row.complement)
  | .calibration c => selectedBand rows p total (fun r => r.key.1 == c)
  | .world w => selectedBand rows p total (fun r => r.key.2 == w)
  | .joint r =>
    let part := scaleBand (weight p r) r.evidence
    probability part (subtractEndpoints total part)

structure GenView where
  status : String
  evidence : Band
  target : Option Band
  calibrations : Option (List (String × Band))
  worlds : Option (List (String × Band))
  joint : Option (List (WorldId × Band))
  deriving DecidableEq

abbrev Generators := List (String × GenView)

def generator (q : Registration) (rows : List Row) (p : Prior) : GenView :=
  let z := evidenceBand rows p
  if z.2 = 0 then ⟨"ZERO_EVIDENCE",z,none,none,none,none⟩ else
    let band := vertexBand rows p z
    ⟨if 0 < z.1 then "BOUNDED" else "POSITIVE_NORMALIZER_UNRESOLVED",z,some (band .target),
      some (q.labels.map fun c => (c,band (.calibration c))),
      some ((worldNames q).map fun w => (w,band (.world w))),
      some (rows.map fun r => (r.key,band (.joint r)))⟩

def generators (q : Registration) (rows : List Row) : Generators :=
  q.priors.map fun (name,p) => (name,generator q rows p)

def GenView.atQuantity (v : GenView) : Quantity → Option Band
  | .target => v.target
  | .calibration k => v.calibrations.bind fun xs => xs.lookup k
  | .world k => v.worlds.bind fun xs => xs.lookup k
  | .joint r => v.joint.bind fun xs => xs.lookup r.key

def hasPositive (gs : Generators) := gs.any fun g => decide (0 < g.2.evidence.1)
def hasZero (gs : Generators) := gs.any fun g => decide (g.2.evidence.2 = 0)
def allPositive (gs : Generators) := gs.all fun g => decide (0 < g.2.evidence.1)
def allZero (gs : Generators) := gs.all fun g => decide (g.2.evidence.2 = 0)

def familyStatus (gs : Generators) : String :=
  if allPositive gs then "all-positive"
  else if allZero gs then "zero-evidence"
  else if hasPositive gs && hasZero gs then "partly-defined"
  else "positivity-unresolved"

def familyEvidence (gs : Generators) := CalibratedPosteriorStudy.hull? (gs.map fun g => g.2.evidence)
def conditional (gs : Generators) (get : GenView → Option Band) :=
  CalibratedPosteriorStudy.hull? (gs.filterMap fun g => get g.2)
def enabled {α} (gs : Generators) (value : Option α) := if hasPositive gs then value else none

private def table {κ} (keys : List κ) (get : κ → Option Band) :=
  keys.mapM fun key => (get key).map fun b => (key,b)

def conditionalTarget (gs : Generators) := conditional gs GenView.target
def conditionalCalibrations (q : Registration) (gs : Generators) :=
  table q.labels fun k => conditional gs (fun v => v.calibrations.bind (fun xs => xs.lookup k))
def conditionalWorlds (q : Registration) (gs : Generators) :=
  table (worldNames q) fun k => conditional gs (fun v => v.worlds.bind (fun xs => xs.lookup k))
def conditionalJoint (q : Registration) (gs : Generators) :=
  table q.keys fun k => conditional gs (fun v => v.joint.bind (fun xs => xs.lookup k))

def familyTarget (gs : Generators) := enabled gs (conditionalTarget gs)
def familyCalibrations (q : Registration) (gs : Generators) := enabled gs (conditionalCalibrations q gs)
def familyWorlds (q : Registration) (gs : Generators) := enabled gs (conditionalWorlds q gs)
def familyJoint (q : Registration) (gs : Generators) := enabled gs (conditionalJoint q gs)

def checks (q : Registration) (rows : List Row) : Bool :=
  validRows q rows && decide ((worldNames q).Nodup ∧ q.priors ≠ [] ∧
    ∀ v ∈ q.priors, (rows.map (weight v.2)).sum = 1)

private theorem namedLookup {ι κ : Type*} [BEq κ] [LawfulBEq κ] (key : ι → κ) (band : ι → Band)
    (xs : List ι) (distinct : (xs.map key).Nodup) (i : ι) (member : i ∈ xs) :
    (xs.map fun j => (key j,band j)).lookup (key i) = some (band i) := by
  induction xs with
  | nil => cases member
  | cons h t ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp (show (key h :: t.map key).Nodup from distinct)
    rcases List.mem_cons.mp member with same | later
    · subst i; simp
    · have diff : key i ≠ key h := by
        intro eq
        exact fresh (eq ▸ List.mem_map.mpr ⟨i,later,rfl⟩)
      have miss : (key i == key h) = false := beq_eq_false_iff_ne.mpr diff
      simpa [List.lookup_cons,miss] using ih more later

private theorem at_generator (q : Registration) (rows : List Row) (ok : checks q rows = true)
    (p : Prior) (k : Quantity) (reg : Registered q rows k) (positiveUpper : (evidenceBand rows p).2 ≠ 0) :
    (generator q rows p).atQuantity k = some (vertexBand rows p (evidenceBand rows p) k) := by
  have core := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have extra := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  cases k with
  | target => simp [generator,GenView.atQuantity,positiveUpper]
  | calibration k =>
    simp only [generator,positiveUpper,if_false,GenView.atQuantity,Option.bind_some]
    exact namedLookup id _ q.labels (by simpa using core.2.2.1) k reg
  | world k =>
    simp only [generator,positiveUpper,if_false,GenView.atQuantity,Option.bind_some]
    exact namedLookup id _ (worldNames q) (by simpa using extra.1) k reg
  | joint r =>
    simp only [generator,positiveUpper,if_false,GenView.atQuantity,Option.bind_some]
    exact namedLookup Row.key _ rows core.2.1 r reg

noncomputable section

def numerator (rows : List Row) (p : Prior) (e a : WorldId → ℝ) : Quantity → ℝ
  | .target => trueMass rows p a
  | .calibration c => trueMass (rows.filter fun r => r.key.1 == c) p e
  | .world w => trueMass (rows.filter fun r => r.key.2 == w) p e
  | .joint r => (weight p r : ℝ) * e r.key

private theorem nonnegMass {b : Band} {x : ℝ} (h : MassBound b x) : 0 ≤ x :=
  (by exact_mod_cast h.nonnegative : (0:ℝ) ≤ b.1).trans h.lower

private theorem filtered_le (rows : List Row) (keep : Row → Bool) (f : Row → ℝ)
    (nonnegative : ∀ r ∈ rows, 0 ≤ f r) :
    ((rows.filter keep).map f).sum ≤ (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have rest := ih (fun j h => nonnegative j (List.mem_cons_of_mem r h))
    have head := nonnegative r (by simp)
    cases hg : keep r <;> simp [List.filter_cons,hg] <;> linarith

private theorem vertex_quantity (q : Registration) (rows : List Row) (p : Prior) (k : Quantity)
    (reg : Registered q rows k) (hw : ∀ r ∈ rows, 0 ≤ weight p r)
    (e a b : WorldId → ℝ) (bounds : RowBounds rows e a b) :
    let z := trueMass rows p e
    let u := numerator rows p e a k
    MassBound (evidenceBand rows p) z ∧ 0 ≤ u ∧ u ≤ z ∧
      (0 < z → Contains (vertexBand rows p (evidenceBand rows p) k) (u / z)) := by
  dsimp only
  have eb r (h : r ∈ rows) := (bounds r h).1
  have total := weighted_mass_enclosed rows (weight p) Row.evidence (fun r => e r.key) hw eb
  refine ⟨total,?_⟩
  have contribution (r) (hr : r ∈ rows) : 0 ≤ (weight p r : ℝ) * e r.key :=
    mul_nonneg (by exact_mod_cast hw r hr) (nonnegMass (eb r hr))
  have group (g : Row → Bool) : 0 ≤ trueMass (rows.filter g) p e ∧
      trueMass (rows.filter g) p e ≤ trueMass rows p e ∧
      (0 < trueMass rows p e → Contains (selectedBand rows p (evidenceBand rows p) g)
        (trueMass (rows.filter g) p e / trueMass rows p e)) := by
    refine ⟨nonnegMass (weighted_mass_enclosed _ (weight p) Row.evidence (fun r => e r.key)
      (fun r h => hw r (List.mem_filter.mp h).1) (fun r h => eb r (List.mem_filter.mp h).1)),?_,
      grouped_probability_encloses rows g (weight p) Row.evidence (fun r => e r.key) hw eb⟩
    exact filtered_le rows g _ contribution
  cases k with
  | calibration c => exact group (fun r => r.key.1 == c)
  | world w => exact group (fun r => r.key.2 == w)
  | joint r =>
    have other := weighted_remainder_enclosed rows (weight p) Row.evidence (fun r => e r.key) hw eb r reg
    exact ⟨contribution r reg,sub_nonneg.mp (nonnegMass other),
      fun h => selected_probability_encloses rows (weight p) Row.evidence (fun s => e s.key) hw eb h r reg⟩
  | target =>
    have inside := weighted_mass_enclosed rows (weight p) Row.event (fun r => a r.key) hw (fun r h => (bounds r h).2.1)
    have outside := weighted_mass_enclosed rows (weight p) Row.complement (fun r => b r.key) hw (fun r h => (bounds r h).2.2.1)
    have split : trueMass rows p e = trueMass rows p a + trueMass rows p b := by
      unfold trueMass
      rw [← weightedMass_add rows (weight p) (fun r => a r.key) (fun r => b r.key)]
      unfold weightedMass
      apply congrArg List.sum
      apply List.map_congr_left
      intro r h
      dsimp only
      rw [(bounds r h).2.2.2]
    change 0 ≤ trueMass rows p a ∧ trueMass rows p a ≤ trueMass rows p e ∧ _
    refine ⟨nonnegMass inside,by rw [split]; exact le_add_of_nonneg_right (nonnegMass outside),?_⟩
    intro positive
    rw [split] at positive ⊢
    exact probability_encloses inside outside positive

abbrev Mixture (q : Registration) := Combination q.priors.length
def mixedWeight {q : Registration} (p : Mixture q) (r : Row) :=
  average p fun i => (weight (q.priors.get i).2 r : ℝ)
def mixedMass {q : Registration} (rows : List Row) (p : Mixture q) (f : WorldId → ℝ) :=
  average p fun i => trueMass rows (q.priors.get i).2 f
def mixedPart {q : Registration} (rows : List Row) (p : Mixture q) (e a : WorldId → ℝ) (k : Quantity) :=
  average p fun i => numerator rows (q.priors.get i).2 e a k

theorem mixedMass_as_weights {q : Registration} (rows : List Row) (p : Mixture q) (f : WorldId → ℝ) :
    mixedMass rows p f = (rows.map fun r => mixedWeight p r * f r.key).sum := by
  induction rows with
  | nil => simp [mixedMass,average,trueMass,weightedMass]
  | cons r rs ih =>
    simp only [mixedMass,average,trueMass,weightedMass,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [mixedWeight,average,Finset.sum_mul,mul_assoc]

theorem mixed_prior {q : Registration} {rows : List Row} (ok : checks q rows = true) (p : Mixture q) :
    (∀ r ∈ rows, 0 ≤ mixedWeight p r) ∧ (rows.map (mixedWeight p)).sum = 1 := by
  have core := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have extra := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  constructor
  · intro r hr
    unfold mixedWeight average
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (p.nonnegative i)
      (Rat.cast_nonneg.mpr ((core.2.2.2 _ (List.get_mem q.priors i)).2.2 r hr))
  · have castSum (f : Row → ℚ) (rs : List Row) :
        (((rs.map f).sum : ℚ) : ℝ) = (rs.map fun r => (f r : ℝ)).sum := by
      induction rs with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]
    have unit (i : Fin q.priors.length) : trueMass rows (q.priors.get i).2 (fun _ => 1) = 1 := by
      have z := congrArg (fun v : ℚ => (v : ℝ)) (extra.2.2 _ (List.get_mem q.priors i))
      dsimp only at z
      rw [castSum] at z
      simpa only [trueMass,weightedMass,mul_one,Rat.cast_one] using z
    have total : mixedMass rows p (fun _ => 1) = 1 := by
      simpa only [mixedMass,average,unit,mul_one] using p.normalized
    simpa only [mixedMass_as_weights,mul_one] using total

private theorem gather_member {κ : Type*} (ks : List κ) (get : κ → Option Band)
    {k : κ} {out : List (κ × Band)} (used : k ∈ ks) (h : table ks get = some out) :
    ∃ b, (k,b) ∈ out ∧ get k = some b := by
  obtain ⟨entry,member,found⟩ := CalibratedPosteriorStudy.map_some_member
    (fun key => (get key).map (fun b => (key,b))) ks h used
  obtain ⟨b,hb,equal⟩ := Option.map_eq_some_iff.mp found
  exact ⟨b,by simpa only [equal] using member,hb⟩

def Named {κ : Type*} (result : Option (List (κ × Band))) (key : κ) (claim : Band → Prop) : Prop :=
  ∀ out, result = some out → ∃ band, (key,band) ∈ out ∧ claim band

/-- These are the actual wire fields, including the purely conditional and the
positive-witness-qualified versions of each marginal. -/
def Published (q : Registration) (gs : Generators) («public» : Bool) (k : Quantity) (claim : Band → Prop) : Prop :=
  match k with
  | .target => ∀ band, (if «public» then familyTarget gs else conditionalTarget gs) = some band → claim band
  | .calibration c => Named (if «public» then familyCalibrations q gs else conditionalCalibrations q gs) c claim
  | .world w => Named (if «public» then familyWorlds q gs else conditionalWorlds q gs) w claim
  | .joint r => Named (if «public» then familyJoint q gs else conditionalJoint q gs) r.key claim

private theorem when_enabled {α} (gs : Generators) (p : Bool) {v : Option α} {x : α}
    (h : (if p then enabled gs v else v) = some x) : v = some x ∧ (p = true → hasPositive gs = true) := by
  cases p with
  | false => exact ⟨h,by simp⟩
  | true =>
    cases hpos : hasPositive gs <;> simp [enabled,hpos] at h ⊢
    exact h

private theorem lift_published (q : Registration) (rows : List Row) (gs : Generators)
    (core : validRows q rows = true) («public» : Bool) (k : Quantity) (reg : Registered q rows k)
    (claim : Band → Prop)
    (one : ∀ band, conditional gs (fun v => v.atQuantity k) = some band →
      («public» = true → hasPositive gs = true) → claim band) : Published q gs «public» k claim := by
  have lift {κ : Type} (ks : List κ) (f : κ → GenView → Option Band) (key : κ) (member : key ∈ ks)
      (hk : f key = fun v => v.atQuantity k) :
      Named (if «public» then enabled gs (table ks (fun j => conditional gs (f j)))
        else table ks (fun j => conditional gs (f j))) key claim := by
    intro out report
    obtain ⟨tableOK,active⟩ := when_enabled gs «public» report
    obtain ⟨b,present,found⟩ := gather_member ks _ member tableOK
    exact ⟨b,present,one b (hk ▸ found) active⟩
  cases k with
  | target =>
    intro b h
    obtain ⟨r,a⟩ := when_enabled gs «public» h
    exact one b r a
  | calibration c => exact lift q.labels (fun k v => v.calibrations.bind (fun xs => xs.lookup k)) c reg rfl
  | world w => exact lift (worldNames q) (fun k v => v.worlds.bind (fun xs => xs.lookup k)) w reg rfl
  | joint r =>
    have present : r.key ∈ q.keys := (of_decide_eq_true core).1 ▸ List.mem_map.mpr ⟨r,reg,rfl⟩
    exact lift q.keys (fun k v => v.joint.bind (fun xs => xs.lookup k)) r.key present rfl

theorem generator_evidence (q : Registration) (rows : List Row) (p : Prior) :
    (generator q rows p).evidence = evidenceBand rows p := by
  by_cases h : (evidenceBand rows p).2 = 0 <;> simp [generator,h]

private theorem vertex_member (q : Registration) (rows : List Row) (i : Fin q.priors.length) :
    ((q.priors.get i).1,generator q rows (q.priors.get i).2) ∈ generators q rows :=
  List.mem_map.mpr ⟨q.priors.get i,List.get_mem q.priors i,by cases q.priors.get i; rfl⟩

private theorem member_vertex (q : Registration) (rows : List Row) (v : String × GenView)
    (inSet : v ∈ generators q rows) : ∃ i : Fin q.priors.length,
    ((q.priors.get i).1,generator q rows (q.priors.get i).2) = v := by
  obtain ⟨entry,used,same⟩ := List.mem_map.mp inSet
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp used
  refine ⟨i,?_⟩
  rw [hi]
  cases entry
  exact same

private theorem fold_endpoint (get : Band → ℚ) (join : Band → Band → Band)
    (which : ∀ x y, get (join x y) = get x ∨ get (join x y) = get y)
    (head : Band) (tail : List Band) :
    ∃ b ∈ head :: tail, get b = get (tail.foldl join head) := by
  induction tail generalizing head with
  | nil => exact ⟨head,by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,hb,value⟩ := ih (join head x)
    rcases List.mem_cons.mp hb with h | later
    · subst b
      rcases which head x with hl | hr
      · exact ⟨head,by simp,hl.symm.trans value⟩
      · exact ⟨x,by simp,hr.symm.trans value⟩
    · exact ⟨b,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later),value⟩

private theorem hull_endpoints {bands : List Band} {h : Band} (run : CalibratedPosteriorStudy.hull? bands = some h) :
    (∃ b ∈ bands, b.1 = h.1) ∧ (∃ b ∈ bands, b.2 = h.2) := by
  cases bands with
  | nil => cases run
  | cons head tail =>
    let join := fun (x y : Band) => (min x.1 y.1,max x.2 y.2)
    have eq : tail.foldl join head = h := Option.some.inj run
    rw [← eq]
    exact ⟨fold_endpoint Prod.fst join (fun x y => by
      by_cases hxy : x.1 ≤ y.1
      · exact Or.inl (min_eq_left hxy)
      · exact Or.inr (min_eq_right (le_of_not_ge hxy))) head tail,
      fold_endpoint Prod.snd join (fun x y => by
        by_cases hxy : x.2 ≤ y.2
        · exact Or.inr (max_eq_right hxy)
        · exact Or.inl (max_eq_left (le_of_not_ge hxy))) head tail⟩

/-- The posterior weights and all queried ratios refer to the same cell masses.
At a positive normalizer a generator contributes its fitted evidence times
its prior mixing coefficient, and a null generator contributes nothing. -/
structure Conclusions (q : Registration) (rows : List Row) (e a b : WorldId → ℝ) : Prop where
  prior : ∀ p : Mixture q, (∀ r ∈ rows, 0 ≤ mixedWeight p r) ∧ (rows.map (mixedWeight p)).sum = 1
  induced : ∀ (p : Mixture q) (f : WorldId → ℝ),
    mixedMass rows p f = (rows.map fun r => mixedWeight p r * f r.key).sum
  evidence : ∀ band, familyEvidence (generators q rows) = some band →
    ∀ p : Mixture q, Contains band (mixedMass rows p e)
  positive : ∀ p : Mixture q, 0 < mixedMass rows p e ↔
    ∃ i, 0 < p.value i ∧ 0 < trueMass rows (q.priors.get i).2 e
  existence : hasPositive (generators q rows) = true → ∃ p : Mixture q, 0 < mixedMass rows p e
  all_positive : familyStatus (generators q rows) = "all-positive" → ∀ p : Mixture q, 0 < mixedMass rows p e
  all_zero : familyStatus (generators q rows) = "zero-evidence" → ∀ p : Mixture q, mixedMass rows p e = 0
  mixed : familyStatus (generators q rows) = "partly-defined" →
    (∃ p : Mixture q, 0 < mixedMass rows p e) ∧ ∃ p : Mixture q, mixedMass rows p e = 0
  uncertain : familyStatus (generators q rows) = "positivity-unresolved" →
    ∃ i : Fin q.priors.length, let band := (generator q rows (q.priors.get i).2).evidence
      band.1 = 0 ∧ 0 < band.2 ∧ Contains band (trueMass rows (q.priors.get i).2 e)
  generator_band : ∀ i : Fin q.priors.length, ∀ k, Registered q rows k →
    let v := generator q rows (q.priors.get i).2
    let z := trueMass rows (q.priors.get i).2 e
    MassBound v.evidence z ∧ (v.evidence.2 = 0 → z = 0) ∧
    (0 < z → ∃ band, v.atQuantity k = some band ∧ Contains band (numerator rows (q.priors.get i).2 e a k / z))
  posterior_average : ∀ (p : Mixture q) (k : Quantity), Registered q rows k → 0 < mixedMass rows p e →
    mixedPart rows p e a k / mixedMass rows p e =
      ∑ i, (p.value i * trueMass rows (q.priors.get i).2 e / mixedMass rows p e) *
        (numerator rows (q.priors.get i).2 e a k / trueMass rows (q.priors.get i).2 e)
  sharp : ∀ (k : Quantity), Registered q rows k → ∀ band,
    conditional (generators q rows) (fun v => v.atQuantity k) = some band →
    (∀ i : Fin q.priors.length, ∀ s, (generator q rows (q.priors.get i).2).atQuantity k = some s →
      0 < (generator q rows (q.priors.get i).2).evidence.1 ∧ s.1 = s.2) →
    ∀ edge ∈ [band.1,band.2], ∃ p : Mixture q, 0 < mixedMass rows p e ∧
      mixedPart rows p e a k / mixedMass rows p e = (edge : ℝ)
  probabilities : ∀ («public» : Bool) (k : Quantity), Registered q rows k →
    Published q (generators q rows) «public» k (fun band =>
      («public» = true → ∃ p : Mixture q, 0 < mixedMass rows p e) ∧
      ∀ p : Mixture q, 0 < mixedMass rows p e → Contains band (mixedPart rows p e a k / mixedMass rows p e))

def Sound (q : Registration) (rows : List Row) : Prop :=
  ∀ e a b, RowBounds rows e a b → Conclusions q rows e a b

theorem sound (q : Registration) (rows : List Row) (ok : checks q rows = true) : Sound q rows := by
  intro e a b bounds
  let gs := generators q rows
  let z := fun i : Fin q.priors.length => trueMass rows (q.priors.get i).2 e
  let v := fun i : Fin q.priors.length => generator q rows (q.priors.get i).2
  have core := (Bool.and_eq_true_iff.mp ok).1
  have weights i := ((of_decide_eq_true core).2.2.2 (q.priors.get i) (List.get_mem q.priors i)).2.2
  have facts i k (reg : Registered q rows k) := vertex_quantity q rows (q.priors.get i).2 k reg (weights i) e a b bounds
  have bound i : MassBound (v i).evidence (z i) := by
    rw [show (v i).evidence = evidenceBand rows (q.priors.get i).2 from generator_evidence q rows _]
    exact (facts i .target trivial).1
  have zn i := nonnegMass (bound i)
  have gen i k (reg : Registered q rows k) (pos : 0 < z i) :
      ∃ band, (v i).atQuantity k = some band ∧ Contains band (numerator rows (q.priors.get i).2 e a k / z i) := by
    have nonzero : (evidenceBand rows (q.priors.get i).2).2 ≠ 0 :=
      fun zero => pos.ne' ((facts i k reg).1.zero_of_upper zero)
    exact ⟨_,at_generator q rows ok _ k reg nonzero,(facts i k reg).2.2.2 pos⟩
  have existsPos (h : hasPositive gs = true) : ∃ p : Mixture q, 0 < mixedMass rows p e := by
    obtain ⟨g,used,hg⟩ := List.any_eq_true.mp h
    obtain ⟨i,hi⟩ := member_vertex q rows g used
    have lower : 0 < (v i).evidence.1 := by simpa [← hi,v] using of_decide_eq_true hg
    refine ⟨vertex i,?_⟩
    change 0 < average (vertex i) z
    rw [ConvexEvidence.at_vertex]
    exact (bound i).positive_of_lower lower
  have zeroPart i k (reg : Registered q rows k) (hz : z i = 0) :
      numerator rows (q.priors.get i).2 e a k = 0 :=
    le_antisymm ((facts i k reg).2.2.1.trans (le_of_eq hz)) (facts i k reg).2.1
  have classifies :
      (familyStatus gs = "all-positive" → allPositive gs = true) ∧
      (familyStatus gs = "zero-evidence" → allZero gs = true) ∧
      (familyStatus gs = "partly-defined" → hasPositive gs = true ∧ hasZero gs = true) ∧
      (familyStatus gs = "positivity-unresolved" → allPositive gs = false ∧ allZero gs = false ∧
        (hasPositive gs = false ∨ hasZero gs = false)) := by
    cases hp : allPositive gs <;> cases hz : allZero gs <;>
      cases ep : hasPositive gs <;> cases ez : hasZero gs <;> simp [familyStatus,hp,hz,ep,ez]
  refine ⟨mixed_prior ok,fun p f => mixedMass_as_weights rows p f,?_,
    fun p => ConvexEvidence.positive_iff p z zn,existsPos,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro band found p
    apply ConvexEvidence.average_contains p z band
    intro i
    exact CalibratedPosteriorStudy.hull_contains found
      (List.mem_map.mpr ⟨_,vertex_member q rows i,rfl⟩) _ ⟨(bound i).lower,(bound i).upper⟩
  · intro status p
    have pos i : 0 < z i := (bound i).positive_of_lower (of_decide_eq_true
      (List.all_eq_true.mp (classifies.1 status) _ (vertex_member q rows i)))
    obtain ⟨i,used⟩ : ∃ i, 0 < p.value i := by
      by_contra! none
      have h i := le_antisymm (none i) (p.nonnegative i)
      have impossible := p.normalized
      simp [h] at impossible
    exact (ConvexEvidence.positive_iff p z zn).mpr ⟨i,used,pos i⟩
  · intro status p
    have zero i : z i = 0 := (bound i).zero_of_upper (of_decide_eq_true
      (List.all_eq_true.mp (classifies.2.1 status) _ (vertex_member q rows i)))
    change (∑ i, p.value i * z i) = 0
    simp [zero]
  · intro status
    obtain ⟨positive,empty⟩ := classifies.2.2.1 status
    obtain ⟨g,used,zero⟩ := List.any_eq_true.mp empty
    obtain ⟨i,hi⟩ := member_vertex q rows g used
    have h : (v i).evidence.2 = 0 := by simpa [← hi,v] using of_decide_eq_true zero
    exact ⟨existsPos positive,vertex i,(ConvexEvidence.at_vertex i z).trans ((bound i).zero_of_upper h)⟩
  · intro status
    obtain ⟨np,nz,noPair⟩ := classifies.2.2.2 status
    have find {test : GenView → Bool} (failed : gs.all (fun g => test g.2) = false) :
        ∃ i, test (v i) = false := by
      by_contra missing
      have all : gs.all (fun g => test g.2) = true := List.all_eq_true.mpr (by
        intro g hg
        obtain ⟨i,hi⟩ := member_vertex q rows g hg
        rw [← hi]
        change test (v i) = true
        cases hit : test (v i) with
        | false => exact False.elim (missing ⟨i,hit⟩)
        | true => rfl)
      simp [all] at failed
    have absent {test : GenView → Bool} (disabled : gs.any (fun g => test g.2) = false) (i) :
        test (v i) = false := by
      cases hit : test (v i) with
      | false => rfl
      | true =>
        have yes : gs.any (fun g => test g.2) = true :=
          List.any_eq_true.mpr ⟨_,vertex_member q rows i,hit⟩
        simp [yes] at disabled
    have pick (i) (notPositive : ¬ 0 < (v i).evidence.1) (notZero : (v i).evidence.2 ≠ 0) :
        (v i).evidence.1 = 0 ∧ 0 < (v i).evidence.2 ∧ Contains (v i).evidence (z i) := by
      have upper : (0 : ℝ) ≤ ((v i).evidence.2 : ℝ) := (zn i).trans (bound i).upper
      exact ⟨le_antisymm (le_of_not_gt notPositive) (bound i).nonnegative,
        lt_of_le_of_ne (by exact_mod_cast upper) (Ne.symm notZero), (bound i).lower,(bound i).upper⟩
    rcases noPair with noPos | noZero
    · obtain ⟨i,ih⟩ := find (test := fun u => decide (u.evidence.2 = 0)) nz
      exact ⟨i,pick i (of_decide_eq_false (absent (test := fun u => decide (0 < u.evidence.1)) noPos i))
        (of_decide_eq_false ih)⟩
    · obtain ⟨i,ih⟩ := find (test := fun u => decide (0 < u.evidence.1)) np
      exact ⟨i,pick i (of_decide_eq_false ih)
        (of_decide_eq_false (absent (test := fun u => decide (u.evidence.2 = 0)) noZero i))⟩
  · intro i k reg
    exact ⟨bound i,(bound i).zero_of_upper,gen i k reg⟩
  · intro p k reg pos
    exact ConvexEvidence.ratio_average p _ z zn (fun i => zeroPart i k reg) pos
  · intro k reg band run point edge which
    obtain ⟨lo,hi⟩ := hull_endpoints run
    have attain (s : Band) (member : s ∈ gs.filterMap (fun g => g.2.atQuantity k)) :
        ∃ p : Mixture q, 0 < mixedMass rows p e ∧
          mixedPart rows p e a k / mixedMass rows p e = (s.1 : ℝ) ∧ s.1 = s.2 := by
      obtain ⟨g,used,found⟩ := List.mem_filterMap.mp member
      obtain ⟨i,hi⟩ := member_vertex q rows g used
      have localBand : (v i).atQuantity k = some s := by simpa only [← hi] using found
      obtain ⟨lower,single⟩ := point i s localBand
      have pos := (bound i).positive_of_lower lower
      obtain ⟨actual,reported,within⟩ := gen i k reg pos
      have same := Option.some.inj (reported.symm.trans localBand)
      subst actual
      have exactValue : numerator rows (q.priors.get i).2 e a k / z i = (s.1 : ℝ) :=
        le_antisymm (single.symm ▸ within.2) within.1
      refine ⟨vertex i,?_,?_,single⟩
      · change 0 < average (vertex i) z
        rw [ConvexEvidence.at_vertex]
        exact pos
      · simpa only [mixedPart,mixedMass,ConvexEvidence.at_vertex] using exactValue
    rcases List.mem_cons.mp which with left | rest
    · obtain ⟨s,hs,eq⟩ := lo
      obtain ⟨p,pos,actual,_⟩ := attain s hs
      exact ⟨p,pos,by simpa only [left,eq] using actual⟩
    · have right : edge = band.2 := List.mem_singleton.mp rest
      obtain ⟨s,hs,eq⟩ := hi
      obtain ⟨p,pos,actual,single⟩ := attain s hs
      exact ⟨p,pos,by simpa only [right,single,eq] using actual⟩
  · intro «public» k reg
    apply lift_published q rows gs core «public» k reg
    intro band result eligibility
    refine ⟨fun typed => existsPos (eligibility typed),?_⟩
    intro p pos
    apply ConvexEvidence.ratio_enclosed p _ z band zn (fun i => zeroPart i k reg) _ pos
    intro i active
    obtain ⟨small,found,inside⟩ := gen i k reg active
    exact CalibratedPosteriorStudy.hull_contains result
      (List.mem_filterMap.mpr ⟨_,vertex_member q rows i,found⟩) _ inside

end
#print axioms mixedMass_as_weights
#print axioms mixed_prior
#print axioms sound
end SciCert.UQ.CalibrationMixtureFamily
