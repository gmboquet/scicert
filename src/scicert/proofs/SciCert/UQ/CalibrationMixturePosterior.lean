import SciCert.UQ.CalibratedPosteriorStudyBounds
import SciCert.UQ.CalibratedSensitivityOriginals

/-! A registered joint distribution over instrument calibration and physical world.
Each pair contributes its fitted event and complement likelihood integrals before
the registered finite mixture is normalized. -/
namespace SciCert.UQ.CalibrationMixturePosterior

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineMeasurementOriginals (Fields label? named)
open AffinePolygonMoments (Band)
open CalibratedPosteriorMixture (WorldId Prior probability subtractEndpoints)
open CalibratedPosteriorBounds

abbrev Materials := CalibratedSensitivityOriginals.Materials
abbrev Inputs := CalibratedSensitivityOriginals.Inputs

structure Registration where
  target : String
  physical : String
  calibrations : List (String × String)
  roster : List (String × String)
  priors : List (String × Prior)
  event : Band
  withheld : List String
  steps : Nat
  deriving DecidableEq

def Registration.labels (q : Registration) := q.calibrations.map Prod.fst
def Registration.keys (q : Registration) : List WorldId :=
  q.labels.flatMap fun c => q.roster.map fun w => (c,w.1)

private def requestFields (request : Value) : Option Fields := do
  let q ← object? ["format","protocol_digest","target_id","steps","law","joint_priors","event","withheld_channels"] request
  literal? "scicert-coupled-calibration-mixture-posterior-request/1" (← field? q "format")
  literal? "joint-calibration-world-prior/conditionally-independent-triangular-readings/v1" (← field? q "law")
  return q

/-- The ordinary child computes pairwise integrals. Its uniform integration prior
does not supply any of the scientific mixture weights. -/
def childRequest (request : Value) (q : Registration) (calibration : String) : Option Value := do
  let f ← requestFields request
  let wrapper ← q.calibrations.lookup calibration
  let uniform := Value.string ("1/" ++ toString q.roster.length)
  let prior := Value.object (q.roster.map fun r => (r.1,uniform))
  let rawEvent ← object? ["lower","upper"] (← field? f "event")
  let event := Value.object [("lower",← field? rawEvent "lower"),("upper",← field? rawEvent "upper")]
  return .object [("event",event),("format",.string "scicert-coupled-history-posterior-request/1"),
    ("history_priors",.object [("integration",prior)]),
    ("law",.string "uniform-on-constrained-nuisance-domain/conditionally-independent-triangular-readings/v1"),
    ("model_digest",.string wrapper),("steps",.integer (Int.ofNat q.steps)),("target_id",.string q.target),
    ("withheld_channels",← field? f "withheld_channels")]

def childInputs (request : Value) (docs : Materials) (q : Registration) (calibration : String) : Option Inputs := do
  let wrapper ← q.calibrations.lookup calibration
  let child ← childRequest request q calibration
  CalibratedSensitivityOriginals.inputsForRequest docs q.target wrapper child (some q.physical)

private def sortedFields (value : Value) (minimum maximum : Nat) : Option Fields := do
  let .object fields := value | none
  let names := fields.map Prod.fst
  guard (minimum ≤ fields.length ∧ fields.length ≤ maximum ∧ names.Nodup ∧ names.all named)
  return fields.mergeSort (fun a b => a.1 ≤ b.1)

private def readPrior (labels worlds : List String) (value : Value) : Option Prior := do
  let byCalibration ← object? labels value
  let blocks ← labels.mapM fun cal => do
    let byWorld ← object? worlds (← field? byCalibration cal)
    worlds.mapM fun w => do
      let weight ← rational? 256 (← field? byWorld w)
      guard (0 ≤ weight)
      return ((cal,w),weight)
  let p := blocks.flatten
  guard ((p.map Prod.snd).sum = 1)
  return p

def registration (request protocol : Value) (docs : Materials) (protocolPin target : String) :
    Option Registration := do
  let q ← requestFields request
  guard (Measures.digestSyntax protocolPin && named target)
  literal? protocolPin (← field? q "protocol_digest")
  literal? target (← field? q "target_id")
  let protocolFields ← object? ["format","target_id","physical_model","calibrations"] protocol
  literal? "scicert-coupled-calibration-mixture/1" (← field? protocolFields "format")
  literal? target (← field? protocolFields "target_id")
  let .string physical ← field? protocolFields "physical_model" | none
  guard (Measures.digestSyntax physical)
  let model ← docs.lookup physical
  let roster ← CalibratedPosteriorStudy.lawRoster model target
  guard (roster.all fun w => Measures.digestSyntax w.2)
  let .object m := model | none
  let instruments ← sortedFields (← field? m "channels") 1 64
  let channels := instruments.map Prod.fst
  let withheld ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  guard (∀ k ∈ withheld, k ∈ channels)
  let steps ← natural? 4096 (← field? q "steps")
  guard (0 < steps)
  let e ← object? ["lower","upper"] (← field? q "event")
  let lo ← rational? 256 (← field? e "lower")
  let hi ← rational? 256 (← field? e "upper")
  guard (lo ≤ hi)
  let entries ← sortedFields (← field? protocolFields "calibrations") 2 64
  let calibrations ← entries.mapM fun (cal,v) => do
    let .string wrapper := v | none
    guard (Measures.digestSyntax wrapper)
    return (cal,wrapper)
  guard ((calibrations.map Prod.snd).Nodup)
  let scenarios ← sortedFields (← field? q "joint_priors") 1 64
  let priors ← scenarios.mapM fun (name,v) => do
    return (name,← readPrior (calibrations.map Prod.fst) (roster.map Prod.fst) v)
  let result : Registration := ⟨target,physical,calibrations,roster,priors,(lo,hi),withheld,steps⟩
  let curveTables ← calibrations.mapM fun (cal,_) => do
    let original ← childInputs request docs result cal
    let .object w := original.wrapper | none
    let cs ← object? channels (← field? w "calibrations")
    guard ((original.curves ++ original.readings ++ original.laws).all fun r => Measures.digestSyntax r.1)
    channels.mapM fun ch => do
      let .string curve ← field? cs ch | none
      return curve
  guard curveTables.Nodup
  return result

structure Row where
  key : WorldId
  evidence : Band
  event : Band
  complement : Band
  deriving DecidableEq

structure View where
  status : String
  evidence : Band
  target : Option Band
  calibrations : Option (List (String × Band))
  joint : Option (List (WorldId × Band))
  deriving DecidableEq

abbrev Reports := List (String × View)
def weight (p : Prior) (r : Row) := (p.lookup r.key).getD 0

def validRows (q : Registration) (rows : List Row) : Bool :=
  decide (rows.map Row.key = q.keys ∧ (rows.map Row.key).Nodup ∧ q.labels.Nodup ∧
    ∀ item ∈ q.priors, item.2.map Prod.fst = q.keys ∧ (item.2.map Prod.snd).sum = 1 ∧
      ∀ r ∈ rows, 0 ≤ weight item.2 r)

private def groupBand (rows : List Row) (p : Prior) (total : Band) (cal : String) :=
  let part := weightedBand (rows.filter (fun r => r.key.1 == cal)) (weight p) Row.evidence
  probability part (subtractEndpoints total part)

private def pairBand (p : Prior) (total : Band) (r : Row) :=
  let part := scaleBand (weight p r) r.evidence
  probability part (subtractEndpoints total part)

private def boundedView (q : Registration) (rows : List Row) (p : Prior) (total : Band) : View :=
  ⟨"BOUNDED",total,some (probability (weightedBand rows (weight p) Row.event)
      (weightedBand rows (weight p) Row.complement)),some (q.labels.map fun cal => (cal,groupBand rows p total cal)),
      some (rows.map fun r => (r.key,pairBand p total r))⟩

def scenario (q : Registration) (rows : List Row) (p : Prior) : View :=
  let total := weightedBand rows (weight p) Row.evidence
  if 0 < total.1 then boundedView q rows p total
  else if total.2 = 0 then ⟨"ZERO_EVIDENCE",total,none,none,none⟩
  else ⟨"POSITIVE_NORMALIZER_UNRESOLVED",total,none,none,none⟩

def report (q : Registration) (rows : List Row) : Reports :=
  q.priors.map fun (name,p) => (name,scenario q rows p)

def calibrationProbability (name : String) (v : View) := v.calibrations.bind fun cs => cs.lookup name
def jointProbability (key : WorldId) (v : View) := v.joint.bind fun js => js.lookup key

def allHull (get : View → Option Band) (rs : Reports) : Option Band := do
  let bands ← rs.mapM fun r => get r.2
  CalibratedPosteriorStudy.hull? bands

def hull := allHull View.target

private def gather {κ : Type*} (keys : List κ) (f : κ → Option Band) : Option (List (κ × Band)) :=
  keys.mapM (fun k => (f k).map (fun band => (k,band)))

def calibrationHulls (q : Registration) (rs : Reports) :=
  gather q.labels (fun k => allHull (calibrationProbability k) rs)

def jointHulls (q : Registration) (rs : Reports) :=
  gather q.keys (fun k => allHull (jointProbability k) rs)

private def point (b : Band) := b.1 == b.2
private def pointView (v : View) : Bool :=
  match v.target,v.calibrations,v.joint with
  | some t,some cs,some js => ((point v.evidence && point t) && cs.all (fun c => point c.2)) &&
      js.all (fun j => point j.2)
  | _,_,_ => false

def kind (rs : Reports) : String :=
  if rs.all (fun r => r.2.status == "ZERO_EVIDENCE") then "zero-evidence"
  else if rs.all (fun r => r.2.target.isNone) then "unresolved"
  else if rs.any (fun r => r.2.target.isNone) then "partially-defined-posterior"
  else if rs.all (fun r => pointView r.2) then "exact-posterior-quantities"
  else "outer-enclosure"

theorem kind_exact {rs : Reports} (label : kind rs = "exact-posterior-quantities")
    {name : String} {v : View} (used : (name,v) ∈ rs) :
    v.evidence.1 = v.evidence.2 ∧ ∃ t cs js, v.target = some t ∧
      v.calibrations = some cs ∧ v.joint = some js ∧ t.1 = t.2 ∧
      (∀ c ∈ cs, c.2.1 = c.2.2) ∧ ∀ j ∈ js, j.2.1 = j.2.2 := by
  unfold kind at label
  split at label
  · exact False.elim ((by decide : ("zero-evidence" : String) ≠ "exact-posterior-quantities") label)
  split at label
  · exact False.elim ((by decide : ("unresolved" : String) ≠ "exact-posterior-quantities") label)
  split at label
  · exact False.elim ((by decide : ("partially-defined-posterior" : String) ≠ "exact-posterior-quantities") label)
  split at label
  · rename_i singletons
    have all := List.all_eq_true.mp singletons (name,v) used
    change pointView v = true at all
    cases ht : v.target with
    | none => simp [pointView,ht] at all
    | some t =>
      cases hc : v.calibrations with
      | none => simp [pointView,ht,hc] at all
      | some cs =>
        cases hj : v.joint with
        | none => simp [pointView,ht,hc,hj] at all
        | some js =>
          simp only [pointView,ht,hc,hj,Bool.and_eq_true] at all
          exact ⟨eq_of_beq all.1.1.1,t,cs,js,by simp [ht],by simp [hc],by simp [hj],eq_of_beq all.1.1.2,
            fun c h => eq_of_beq (List.all_eq_true.mp all.1.2 c h),
            fun j h => eq_of_beq (List.all_eq_true.mp all.2 j h)⟩
  · exact False.elim ((by decide : ("outer-enclosure" : String) ≠ "exact-posterior-quantities") label)

def RowBounds (rows : List Row) (e a b : WorldId → ℝ) : Prop :=
  ∀ r ∈ rows, MassBound r.evidence (e r.key) ∧ MassBound r.event (a r.key) ∧
    MassBound r.complement (b r.key) ∧ e r.key = a r.key + b r.key

noncomputable def trueMass (rows : List Row) (p : Prior) (f : WorldId → ℝ) : ℝ :=
  weightedMass rows (weight p) (fun r => f r.key)

noncomputable def calibrationMass (rows : List Row) (p : Prior) (e : WorldId → ℝ) (cal : String) : ℝ :=
  trueMass (rows.filter fun r => r.key.1 == cal) p e

def RatioSound (bound : Option Band) (part total : ℝ) : Prop :=
  ∀ band, bound = some band → 0 < total ∧ Contains band (part/total)

def undefined (v : View) := v.target = none ∧ v.calibrations = none ∧ v.joint = none

def StatusSound (v : View) (z : ℝ) : Prop :=
  (v.status = "BOUNDED" ∧ 0 < v.evidence.1 ∧ 0 < z ∧
    v.target.isSome = true ∧ v.calibrations.isSome = true ∧ v.joint.isSome = true) ∨
  (v.status = "ZERO_EVIDENCE" ∧ v.evidence.2 = 0 ∧ z = 0 ∧ undefined v) ∨
  (v.status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧ v.evidence.1 = 0 ∧ 0 < v.evidence.2 ∧ undefined v)

structure ViewSound (q : Registration) (rows : List Row) (p : Prior) (e a : WorldId → ℝ) (v : View) : Prop where
  normalizer : MassBound v.evidence (trueMass rows p e)
  status : StatusSound v (trueMass rows p e)
  target : RatioSound v.target (trueMass rows p a) (trueMass rows p e)
  calibration : ∀ cal ∈ q.labels, RatioSound (calibrationProbability cal v)
    (calibrationMass rows p e cal) (trueMass rows p e)
  joint : ∀ r ∈ rows, RatioSound (jointProbability r.key v)
    ((weight p r : ℝ)*e r.key) (trueMass rows p e)

def NamedHullSound {κ : Type*} (result : Option (List (κ × Band))) (k : κ) (part total : ℝ) : Prop :=
  ∀ values, result = some values → ∃ band, (k,band) ∈ values ∧ 0 < total ∧ Contains band (part/total)

def Conclusions (q : Registration) (rows : List Row) (e a b : WorldId → ℝ) : Prop :=
  ∀ name p, (name,p) ∈ q.priors →
    let v := scenario q rows p
    let rs := report q rows
    let z := trueMass rows p e
    (name,v) ∈ rs ∧ ViewSound q rows p e a v ∧ RatioSound (hull rs) (trueMass rows p a) z ∧
    (∀ cal ∈ q.labels, NamedHullSound (calibrationHulls q rs) cal (calibrationMass rows p e cal) z) ∧
    (∀ r ∈ rows, NamedHullSound (jointHulls q rs) r.key ((weight p r : ℝ)*e r.key) z) ∧
    MassBound (weightedBand rows (weight p) Row.event) (trueMass rows p a) ∧
    MassBound (weightedBand rows (weight p) Row.complement) (trueMass rows p b) ∧
    z = trueMass rows p a + trueMass rows p b

def Sound (q : Registration) (rows : List Row) : Prop :=
  ∀ e a b, RowBounds rows e a b → Conclusions q rows e a b

private theorem lookup_mapped {α κ : Type*} [BEq κ] [LawfulBEq κ] (key : α → κ) (f : α → Band)
    (rows : List α) (unique : (rows.map key).Nodup) {r : α} (member : r ∈ rows) :
    (rows.map fun s => (key s,f s)).lookup (key r) = some (f r) := by
  induction rows with
  | nil => cases member
  | cons head tail ih =>
    have nd := List.nodup_cons.mp (show (key head :: tail.map key).Nodup from unique)
    rcases List.mem_cons.mp member with same | later
    · subst r
      simp
    · have ne : key r ≠ key head := by
        intro eq
        exact nd.1 (eq ▸ List.mem_map.mpr ⟨r,later,rfl⟩)
      have miss : (key r == key head) = false := beq_eq_false_iff_ne.mpr ne
      simpa [List.lookup_cons,miss] using ih nd.2 later

private theorem ratio_none (part total : ℝ) : RatioSound none part total := by
  intro band impossible
  cases impossible

private theorem partition (rows : List Row) (p : Prior) (e a b : WorldId → ℝ)
    (bounds : RowBounds rows e a b) : trueMass rows p e = trueMass rows p a + trueMass rows p b := by
  calc
    _ = weightedMass rows (weight p) (fun r => a r.key + b r.key) := by
      unfold trueMass weightedMass
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      dsimp only
      rw [(bounds r hr).2.2.2]
    _ = _ := weightedMass_add rows (weight p) (fun r => a r.key) (fun r => b r.key)

private theorem scenario_sound (q : Registration) (rows : List Row) (p : Prior) (e a b : WorldId → ℝ)
    (labels : q.labels.Nodup) (keys : (rows.map Row.key).Nodup)
    (hw : ∀ r ∈ rows, 0 ≤ weight p r) (bounds : RowBounds rows e a b) :
    ViewSound q rows p e a (scenario q rows p) := by
  let total := weightedBand rows (weight p) Row.evidence
  have hb : MassBound total (trueMass rows p e) :=
    weighted_mass_enclosed rows (weight p) Row.evidence (fun r => e r.key) hw (fun r hr => (bounds r hr).1)
  have splitMass := partition rows p e a b bounds
  by_cases yes : 0 < total.1
  · have selected : scenario q rows p = boundedView q rows p total := if_pos yes
    rw [selected]
    have positive := hb.positive_of_lower yes
    refine ⟨hb,Or.inl ⟨rfl,yes,positive,rfl,rfl,rfl⟩,?_,?_,?_⟩
    · intro band output
      cases output
      refine ⟨positive,?_⟩
      rw [splitMass]
      exact weighted_probability_encloses rows (weight p) Row.event Row.complement
        (fun r => a r.key) (fun r => b r.key) hw (fun r hr => (bounds r hr).2.1)
        (fun r hr => (bounds r hr).2.2.1) (splitMass ▸ positive)
    · intro cal hc band output
      have found : calibrationProbability cal (boundedView q rows p total) =
          some (groupBand rows p total cal) :=
        lookup_mapped id (groupBand rows p total) q.labels (by simpa using labels) hc
      have eq := Option.some.inj (output.symm.trans found)
      rw [eq]
      exact ⟨positive,grouped_probability_encloses rows (fun r => r.key.1 == cal)
        (weight p) Row.evidence (fun r => e r.key) hw (fun r hr => (bounds r hr).1) positive⟩
    · intro r hr band output
      have found : jointProbability r.key (boundedView q rows p total) = some (pairBand p total r) :=
        lookup_mapped Row.key (pairBand p total) rows keys hr
      have eq := Option.some.inj (output.symm.trans found)
      rw [eq]
      exact ⟨positive,selected_probability_encloses rows (weight p) Row.evidence (fun s => e s.key)
        hw (fun s hs => (bounds s hs).1) positive r hr⟩
  · have lo : total.1 = 0 := le_antisymm (le_of_not_gt yes) hb.nonnegative
    by_cases zero : total.2 = 0
    · have selected : scenario q rows p = ⟨"ZERO_EVIDENCE",total,none,none,none⟩ := by
        change (if 0 < total.1 then _ else if total.2 = 0 then _ else _) = _
        rw [if_neg yes,if_pos zero]
      rw [selected]
      exact ⟨hb,Or.inr (Or.inl ⟨rfl,zero,hb.zero_of_upper zero,rfl,rfl,rfl⟩),
        ratio_none _ _,fun _ _ => ratio_none _ _,fun _ _ => ratio_none _ _⟩
    · have ordered : total.1 ≤ total.2 := by exact_mod_cast hb.lower.trans hb.upper
      have high : 0 < total.2 := lt_of_le_of_ne (lo ▸ ordered) (Ne.symm zero)
      have selected : scenario q rows p = ⟨"POSITIVE_NORMALIZER_UNRESOLVED",total,none,none,none⟩ := by
        change (if 0 < total.1 then _ else if total.2 = 0 then _ else _) = _
        rw [if_neg yes,if_neg zero]
      rw [selected]
      exact ⟨hb,Or.inr (Or.inr ⟨rfl,lo,high,rfl,rfl,rfl⟩),
        ratio_none _ _,fun _ _ => ratio_none _ _,fun _ _ => ratio_none _ _⟩

private theorem allHull_sound (get : View → Option Band) {rs : Reports} {name v part total}
    (member : (name,v) ∈ rs) (one : RatioSound (get v) part total) : RatioSound (allHull get rs) part total := by
  intro band h
  obtain ⟨bands,all,range⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨small,inside,entry⟩ := CalibratedPosteriorStudy.map_some_member
    (fun x : String × View => get x.2) rs all member
  obtain ⟨positive,within⟩ := one small entry
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains range inside _ within⟩

private theorem gather_sound {κ : Type*} (keys : List κ) (get : κ → Option Band)
    {k part total} (member : k ∈ keys) (one : RatioSound (get k) part total) :
    NamedHullSound (gather keys get) k part total := by
  intro values gathered
  obtain ⟨kv,inTable,output⟩ := CalibratedPosteriorStudy.map_some_member
    (fun key => (get key).map (fun band => (key,band))) keys gathered member
  cases chosen : get k with
  | none => simp [chosen] at output
  | some band =>
    have eq : (k,band) = kv := by simpa [chosen] using output
    exact ⟨band,by simpa only [eq] using inTable,one band chosen⟩

/-- Every named prior conditions the explicitly registered joint weights on the
same fitted evidence. The calibration marginal sums whole joint masses before
normalization. Each hull encloses every defined constituent probability. -/
theorem sound (q : Registration) (rows : List Row) (ok : validRows q rows = true) : Sound q rows := by
  intro e a b bounds name p prior
  obtain ⟨roster,keys,labels,priors⟩ := of_decide_eq_true ok
  have weighted := (priors (name,p) prior).2.2
  let v := scenario q rows p
  let rs := report q rows
  have used : (name,v) ∈ rs := List.mem_map.mpr ⟨(name,p),prior,rfl⟩
  have one := scenario_sound q rows p e a b labels keys weighted bounds
  refine ⟨used,one,allHull_sound View.target used one.target,?_,?_,?_,?_,partition rows p e a b bounds⟩
  · intro cal hc
    exact gather_sound q.labels _ hc (allHull_sound (calibrationProbability cal) used (one.calibration cal hc))
  · intro r hr
    have member : r.key ∈ q.keys := roster ▸ List.mem_map.mpr ⟨r,hr,rfl⟩
    exact gather_sound q.keys _ member (allHull_sound (jointProbability r.key) used (one.joint r hr))
  · exact weighted_mass_enclosed rows (weight p) Row.event (fun r => a r.key) weighted (fun r hr => (bounds r hr).2.1)
  · exact weighted_mass_enclosed rows (weight p) Row.complement (fun r => b r.key) weighted (fun r hr => (bounds r hr).2.2.1)

#print axioms sound
#print axioms kind_exact
end SciCert.UQ.CalibrationMixturePosterior
