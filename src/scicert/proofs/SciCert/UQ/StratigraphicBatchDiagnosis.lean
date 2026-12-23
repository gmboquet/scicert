import SciCert.UQ.StratigraphicReadingUpdate

/-! Compare the full release with single readings and single omissions.
Every group keeps the original dates, fitted likelihood and physical prior. -/
namespace SciCert.UQ.StratigraphicBatchDiagnosis

open AffinePolygonMoments (Band)
open StratigraphicReadingScore (Readings)
open StratigraphicPosteriorOriginals (Reconstruction WorldId Prior mapM_output)
open StratigraphicPosteriorReports (mass weight weightsOK weightsOK_lookup)
open StratigraphicPriorSensitivity (normalizer)
open CalibratedPosteriorBounds (MassBound weighted_mass_enclosed)
open StratigraphicReadingUpdate (Replay rowsOf)

abbrev Comparisons := List (Readings × List Replay)

def without (q : Readings) (omitted : String) : Readings :=
  q.filter (fun p => p.1 != omitted)

def subsetRequests (q : Readings) : List Readings :=
  ((q.map fun p => [p]) ++ (q.map fun p => without q p.1)).eraseDups

def comparison (s : Reconstruction) (q : Readings) (phase : Bool) : Option Comparisons :=
  (subsetRequests q).mapM fun selected =>
    (StratigraphicReadingUpdate.replay s selected phase).map (fun rs => (selected,rs))

def checks (s : Reconstruction) (q : Readings) (cs : Comparisons) : Bool :=
  decide (2 ≤ q.length ∧ cs.map Prod.fst = subsetRequests q) &&
    cs.all (fun (selected,replays) => StratigraphicReadingUpdate.checks s selected replays)

def positive (bands : List (String × Band)) : Bool :=
  bands.all fun (_, b) => decide (0 < b.1)

inductive Status
  | positiveJoint | individuallyPositiveJointlyZero | zeroJoint | unresolved
  deriving DecidableEq

def Status.wire : Status → String
  | .positiveJoint => "POSITIVE_JOINT_EVIDENCE"
  | .individuallyPositiveJointlyZero => "INDIVIDUALLY_POSITIVE_JOINTLY_ZERO"
  | .zeroJoint => "ZERO_JOINT_EVIDENCE"
  | .unresolved => "JOINT_EVIDENCE_UNRESOLVED"

def status (joint : Band) (individual : List (String × Band)) : Status :=
  if 0 < joint.1 then .positiveJoint
  else if joint.2 = 0 then
    if positive individual then .individuallyPositiveJointlyZero else .zeroJoint
  else .unresolved

structure Report where
  state : String
  joint : Band
  individual : List (String × Band)
  omitOne : List (String × Band)
  zeroWithPositiveOmissions : Bool
  deriving DecidableEq

abbrev Reports := List (String × Report)

def report (q : Readings) (full : List Replay) (cs : Comparisons) (p : Prior) : Option Report := do
  let select (qs : Readings) := (cs.lookup qs).map (fun rs => normalizer (rowsOf rs) p)
  let individual ← q.mapM fun reading => (select [reading]).map (fun b => (reading.1,b))
  let omitted ← q.mapM fun reading => (select (without q reading.1)).map (fun b => (reading.1,b))
  let z := normalizer (rowsOf full) p
  return ⟨(status z individual).wire,z,individual,omitted,decide (z.2 = 0) && positive omitted⟩

def reports (s : Reconstruction) (q : Readings) (full : List Replay) (cs : Comparisons) : Option Reports :=
  s.priors.mapM fun (name,p) => (report q full cs p).map (fun v => (name,v))

theorem comparison_original {s q phase cs} (opened : comparison s q phase = some cs)
    {entry : Readings × List Replay} (used : entry ∈ cs) :
    entry.1 ∈ subsetRequests q ∧ StratigraphicReadingUpdate.replay s entry.1 phase = some entry.2 := by
  obtain ⟨selected,listed,decoded⟩ := mapM_output _ (subsetRequests q) opened used
  obtain ⟨rs,checked,published⟩ := Option.map_eq_some_iff.mp decoded
  have shape : (selected,rs) = entry := published
  subst entry
  exact ⟨listed,checked⟩

private theorem member_of_lookup {cs : Comparisons} {q : Readings} {rs : List Replay}
    (looked : cs.lookup q = some rs) : (q,rs) ∈ cs := by
  induction cs with
  | nil => simp at looked
  | cons entry rest ih =>
    rcases entry with ⟨keys,rows⟩
    by_cases same : keys = q
    · subst keys
      have eq : rows = rs := Option.some.inj (by simpa [List.lookup_cons] using looked)
      subst rs
      simp
    · apply List.mem_cons_of_mem _
      have unequal : (q == keys) = false := beq_false_of_ne (Ne.symm same)
      exact ih (by simpa only [List.lookup_cons,unequal] using looked)

private theorem comparison_band {q : Readings} {cs : Comparisons} {p : Prior}
    (pick : String × ℚ → Readings) {table : List (String × Band)}
    (built : q.mapM (fun r => ((cs.lookup (pick r)).map (fun rows => normalizer (rowsOf rows) p)).map
      (fun b => (r.1,b))) = some table)
    {name b} (used : (name,b) ∈ table) :
    ∃ r ∈ q, r.1 = name ∧ ∃ rows, (pick r,rows) ∈ cs ∧ normalizer (rowsOf rows) p = b := by
  obtain ⟨r,selected,encoded⟩ := mapM_output _ q built used
  obtain ⟨band,computed,published⟩ := Option.map_eq_some_iff.mp encoded
  obtain ⟨rows,looked,value⟩ := Option.map_eq_some_iff.mp computed
  have label : (r.1,band) = (name,b) := published
  have reading : normalizer (rowsOf rows) p = band := value
  exact ⟨r,selected,congrArg Prod.fst label,rows,member_of_lookup looked,reading.trans (congrArg Prod.snd label)⟩

structure Report.Original (r : Report) (q : Readings) (full : List Replay) (cs : Comparisons) (p : Prior) : Prop where
  joint : normalizer (rowsOf full) p = r.joint
  individual : ∀ name b, (name,b) ∈ r.individual →
    ∃ reading ∈ q, reading.1 = name ∧ ∃ rows, ([reading],rows) ∈ cs ∧ normalizer (rowsOf rows) p = b
  omitOne : ∀ name b, (name,b) ∈ r.omitOne →
    ∃ reading ∈ q, reading.1 = name ∧ ∃ rows, (without q name,rows) ∈ cs ∧ normalizer (rowsOf rows) p = b
  status : r.state = (status r.joint r.individual).wire
  positiveOmissions : r.zeroWithPositiveOmissions = (decide (r.joint.2 = 0) && positive r.omitOne)

theorem report_original {q full cs p r} (computed : report q full cs p = some r) :
    r.Original q full cs p := by
  obtain ⟨i,individual,next⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨o,omitted,published⟩ := Option.bind_eq_some_iff.mp next
  let z := normalizer (rowsOf full) p
  have shape : (⟨(status z i).wire,z,i,o,decide (z.2 = 0) && positive o⟩ : Report) = r := Option.some.inj published
  subst r
  refine ⟨rfl,?_,?_,rfl,rfl⟩
  · intro _ _ used
    exact comparison_band (fun x => [x]) individual used
  · intro name _ used
    obtain ⟨reading,enrolled,label,rows,selected,band⟩ := comparison_band (fun x => without q x.1) omitted used
    exact ⟨reading,enrolled,label,rows,by simpa only [label] using selected,band⟩

noncomputable section

open StratigraphicJointMeasure (SignalFamily)

def EvidenceEnclosed (s : Reconstruction) (phase : Bool) (q : Readings)
    (rows : List Replay) (p : Prior) (signals : SignalFamily s) : Prop :=
  ∃ originals : ∀ r ∈ rows, r.Original s q phase,
    ∀ a b : WorldId → ℝ, StratigraphicReadingUpdate.Physical q originals signals a b →
      MassBound (normalizer (rowsOf rows) p) (mass (rowsOf rows) p (fun id => a id + b id))

private theorem evidence_enclosed {s q phase rows} (opened : StratigraphicReadingUpdate.replay s q phase = some rows)
    (checked : StratigraphicReadingUpdate.checks s q rows = true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    {name p} (adopted : (name,p) ∈ s.priors) (signals : SignalFamily s) :
    EvidenceEnclosed s phase q rows p signals := by
  have rest := (Bool.and_eq_true_iff.mp checked).2
  have weights := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).2).1
  let originals : ∀ r ∈ rows, r.Original s q phase := fun _ used => StratigraphicReadingUpdate.original opened used
  refine ⟨originals,?_⟩
  intro a b physical
  let rs := rowsOf rows
  have enclosed := StratigraphicReadingUpdate.physical_bounds originals checked source geometry separation signals a b physical
  have signs (r) (used : r ∈ rs) := (weightsOK_lookup weights adopted used).2
  exact weighted_mass_enclosed rs (fun r => weight p r.1) (fun r => r.2.masses.evidence)
    (fun r => a r.1 + b r.1) signs (fun r used => (enclosed r used).evidence)

/-- All compared evidences refer to one admissible physical signal family.
Each comparison removes only the specified new likelihood factors. -/
def Sound (s : Reconstruction) (q : Readings) (phase : Bool) (full : List Replay) (cs : Comparisons) : Prop :=
  ∀ name p, (name,p) ∈ s.priors → ∀ signals : SignalFamily s,
    EvidenceEnclosed s phase q full p signals ∧
    ∀ entry ∈ cs, entry.1 ∈ subsetRequests q ∧ EvidenceEnclosed s phase entry.1 entry.2 p signals

theorem sound {s q phase full cs} (joint : StratigraphicReadingUpdate.replay s q phase = some full)
    (opened : comparison s q phase = some cs) (checked : StratigraphicReadingUpdate.checks s q full = true)
    (compared : checks s q cs = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    Sound s q phase full cs := by
  intro name p adopted signals
  refine ⟨evidence_enclosed joint checked source geometry separation adopted signals,?_⟩
  intro entry used
  obtain ⟨listed,replayed⟩ := comparison_original opened used
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp compared).2 entry used
  exact ⟨listed,evidence_enclosed replayed valid source geometry separation adopted signals⟩

def PublishedSound (s : Reconstruction) (q : Readings) (phase : Bool) (full : List Replay)
    (cs : Comparisons) (published : Reports) : Prop :=
  ∀ name r, (name,r) ∈ published →
    ∃ p, (name,p) ∈ s.priors ∧ r.Original q full cs p ∧
      ∀ signals : SignalFamily s, EvidenceEnclosed s phase q full p signals ∧
        ∀ entry ∈ cs, EvidenceEnclosed s phase entry.1 entry.2 p signals

theorem published_sound {s q phase full cs published} (source : Sound s q phase full cs)
    (computed : reports s q full cs = some published) : PublishedSound s q phase full cs published := by
  intro name r used
  obtain ⟨scenario,adopted,assembled⟩ := mapM_output _ s.priors computed used
  obtain ⟨summary,reported,encoded⟩ := Option.map_eq_some_iff.mp assembled
  have label : (scenario.1,summary) = (name,r) := encoded
  obtain ⟨nameEq,reportEq⟩ := Prod.mk.inj label
  have named : (name,scenario.2) ∈ s.priors := by
    rw [← nameEq]
    exact adopted
  have accepted : report q full cs scenario.2 = some r := by
    rw [← reportEq]
    exact reported
  refine ⟨scenario.2,named,report_original accepted,?_⟩
  intro signals
  obtain ⟨joint,each⟩ := source name scenario.2 named signals
  exact ⟨joint,fun entry h => (each entry h).2⟩

/-- A positive lower bound rules out zero evidence. A zero upper bound
establishes zero mass, including the case of a null common support. -/
theorem diagnosis_sound {joint : Band} {individual omitted : List (String × Band)} {z : ℝ}
    {single omission : String → ℝ} (full : MassBound joint z)
    (singles : ∀ name b, (name,b) ∈ individual → MassBound b (single name))
    (leaveOne : ∀ name b, (name,b) ∈ omitted → MassBound b (omission name)) :
    (status joint individual = .positiveJoint → 0 < z) ∧
    (status joint individual = .individuallyPositiveJointlyZero →
      z = 0 ∧ ∀ name b, (name,b) ∈ individual → 0 < single name) ∧
    (status joint individual = .zeroJoint → z = 0) ∧
    ((decide (joint.2 = 0) && positive omitted) = true →
      z = 0 ∧ ∀ name b, (name,b) ∈ omitted → 0 < omission name) := by
  have positive_each {bands : List (String × Band)} {f : String → ℝ}
      (enclosed : ∀ name b, (name,b) ∈ bands → MassBound b (f name))
      (positiveBands : positive bands = true) (name : String) (b : Band) (used : (name,b) ∈ bands) :
      0 < f name :=
    (enclosed name b used).positive_of_lower (of_decide_eq_true (List.all_eq_true.mp positiveBands (name,b) used))
  refine ⟨?_,?_,?_,?_⟩
  · intro checked
    by_cases p : 0 < joint.1
    · exact full.positive_of_lower p
    · by_cases zero : joint.2 = 0 <;> cases singlePositive : positive individual <;>
        simp [status,p,zero,singlePositive] at checked
  · intro checked
    by_cases p : 0 < joint.1
    · simp [status,p] at checked
    · by_cases zero : joint.2 = 0
      · cases success : positive individual
        · simp [status,p,zero,success] at checked
        · exact ⟨full.zero_of_upper zero,positive_each singles success⟩
      · simp [status,p,zero] at checked
  · intro checked
    by_cases zero : joint.2 = 0
    · exact full.zero_of_upper zero
    · by_cases p : 0 < joint.1 <;> simp [status,p,zero] at checked
  · intro checked
    obtain ⟨zero,success⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨full.zero_of_upper (of_decide_eq_true zero),positive_each leaveOne success⟩

#print axioms comparison_original
#print axioms report_original
#print axioms sound
#print axioms published_sound
#print axioms diagnosis_sound
end
end SciCert.UQ.StratigraphicBatchDiagnosis
