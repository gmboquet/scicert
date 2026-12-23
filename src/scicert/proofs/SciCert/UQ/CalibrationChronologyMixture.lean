import SciCert.UQ.CalibrationChronologyCells
import SciCert.UQ.CalibratedPosteriorStudyBounds

/-! Weight the original conditional likelihoods with the registered joint
calibration, world and chronology prior before normalizing any probability. -/
namespace SciCert.UQ.CalibrationChronologyMixture

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds
open CalibratedPosteriorMixture (probability subtractEndpoints)
open CalibrationChronologyCells (Cell)

structure Key where
  calibration : String
  world : String
  mode : String
  deriving DecidableEq

abbrev Row := Key × Cell
abbrev Prior := List (Key × ℚ)

inductive Query where
  | target
  | forecast
  | order (direction : Direction)
  | calibration (id : String)
  | world (id : String)
  | mode (id : String)
  | pair (calibration world : String)
  | triple (key : Key)
  deriving DecidableEq

structure Roster where
  calibrations : List String
  worlds : List String
  modes : List String
  predictive : Bool
  ordered : Bool
  deriving DecidableEq

def Roster.pairs (roster : Roster) : List (String × String) :=
  roster.calibrations.flatMap fun c => roster.worlds.map fun w => (c,w)

def Roster.keys (roster : Roster) : List Key :=
  roster.pairs.flatMap fun (c,w) => roster.modes.map fun m => ⟨c,w,m⟩

def Roster.queries (roster : Roster) : List Query :=
  [.target] ++ (if roster.predictive then [.forecast] else []) ++
  (if roster.ordered then [.order .before,.order .after,.order .tie] else []) ++
  roster.calibrations.map Query.calibration ++ roster.worlds.map Query.world ++ roster.modes.map Query.mode ++
  roster.pairs.map (fun (c,w) => Query.pair c w) ++ roster.keys.map Query.triple

inductive Mass where
  | evidence
  | event
  | complement
  | future
  | futureComplement
  | order (direction : Direction)
  | orderComplement (direction : Direction)
  deriving DecidableEq

def band (r : Row) (m : Mass) : Band :=
  let fitted := r.2.fitted.getD ⟨(0,0),(0,0),(0,0)⟩
  let fresh := r.2.future.getD ⟨(0,0),(0,0),(0,0)⟩
  match m with
  | .evidence => fitted.evidence
  | .event => fitted.event
  | .complement => fitted.complement
  | .future => fresh.event
  | .futureComplement => fresh.complement
  | .order d => ((r.2.order.map (fun order => order.byDirection d)).getD ((0,0),(0,0))).1
  | .orderComplement d => ((r.2.order.map (fun order => order.byDirection d)).getD ((0,0),(0,0))).2

def weight (p : Prior) (r : Row) : ℚ := (p.lookup r.1).getD 0

def valid (roster : Roster) (rows : List Row) (priors : List (String × Prior)) : Bool :=
  decide (rows.map Prod.fst = roster.keys ∧ (rows.map Prod.fst).Nodup ∧
    priors ≠ [] ∧ (priors.map Prod.fst).Nodup ∧
    ∀ i ∈ priors, i.2.map Prod.fst = roster.keys ∧ (i.2.map Prod.snd).sum = 1 ∧
      ∀ r ∈ rows, 0 ≤ weight i.2 r ∧ (weight i.2 r = 0 ∨ 0 < r.2.volume))

def selectsGroup (q : Query) (r : Row) : Bool :=
  match q with
  | .calibration c => decide (r.1.calibration = c)
  | .world w => decide (r.1.world = w)
  | .mode m => decide (r.1.mode = m)
  | .pair c w => decide (r.1.calibration = c ∧ r.1.world = w)
  | .triple key => decide (r.1 = key)
  | .target | .forecast | .order _ => false

def normalizerBand (rows : List Row) (p : Prior) : Band :=
  weightedBand rows (weight p) fun r => band r .evidence

private def massBand (rows : List Row) (p : Prior) (m : Mass) : Band :=
  weightedBand rows (weight p) fun r => band r m

private def groupBand (rows : List Row) (p : Prior) (q : Query) : Band :=
  let part := normalizerBand (rows.filter (selectsGroup q)) p
  probability part (subtractEndpoints (normalizerBand rows p) part)

def queryBand (rows : List Row) (p : Prior) (q : Query) : Band :=
  match q with
  | .target => probability (massBand rows p .event) (massBand rows p .complement)
  | .forecast => probability (massBand rows p .future) (massBand rows p .futureComplement)
  | .order d => probability (massBand rows p (.order d)) (massBand rows p (.orderComplement d))
  | other => groupBand rows p other

structure View where
  status : String
  evidence : Band
  bounds : Option (List (Query × Band))
  deriving DecidableEq

def scenario (roster : Roster) (rows : List Row) (p : Prior) : View :=
  let total := normalizerBand rows p
  if 0 < total.1 then
    ⟨"BOUNDED",total,some (roster.queries.map fun q => (q,queryBand rows p q))⟩
  else if total.2 = 0 then ⟨"ZERO_EVIDENCE",total,none⟩
  else ⟨"POSITIVE_NORMALIZER_UNRESOLVED",total,none⟩

abbrev Reports := List (String × View)

def reports (roster : Roster) (rows : List Row) (priors : List (String × Prior)) : Reports :=
  priors.map fun (name,prior) => (name,scenario roster rows prior)

def hull (rs : Reports) (q : Query) : Option Band := do
  let candidates ← rs.mapM fun r => r.2.bounds.bind (fun b => b.lookup q)
  CalibratedPosteriorStudy.hull? candidates

def hulls (roster : Roster) (rs : Reports) : Option (List (Query × Band)) :=
  roster.queries.mapM fun q => (hull rs q).map (fun b => (q,b))

private def points (v : View) : Bool :=
  match v.bounds with
  | none => false
  | some bs => (v.evidence.1 == v.evidence.2) && bs.all (fun k => k.2.1 == k.2.2)

def kind (rs : Reports) : String :=
  if rs.all (fun r => r.2.status == "ZERO_EVIDENCE") then "zero-evidence"
  else if rs.all (fun r => r.2.bounds.isNone) then "unresolved"
  else if rs.any (fun r => r.2.bounds.isNone) then "partially-defined-posterior"
  else if rs.all (fun r => points r.2) then "exact-posterior-quantities"
  else "outer-enclosure"

noncomputable section

abbrev Masses := Row → Mass → ℝ

def RowBounds (roster : Roster) (rows : List Row) (measure : Masses) : Prop :=
  ∀ r ∈ rows,
    (∀ m, MassBound (band r m) (measure r m)) ∧
    measure r .evidence = measure r .event + measure r .complement ∧
    (roster.predictive = true → measure r .evidence = measure r .future + measure r .futureComplement) ∧
    (roster.ordered = true → ∀ d, measure r .evidence = measure r (.order d) + measure r (.orderComplement d))

def trueMass (rows : List Row) (p : Prior) (measure : Masses) (m : Mass) : ℝ :=
  weightedMass rows (weight p) fun r => measure r m

def numerator (rows : List Row) (p : Prior) (measure : Masses) (q : Query) : ℝ :=
  match q with
  | .target => trueMass rows p measure .event
  | .forecast => trueMass rows p measure .future
  | .order d => trueMass rows p measure (.order d)
  | other => trueMass (rows.filter (selectsGroup other)) p measure .evidence

def RatioSound (bounds : Option Band) (part total : ℝ) : Prop :=
  ∀ b, bounds = some b → 0 < total ∧ Contains b (part / total)

structure ViewSound (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses) (view : View) : Prop where
  normalizer : MassBound view.evidence (trueMass rows p measure .evidence)
  status :
    (view.status = "BOUNDED" ∧ 0 < trueMass rows p measure .evidence ∧ view.bounds.isSome = true) ∨
    (view.status = "ZERO_EVIDENCE" ∧ trueMass rows p measure .evidence = 0 ∧ view.bounds = none) ∨
    (view.status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧ view.evidence.1 = 0 ∧ 0 < view.evidence.2 ∧ view.bounds = none)
  bounds : ∀ q ∈ roster.queries, RatioSound (view.bounds.bind fun bs => bs.lookup q)
    (numerator rows p measure q) (trueMass rows p measure .evidence)

private theorem add_fitted (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses)
    (values : RowBounds roster rows measure) :
    trueMass rows p measure .evidence = trueMass rows p measure .event + trueMass rows p measure .complement := by
  unfold trueMass
  rw [← weightedMass_add]
  unfold weightedMass
  apply congrArg List.sum
  exact List.map_congr_left (fun r hr => by dsimp only; rw [(values r hr).2.1])

private theorem add_forecast (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses)
    (values : RowBounds roster rows measure) (forecast : roster.predictive = true) :
    trueMass rows p measure .evidence = trueMass rows p measure .future + trueMass rows p measure .futureComplement := by
  unfold trueMass
  rw [← weightedMass_add]
  unfold weightedMass
  apply congrArg List.sum
  exact List.map_congr_left (fun r hr => by dsimp only; rw [(values r hr).2.2.1 forecast])

private theorem add_order (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses)
    (values : RowBounds roster rows measure) (ordered : roster.ordered = true) (d : Direction) :
    trueMass rows p measure .evidence =
      trueMass rows p measure (.order d) + trueMass rows p measure (.orderComplement d) := by
  unfold trueMass
  rw [← weightedMass_add]
  unfold weightedMass
  apply congrArg List.sum
  exact List.map_congr_left (fun r hr => by dsimp only; rw [(values r hr).2.2.2 ordered d])

private theorem forecast_enabled {roster : Roster} (member : Query.forecast ∈ roster.queries) :
    roster.predictive = true := by
  cases flag : roster.predictive
  · cases order : roster.ordered <;> simp [Roster.queries,flag,order] at member
  · rfl

private theorem order_enabled {roster : Roster} {d : Direction} (member : Query.order d ∈ roster.queries) :
    roster.ordered = true := by
  cases flag : roster.ordered
  · cases forecast : roster.predictive <;> simp [Roster.queries,flag,forecast] at member
  · rfl

theorem query_sound (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses)
    (sign : ∀ r ∈ rows, 0 ≤ weight p r) (values : RowBounds roster rows measure)
    (positive : 0 < trueMass rows p measure .evidence) (q : Query) (member : q ∈ roster.queries) :
    Contains (queryBand rows p q) (numerator rows p measure q / trueMass rows p measure .evidence) := by
  have group (key : Query) : Contains (groupBand rows p key)
      (trueMass (rows.filter (selectsGroup key)) p measure .evidence / trueMass rows p measure .evidence) :=
    grouped_probability_encloses rows (selectsGroup key) (weight p) (fun r => band r .evidence) (fun r => measure r .evidence)
      sign (fun r hr => (values r hr).1 .evidence) positive
  have fromPartition (a b : Mass) (parted : trueMass rows p measure .evidence = trueMass rows p measure a + trueMass rows p measure b) :
      Contains (probability (massBand rows p a) (massBand rows p b))
        (trueMass rows p measure a / trueMass rows p measure .evidence) := by
    rw [parted]
    exact weighted_probability_encloses rows (weight p) (fun r => band r a) (fun r => band r b)
      (fun r => measure r a) (fun r => measure r b) sign (fun r hr => (values r hr).1 a)
      (fun r hr => (values r hr).1 b) (by
        change 0 < trueMass rows p measure a + trueMass rows p measure b
        rwa [← parted])
  cases q with
  | target => exact fromPartition .event .complement (add_fitted roster rows p measure values)
  | forecast =>
    have enabled := forecast_enabled member
    exact fromPartition .future .futureComplement (add_forecast roster rows p measure values enabled)
  | order d =>
    have enabled := order_enabled member
    exact fromPartition (.order d) (.orderComplement d) (add_order roster rows p measure values enabled d)
  | calibration c => exact group (.calibration c)
  | world w => exact group (.world w)
  | mode m => exact group (.mode m)
  | pair c w => exact group (.pair c w)
  | triple k => exact group (.triple k)

private theorem filtered_nonnegative_le {α : Type*} (rows : List α) (test : α → Bool) (f : α → ℝ)
    (sign : ∀ r ∈ rows, 0 ≤ f r) : ((rows.filter test).map f).sum ≤ (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    have later := ih (fun x hx => sign x (List.mem_cons_of_mem r hx))
    have here := sign r (by simp)
    cases chosen : test r <;> simp [List.filter_cons,chosen] <;> linarith

/-- A zero fitted normalizer has no mass for any admissible posterior event. -/
theorem numerator_at_zero (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses)
    (sign : ∀ r ∈ rows, 0 ≤ weight p r) (values : RowBounds roster rows measure)
    (q : Query) (member : q ∈ roster.queries) (zero : trueMass rows p measure .evidence = 0) :
    numerator rows p measure q = 0 := by
  have massNonnegative {b : Band} {x : ℝ} (h : MassBound b x) : 0 ≤ x :=
    (by exact_mod_cast h.nonnegative : (0:ℝ) ≤ b.1).trans h.lower
  have nonnegative (mass : Mass) : 0 ≤ trueMass rows p measure mass :=
    massNonnegative (weighted_mass_enclosed rows (weight p) (fun r => band r mass) (fun r => measure r mass)
      sign (fun r hr => (values r hr).1 mass))
  have grouped (key : Query) : trueMass (rows.filter (selectsGroup key)) p measure .evidence = 0 := by
    have present (r : Row) (hr : r ∈ rows.filter (selectsGroup key)) : r ∈ rows := (List.mem_filter.mp hr).1
    have part : 0 ≤ trueMass (rows.filter (selectsGroup key)) p measure .evidence :=
      massNonnegative (weighted_mass_enclosed _ (weight p) (fun r => band r .evidence) (fun r => measure r .evidence)
        (fun r hr => sign r (present r hr)) (fun r hr => (values r (present r hr)).1 .evidence))
    have le : trueMass (rows.filter (selectsGroup key)) p measure .evidence ≤ trueMass rows p measure .evidence :=
      filtered_nonnegative_le rows (selectsGroup key) _ (fun r hr =>
        mul_nonneg (by exact_mod_cast sign r hr) (massNonnegative ((values r hr).1 .evidence)))
    exact le_antisymm (le.trans (le_of_eq zero)) part
  have split (yes no : Mass) (partition : trueMass rows p measure .evidence =
      trueMass rows p measure yes + trueMass rows p measure no) : trueMass rows p measure yes = 0 := by
    linarith only [partition,zero,nonnegative yes,nonnegative no]
  cases q with
  | target => exact split .event .complement (add_fitted roster rows p measure values)
  | forecast =>
    have enabled := forecast_enabled member
    exact split .future .futureComplement (add_forecast roster rows p measure values enabled)
  | order d =>
    have enabled := order_enabled member
    exact split (.order d) (.orderComplement d) (add_order roster rows p measure values enabled d)
  | calibration c => exact grouped (.calibration c)
  | world w => exact grouped (.world w)
  | mode m => exact grouped (.mode m)
  | pair c w => exact grouped (.pair c w)
  | triple k => exact grouped (.triple k)

theorem lookup_map_query (queries : List Query) (compute : Query → Band) (q : Query)
    (used : q ∈ queries) : (queries.map (fun x => (x,compute x))).lookup q = some (compute q) := by
  induction queries with
  | nil => cases used
  | cons head rest ih =>
    by_cases eq : q = head
    · subst head
      simp [List.lookup_cons]
    · have later : q ∈ rest := (List.mem_cons.mp used).resolve_left eq
      have different : (q == head) = false := by
        change decide (q = head) = false
        simp [eq]
      simpa [List.lookup_cons, different] using ih later

theorem scenario_sound (roster : Roster) (rows : List Row) (p : Prior) (measure : Masses)
    (sign : ∀ r ∈ rows, 0 ≤ weight p r) (values : RowBounds roster rows measure) :
    ViewSound roster rows p measure (scenario roster rows p) := by
  have normal := weighted_mass_enclosed rows (weight p) (fun r => band r .evidence) (fun r => measure r .evidence)
    sign (fun r hr => (values r hr).1 .evidence)
  unfold scenario
  dsimp only
  split
  · rename_i positive
    have pos := normal.positive_of_lower positive
    refine ⟨normal,Or.inl ⟨rfl,pos,rfl⟩,?_⟩
    intro q used b eq
    change (roster.queries.map (fun x => (x,queryBand rows p x))).lookup q = some b at eq
    rw [lookup_map_query _ _ q used] at eq
    cases Option.some.inj eq
    exact ⟨pos,query_sound roster rows p measure sign values pos q used⟩
  · rename_i insufficient
    split
    · rename_i zero
      exact ⟨normal,Or.inr (Or.inl ⟨rfl,normal.zero_of_upper zero,rfl⟩),by simp [RatioSound]⟩
    · rename_i upper
      have low : (normalizerBand rows p).1 = 0 := le_antisymm (le_of_not_gt insufficient) normal.nonnegative
      have high : 0 ≤ (normalizerBand rows p).2 := normal.nonnegative.trans (by
        exact_mod_cast normal.lower.trans normal.upper)
      exact ⟨normal,Or.inr (Or.inr ⟨rfl,low,lt_of_le_of_ne high (Ne.symm upper),rfl⟩),by simp [RatioSound]⟩

/-- Every published hull contains the physical probability from each of its
named priors. No hull is emitted when a named prior has undefined evidence. -/
theorem posterior_sound (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (measure : Masses)
    (validRows : valid roster rows priors = true) (values : RowBounds roster rows measure) :
    ∀ name p, (name,p) ∈ priors →
      ViewSound roster rows p measure (scenario roster rows p) ∧
      ∀ q ∈ roster.queries, RatioSound (hull (reports roster rows priors) q)
        (numerator rows p measure q) (trueMass rows p measure .evidence) := by
  intro name p selected
  obtain ⟨_,_,_,_,original⟩ := of_decide_eq_true validRows
  have registered := original (name,p) selected
  have scenarioProof := scenario_sound roster rows p measure (fun r hr => (registered.2.2 r hr).1) values
  refine ⟨scenarioProof,?_⟩
  intro q used b computed
  unfold hull at computed
  obtain ⟨bands,all,h⟩ := Option.bind_eq_some_iff.mp computed
  have member : (name,scenario roster rows p) ∈ reports roster rows priors :=
    List.mem_map.mpr ⟨(name,p),selected,rfl⟩
  obtain ⟨value,present,reported⟩ := CalibratedPosteriorStudy.map_some_member
    (fun r : String × View => r.2.bounds.bind (fun bs => bs.lookup q)) _ all member
  obtain ⟨positive,inside⟩ := scenarioProof.bounds q used value reported
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains h present _ inside⟩

#print axioms scenario_sound
#print axioms posterior_sound
end
end SciCert.UQ.CalibrationChronologyMixture
