import SciCert.UQ.CoupledChronologyOriginals
import SciCert.UQ.CoupledChronologyPrior

/-! Posterior probabilities with two finite mixtures. The registered lag
components define a probability measure inside each physical world. A named
history prior then weights the evidence from those worlds before conditioning. -/
namespace SciCert.UQ.CoupledChronologyMixture

open MeasureTheory
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass scaleBand)
open CalibratedPosteriorMixture (Prior probability subtractEndpoints)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyPrior (Component component worldBands priorMeasure)
open CoupledLagWindowMeasure (Bands lagSet targetSet)
open CoupledHistoryOriginals (World)
open CoupledPosteriorMeasure (WorldModel physicalLikelihood)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)

structure Row where
  components : List (String × Component)
  evidence : Band
  event : Band
  complement : Band
  deriving DecidableEq

abbrev Entry := String × Row
abbrev Rows := List Entry
abbrev WorldReports := List (String × Band)

structure View where
  status : String
  evidence : Band
  probability : Option Band
  worlds : Option WorldReports
  deriving DecidableEq

abbrev Reports := List (String × View)

def Row.bands (row : Row) : Bands := ⟨row.evidence,row.event,row.complement⟩

private def sourceWeights (q : Registration) (key : String) := (q.worldWeights.lookup key).getD []

def components (q : Registration) (r : Entry) : List (ℚ × Component) :=
  r.2.components.map fun (key,c) => (((sourceWeights q r.1).lookup key).getD 0,c)

def weight (p : Prior) (r : Entry) : ℚ := (p.lookup ("",r.1)).getD 0

private def priorOK (rows : Rows) (p : Prior) : Bool :=
  decide (p.length = rows.length ∧ (p.map Prod.fst).Nodup ∧ (rows.map (weight p)).sum = 1) &&
    rows.all fun r => (p.lookup ("",r.1)).isSome && decide (0 ≤ weight p r)

private def rowOK {n} (q : Registration) (w : World n) (r : Entry) : Bool :=
  let ws := sourceWeights q r.1
  decide (w.steps = q.steps ∧ r.2.components.map (fun (k,c) => (k,c.band)) = q.windows ∧
    (ws.map Prod.fst).Perm (q.windows.map Prod.fst) ∧ 0 ≤ r.2.evidence.1 ∧ 0 ≤ r.2.event.1 ∧
    0 ≤ r.2.complement.1 ∧ worldBands (components q r) = some r.2.bands) &&
    r.2.components.all fun (_,c) => decide (component w q.withheld q.event q.first q.second c.band = some c)

def rowsOK {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows) : Bool :=
  (decide (q.windows ≠ [] ∧ (q.windows.map Prod.fst).Nodup ∧ q.priors ≠ [] ∧
    (q.priors.map Prod.fst).Nodup ∧ rows.map Prod.fst = q.roster.map Prod.fst ∧
    (rows.map Prod.fst).Nodup ∧ (q.worldWeights.map Prod.fst).Perm (rows.map Prod.fst)) &&
    q.priors.all fun entry => priorOK rows entry.2) &&
  rows.all fun r => match q.roster.lookup r.1 with
    | none => false
    | some pin => match lookup r.1 pin with
      | none => false
      | some w => rowOK q w r

private def evidence (r : Entry) := r.2.evidence
private def part (r : Entry) := r.2.event
private def other (r : Entry) := r.2.complement

private def worldBand (p : Prior) (total : Band) (r : Entry) : Band :=
  let a := scaleBand (weight p r) (evidence r)
  probability a (subtractEndpoints total a)

def scenario (rows : Rows) (p : Prior) : View :=
  let total := weightedBand rows (weight p) evidence
  if 0 < total.1 then
    ⟨"BOUNDED",total,some (probability (weightedBand rows (weight p) part) (weightedBand rows (weight p) other)),
      some (rows.map fun r => (r.1,worldBand p total r))⟩
  else if total.2 = 0 then ⟨"ZERO_EVIDENCE",total,none,none⟩
  else ⟨"POSITIVE_NORMALIZER_UNRESOLVED",total,none,none⟩

def report (q : Registration) (rows : Rows) : Reports := q.priors.map fun (name,p) => (name,scenario rows p)

private def allHull (get : View → Option Band) (rs : Reports) : Option Band := do
  let bands ← rs.mapM fun r => get r.2
  CalibratedPosteriorStudy.hull? bands

def hull := allHull View.probability

def worldProbability (name : String) (v : View) : Option Band := v.worlds.bind fun ws => ws.lookup name

def worldHulls (q : Registration) (rs : Reports) : Option WorldReports :=
  (q.roster.map Prod.fst).mapM fun name => do return (name, ← allHull (worldProbability name) rs)

structure WorldTargetView where
  status : String
  probability : Option Band
  deriving DecidableEq

def worldTargetView (r : Entry) : WorldTargetView :=
  if 0 < r.2.evidence.1 then ⟨"BOUNDED",some (probability r.2.event r.2.complement)⟩
  else if r.2.evidence.2 = 0 then ⟨"ZERO_EVIDENCE",none⟩
  else ⟨"POSITIVE_NORMALIZER_UNRESOLVED",none⟩

def worldTargetReports (rows : Rows) : List (String × WorldTargetView) :=
  rows.map fun r => (r.1,worldTargetView r)

def worldTargetKind (rows : Rows) : String :=
  let views := rows.map worldTargetView
  if views.all (fun v => v.probability.isSome) then
    if views.all (fun v => v.probability.any fun b => b.1 == b.2) then "exact-posterior-quantities" else "outer-enclosure"
  else if views.all (fun v => v.status == "ZERO_EVIDENCE") then "zero-evidence"
  else if views.any (fun v => v.probability.isSome) then "partially-defined-posterior" else "unresolved"

def worldTargetCandidate (r : Entry) : Option Band :=
  if r.2.evidence.2 = 0 then none else some ((worldTargetView r).probability.getD (0,1))

def worldTargetCandidates (rows : Rows) : List Band := rows.filterMap worldTargetCandidate

def worldMixtureTarget (rows : Rows) : Option Band :=
  if rows.any (fun r => (worldTargetView r).probability.isSome) then
    CalibratedPosteriorStudy.hull? (worldTargetCandidates rows)
  else none

def worldMixtureTargetKind (rows : Rows) : String :=
  if (worldMixtureTarget rows).isSome then "outer-enclosure" else worldTargetKind rows

abbrev WorldTargetAnchors (rows : Rows) := Fin rows.length × Fin rows.length

def worldTargetBracket (rows : Rows) (anchors : WorldTargetAnchors rows) : Option (Band × (String × String)) := do
  let left := rows.get anchors.1
  let right := rows.get anchors.2
  let a ← (worldTargetView left).probability
  let b ← (worldTargetView right).probability
  if a.2 ≤ b.1 then some ((a.2,b.1),(left.1,right.1)) else none

def worldEvidenceZero (rows : Rows) : Bool :=
  rows.all fun r => r.2.evidence.2 == 0

def worldTargetUpper (rows : Rows) : Option (List Band) :=
  match worldMixtureTarget rows with
  | some band => some [band]
  | none => if worldEvidenceZero rows then some [] else none

structure WorldTargetRange where
  attained : Option Band
  enclosure : Option (List Band)
  exact : Bool
  witnesses : Option (String × String)
  deriving DecidableEq

def worldTargetRange (rows : Rows) (anchors : Option (WorldTargetAnchors rows)) : WorldTargetRange :=
  let bracket := anchors.bind (worldTargetBracket rows)
  let attained := bracket.map Prod.fst
  let upper := worldTargetUpper rows
  ⟨attained,upper,decide (upper = some attained.toList),bracket.map Prod.snd⟩

def worldTargetRangeStatus (range : WorldTargetRange) : String :=
  match range.enclosure with
  | none => "unresolved"
  | some [] => "zero-evidence"
  | some (_ :: _) => if range.exact then "exact" else "bounded"

private def point (band : Band) : Bool := band.1 == band.2

private def allPoints (v : View) : Bool :=
  match v.probability, v.worlds with
  | some target, some ws => (point v.evidence && point target) && ws.all (fun w => point w.2)
  | _, _ => false

def kind (rs : Reports) : String :=
  if rs.all (fun r => r.2.status == "ZERO_EVIDENCE") then "zero-evidence"
  else if rs.all (fun r => r.2.probability.isNone) then "unresolved"
  else if rs.any (fun r => r.2.probability.isNone) then "partially-defined-posterior"
  else if rs.all (fun r => allPoints r.2) then "exact-posterior-quantities"
  else "outer-enclosure"

/-- The exact label applies to the published normalizer and target/world
probabilities of every named scenario. -/
theorem kind_exact {rs : Reports} (label : kind rs = "exact-posterior-quantities")
    {name : String} {v : View} (member : (name,v) ∈ rs) :
    v.evidence.1 = v.evidence.2 ∧ ∃ t ws, v.probability = some t ∧ v.worlds = some ws ∧
      t.1 = t.2 ∧ ∀ w ∈ ws, w.2.1 = w.2.2 := by
  unfold kind at label
  split at label
  · exact False.elim ((by decide : ("zero-evidence" : String) ≠ "exact-posterior-quantities") label)
  split at label
  · exact False.elim ((by decide : ("unresolved" : String) ≠ "exact-posterior-quantities") label)
  split at label
  · exact False.elim ((by decide : ("partially-defined-posterior" : String) ≠ "exact-posterior-quantities") label)
  split at label
  · rename_i singleton
    have all := List.all_eq_true.mp singleton (name,v) member
    change allPoints v = true at all
    cases ht : v.probability with
    | none => simp [allPoints,ht] at all
    | some t =>
      cases hw : v.worlds with
      | none => simp [allPoints,ht,hw] at all
      | some ws =>
        simp only [allPoints,ht,hw,Bool.and_eq_true] at all
        refine ⟨eq_of_beq all.1.1,t,ws,by simp [ht],by simp [hw],eq_of_beq all.1.2,?_⟩
        intro w used
        exact eq_of_beq (List.all_eq_true.mp all.2 w used)
  · exact False.elim ((by decide : ("outer-enclosure" : String) ≠ "exact-posterior-quantities") label)

noncomputable section

private def zMass {n} {w : World n} {held} (m : WorldModel w held) (μ : Measure (Fin n → ℝ)) : ℝ :=
  ∫ z, physicalLikelihood m z ∂μ

private def yesMass {n} {w : World n} {held} (m : WorldModel w held) (event : Band) (μ : Measure (Fin n → ℝ)) : ℝ :=
  ∫ z in targetSet m event, physicalLikelihood m z ∂μ

private def noMass {n} {w : World n} {held} (m : WorldModel w held) (event : Band) (μ : Measure (Fin n → ℝ)) : ℝ :=
  ∫ z in (targetSet m event)ᶜ, physicalLikelihood m z ∂μ

def Physical {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows)
    (e a b : String → ℝ) : Prop :=
  ∀ r ∈ rows, ∃ pin w, q.roster.lookup r.1 = some pin ∧ lookup r.1 pin = some w ∧
    ∃ (m : WorldModel w q.withheld) (u v : Clock), NamedClocks w q.first q.second u v ∧
      let μ := priorMeasure w u v (components q r)
      e r.1 = zMass m μ ∧ a r.1 = yesMass m q.event μ ∧ b r.1 = noMass m q.event μ

/-- A published world contains the raw lag-window geometry and intersections
with the target under its uniform reference prior, and the three integrals
under its own registered, normalized chronology mixture. -/
def WorldSound {n} (q : Registration) (lookup : String → String → Option (World n)) (r : Entry) : Prop :=
  r.2.components.map (fun (key,c) => (key,c.band)) = q.windows ∧
  ∃ pin w, q.roster.lookup r.1 = some pin ∧ lookup r.1 pin = some w ∧ w.steps = q.steps ∧
    ∃ u v : Clock, NamedClocks w q.first q.second u v ∧ IsProbabilityMeasure (priorMeasure w u v (components q r)) ∧
      (∀ kv ∈ r.2.components, CoupledPosteriorPrior.originalPrior w (lagSet u v kv.2.band) =
        ENNReal.ofReal (kv.2.probability : ℝ) ∧ ∀ m : WorldModel w q.withheld,
          CoupledLagWindowMeasure.PhysicalMasses m q.event u v kv.2.band kv.2.masses) ∧
      ∀ m : WorldModel w q.withheld,
        let μ := priorMeasure w u v (components q r)
        MassBound r.2.evidence (zMass m μ) ∧
          MassBound r.2.event (yesMass m q.event μ) ∧ MassBound r.2.complement (noMass m q.event μ) ∧
          zMass m μ = yesMass m q.event μ + noMass m q.event μ

def trueMass (rows : Rows) (p : Prior) (f : String → ℝ) : ℝ :=
  weightedMass rows (weight p) (fun r => f r.1)

def RatioSound (band : Option Band) (part total : ℝ) : Prop :=
  ∀ v, band = some v → 0 < total ∧ Contains v (part/total)

def ViewSound (v : View) (a z : ℝ) : Prop :=
  MassBound v.evidence z ∧
    match v.probability with
    | some band => v.status = "BOUNDED" ∧ v.worlds.isSome = true ∧ 0 < z ∧ Contains band (a/z)
    | none => v.worlds = none ∧ ((v.status = "ZERO_EVIDENCE" ∧ v.evidence.2 = 0 ∧ z = 0) ∨
      (v.status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧ v.evidence.1 = 0 ∧ 0 < v.evidence.2))

def ReportsSound (q : Registration) (rows : Rows) (e a b : String → ℝ) : Prop :=
  ∀ name p, (name,p) ∈ q.priors →
    let z := trueMass rows p e
    let x := trueMass rows p a
    let v := scenario rows p
    (rows.map (weight p)).sum = 1 ∧ (name,v) ∈ report q rows ∧ z = x + trueMass rows p b ∧
      ViewSound v x z ∧ RatioSound (hull (report q rows)) x z ∧
      ∀ r ∈ rows, let mass := (weight p r : ℝ) * e r.1
        RatioSound (worldProbability r.1 v) mass z ∧
        ∀ ws, worldHulls q (report q rows) = some ws →
          ∃ band, (r.1,band) ∈ ws ∧ 0 < z ∧ Contains band (mass/z)

def Sound {n} (q : Registration) (lookup : String → String → Option (World n)) (rows : Rows) : Prop :=
  (∀ r ∈ rows, WorldSound q lookup r) ∧
    ∀ e a b, Physical q lookup rows e a b → ReportsSound q rows e a b

def reportInputsOK (q : Registration) (rows : Rows) : Bool :=
  decide (rows.map Prod.fst = q.roster.map Prod.fst ∧ (rows.map Prod.fst).Nodup) &&
    q.priors.all fun entry => priorOK rows entry.2

private structure Ready {n} (q : Registration) (r : Entry) (w : World n) : Prop where
  steps : w.steps = q.steps
  windows : r.2.components.map (fun (k,c) => (k,c.band)) = q.windows
  e0 : 0 ≤ r.2.evidence.1
  a0 : 0 ≤ r.2.event.1
  b0 : 0 ≤ r.2.complement.1
  bands : worldBands (components q r) = some r.2.bands
  sources : ∀ kv ∈ r.2.components, component w q.withheld q.event q.first q.second kv.2.band = some kv.2

private theorem ready {n} {q : Registration} {r : Entry} {w : World n} (checked : rowOK q w r = true) :
    Ready q r w := by
  have checks := Bool.and_eq_true_iff.mp checked
  obtain ⟨step,windows,_,e0,a0,b0,bands⟩ := of_decide_eq_true checks.1
  exact ⟨step,windows,e0,a0,b0,bands,fun kv h => of_decide_eq_true (List.all_eq_true.mp checks.2 kv h)⟩

private theorem Ready.recovered {n} {q : Registration} {r : Entry} {w : World n} (ok : Ready q r w)
    (item : ℚ × Component) (member : item ∈ components q r) :
    component w q.withheld q.event q.first q.second item.2.band = some item.2 := by
  obtain ⟨⟨key,c⟩,hc,rfl⟩ := List.mem_map.mp member
  exact ok.sources (key,c) hc

theorem checked_components {n} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}
    (checked : rowsOK q lookup rows = true) {r : Entry} (present : r ∈ rows) {pin : String} {w : World n}
    (registered : q.roster.lookup r.1 = some pin) (recovered : lookup r.1 pin = some w) :
    worldBands (components q r) = some r.2.bands ∧
      ∀ item ∈ components q r, component w q.withheld q.event q.first q.second item.2.band = some item.2 := by
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 r present
  have accepted : rowOK q w r = true := by simpa [registered,recovered] using each
  have source := ready accepted
  exact ⟨source.bands,source.recovered⟩

private theorem model_bounds {n} (q : Registration) (r : Entry) (w : World n) (hn : n = 1 ∨ n = 2)
    (ok : Ready q r w) (m : WorldModel w q.withheld) (u v : Clock) (named : NamedClocks w q.first q.second u v) :
    let μ := priorMeasure w u v (components q r)
    IsProbabilityMeasure μ ∧ MassBound r.2.evidence (zMass m μ) ∧ MassBound r.2.event (yesMass m q.event μ) ∧
    MassBound r.2.complement (noMass m q.event μ) ∧ zMass m μ = yesMass m q.event μ + noMass m q.event μ := by
  obtain ⟨prob,eb,ab,bb⟩ := CoupledChronologyPrior.world_sound w hn q.withheld q.event q.first q.second m u v
    named (components q r) ok.recovered ok.bands
  exact ⟨prob,⟨ok.e0,eb.1,eb.2⟩,⟨ok.a0,ab.1,ab.2⟩,⟨ok.b0,bb.1,bb.2⟩,
    CoupledChronologyPrior.world_partition w hn q.withheld q.event q.first q.second m u v named
      (components q r) ok.recovered ok.bands⟩

private theorem lookup_world {rs : Rows} (f : Entry → Band) (unique : (rs.map Prod.fst).Nodup)
    {r : Entry} (member : r ∈ rs) : (rs.map fun row => (row.1,f row)).lookup r.1 = some (f r) := by
  induction rs with
  | nil => cases member
  | cons head tail ih =>
    have nd := List.nodup_cons.mp (show (head.1 :: tail.map Prod.fst).Nodup from unique)
    rcases List.mem_cons.mp member with same | later
    · subst r
      simp [List.lookup_cons]
    · have ne : r.1 ≠ head.1 := by
        intro eq
        apply nd.1
        rw [← eq]
        exact List.mem_map.mpr ⟨r,later,rfl⟩
      have different : (r.1 == head.1) = false := by simp [ne]
      simpa [List.lookup_cons, different] using ih nd.2 later

theorem hull_member (get : View → Option Band) {rs : Reports} {name : String} {v : View}
    {a e : ℝ} (used : (name,v) ∈ rs) (reported : RatioSound (get v) a e) : RatioSound (allHull get rs) a e := by
  intro band result
  obtain ⟨bands,all,range⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨b,present,entry⟩ := CalibratedPosteriorStudy.map_some_member (fun x : String × View => get x.2)
    rs all used
  obtain ⟨positive,inside⟩ := reported b entry
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains range present _ inside⟩

/-- Normalize any sound bounds on the same registered mixture, including bands
tightened by independent numerical refinements of its original worlds. -/
theorem reports_reconstructed (q : Registration) (rows : Rows) (ok : reportInputsOK q rows = true)
    (e a b : String → ℝ)
    (physicalRow : ∀ r ∈ rows, MassBound (evidence r) (e r.1) ∧ MassBound (part r) (a r.1) ∧
      MassBound (other r) (b r.1) ∧ e r.1 = a r.1 + b r.1) : ReportsSound q rows e a b := by
  intro name p selected
  have checked := Bool.and_eq_true_iff.mp ok
  obtain ⟨names,unique⟩ := of_decide_eq_true checked.1
  have weights := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.2 (name,p) selected)
  obtain ⟨_,_,normalized⟩ := of_decide_eq_true weights.1
  have nonnegative (r : Entry) (hr : r ∈ rows) : 0 ≤ weight p r :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp weights.2 r hr)).2
  let total := weightedBand rows (weight p) evidence
  let z := trueMass rows p e
  let x := trueMass rows p a
  have eb : MassBound total z := CalibratedPosteriorBounds.weighted_mass_enclosed rows (weight p) evidence
    (fun r => e r.1) nonnegative (fun r hr => (physicalRow r hr).1)
  have split : z = x + trueMass rows p b := by
    change weightedMass rows (weight p) _ = weightedMass rows (weight p) _ + weightedMass rows (weight p) _
    rw [← CalibratedPosteriorBounds.weightedMass_add]
    unfold weightedMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    dsimp only
    rw [(physicalRow r hr).2.2.2]
  have view : ViewSound (scenario rows p) x z := by
    by_cases positive : 0 < total.1
    · have hz := eb.positive_of_lower positive
      have ratio := CalibratedPosteriorBounds.weighted_probability_encloses rows (weight p) part other
        (fun r => a r.1) (fun r => b r.1) nonnegative
        (fun r hr => (physicalRow r hr).2.1) (fun r hr => (physicalRow r hr).2.2.1)
        (show 0 < x + trueMass rows p b from split ▸ hz)
      change Contains _ (x / (x + trueMass rows p b)) at ratio
      rw [← split] at ratio
      rw [scenario,if_pos positive]
      exact ⟨eb,rfl,rfl,hz,ratio⟩
    · by_cases zero : total.2 = 0
      · rw [scenario,if_neg positive,if_pos zero]
        exact ⟨eb,rfl,Or.inl ⟨rfl,zero,eb.zero_of_upper zero⟩⟩
      · have low : total.1 = 0 := le_antisymm (le_of_not_gt positive) eb.nonnegative
        have high : 0 < total.2 := by
          have nonneg : (0 : ℝ) ≤ (total.2 : ℝ) :=
            (show (0 : ℝ) ≤ (total.1 : ℝ) by exact_mod_cast eb.nonnegative).trans (eb.lower.trans eb.upper)
          exact lt_of_le_of_ne (by exact_mod_cast nonneg) (Ne.symm zero)
        rw [scenario,if_neg positive,if_neg zero]
        exact ⟨eb,rfl,Or.inr ⟨rfl,low,high⟩⟩
  have member : (name,scenario rows p) ∈ report q rows := List.mem_map.mpr ⟨(name,p),selected,rfl⟩
  have target : RatioSound (scenario rows p).probability x z := by
    intro band hit
    have claim := view.2
    rw [hit] at claim
    exact claim.2.2
  refine ⟨normalized,member,split,view,hull_member View.probability member target,?_⟩
  intro r hr
  have localWorld : RatioSound (worldProbability r.1 (scenario rows p)) ((weight p r : ℝ)*e r.1) z := by
    intro band picked
    by_cases positive : 0 < total.1
    · dsimp only [total] at positive
      have hp : (rows.map (fun row => (row.1,worldBand p total row))).lookup r.1 = some (worldBand p total r) :=
        lookup_world _ unique hr
      have equal : worldBand p total r = band := Option.some.inj (hp.symm.trans
        (by simpa only [worldProbability,scenario,if_pos positive,Option.bind_some] using picked))
      have hz := eb.positive_of_lower positive
      exact ⟨hz,equal ▸ CalibratedPosteriorBounds.selected_probability_encloses rows (weight p) evidence
        (fun row => e row.1) nonnegative (fun row h => (physicalRow row h).1) hz r hr⟩
    · dsimp only [total] at positive
      by_cases zero : (weightedBand rows (weight p) evidence).2 = 0
      · have dead : (none : Option Band) = some band := by
          simpa only [worldProbability,scenario,if_neg positive,if_pos zero,Option.bind_none] using picked
        cases dead
      · have dead : (none : Option Band) = some band := by
          simpa only [worldProbability,scenario,if_neg positive,if_neg zero,Option.bind_none] using picked
        cases dead
  refine ⟨localWorld,?_⟩
  intro ws computed
  have key : r.1 ∈ q.roster.map Prod.fst := names ▸ List.mem_map.mpr ⟨r,hr,rfl⟩
  obtain ⟨item,present,run⟩ := CalibratedPosteriorStudy.map_some_member
    (fun key => do return (key, ← allHull (worldProbability key) (report q rows)))
    (q.roster.map Prod.fst) computed key
  obtain ⟨band,range,eq⟩ := Option.bind_eq_some_iff.mp run
  have same : (r.1,band) = item := Option.some.inj eq
  rw [← same] at present
  exact ⟨band,present,hull_member (worldProbability r.1) member localWorld band range⟩

/-- Decode each physical component in its original world, form its registered
chronology mixture and then condition the joint distribution over world and
nuisance coordinates. Zero/uncertain evidence never requires a ratio. -/
theorem reconstructed_mixture {n : Nat} (q : Registration) (lookup : String → String → Option (World n))
    (dimension : n = 1 ∨ n = 2) (rows : Rows) (ok : rowsOK q lookup rows = true) : Sound q lookup rows := by
  have checks := Bool.and_eq_true_iff.mp ok
  have first := Bool.and_eq_true_iff.mp checks.1
  obtain ⟨nonempty,_,_,_,names,unique,_⟩ := of_decide_eq_true first.1
  have source (r : Entry) (hr : r ∈ rows) :
      ∃ pin w, q.roster.lookup r.1 = some pin ∧ lookup r.1 pin = some w ∧ Ready q r w := by
    have check := List.all_eq_true.mp checks.2 r hr
    cases hp : q.roster.lookup r.1 with
    | none => simp [hp] at check
    | some pin =>
      cases hw : lookup r.1 pin with
      | none => simp [hp,hw] at check
      | some w => exact ⟨pin,w,by simp [hp],by simp [hw],ready (by simpa only [hp,hw] using check)⟩
  constructor
  · intro r hr
    obtain ⟨pin,w,hp,hw,good⟩ := source r hr
    have inhabited : ∃ kv, kv ∈ r.2.components := by
      cases h : r.2.components with
      | nil => exact False.elim (nonempty (by simpa only [h,List.map_nil] using good.windows.symm))
      | cons kv rest => exact ⟨kv,List.Mem.head _⟩
    obtain ⟨kv,chosen⟩ := inhabited
    obtain ⟨u,v,named⟩ := CoupledChronologyPrior.component_clocks w q.withheld q.event q.first q.second
      kv.2.band (good.sources kv chosen)
    have probability := CoupledChronologyPrior.world_probability w dimension q.withheld q.event q.first q.second
      u v named (components q r) good.recovered good.bands
    refine ⟨good.windows,pin,w,hp,hw,good.steps,u,v,named,probability,?_,
      fun m => (model_bounds q r w dimension good m u v named).2⟩
    intro item used
    have run := good.sources item used
    exact ⟨CoupledChronologyPrior.component_probability w dimension q.withheld q.event q.first q.second item.2.band
      u v named run,fun m => CoupledChronologyPrior.component_masses w dimension q.withheld q.event q.first q.second
      item.2.band m u v named run⟩
  · intro e a b physical
    have inputs : reportInputsOK q rows = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨names,unique⟩,first.2⟩
    apply reports_reconstructed q rows inputs e a b
    intro r hr
    obtain ⟨pin,w,hp,hw,good⟩ := source r hr
    obtain ⟨pin',w',hp',hw',m,u,v,named,he,ha,hb⟩ := physical r hr
    cases Option.some.inj (hp.symm.trans hp')
    cases Option.some.inj (hw.symm.trans hw')
    rw [he,ha,hb]
    exact (model_bounds q r w dimension good m u v named).2

#print axioms kind_exact
#print axioms reports_reconstructed
#print axioms reconstructed_mixture
end
end SciCert.UQ.CoupledChronologyMixture
