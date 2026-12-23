import SciCert.UQ.CalibratedPosteriorStudy
import SciCert.UQ.CalibratedPosteriorBounds

/-! Mass-enclosure soundness for named priors over any calibrated finite history study. -/
namespace SciCert.UQ.CalibratedPosteriorStudy

open AffinePolygonMoments (Band)
open CalibratedPosteriorMixture (WorldId Prior ScenarioReport ScenarioView FlatConditional)
open CalibratedPosteriorBounds (MassBound Contains weightedMass Direction)

variable {W : Type}

private def weight (p : Prior) (key : WorldId) : ℚ := (p.lookup key).getD 0

def Study.registeredWeightsOK (s : Study W) : Bool :=
  s.priors.all fun (_,p) => s.integralRows.all fun row =>
    match p.lookup row.1 with
    | none => false
    | some v => decide (0 ≤ v)

def Study.massBounds (s : Study W) (event other : String → ℝ) : Prop :=
  ∀ w ∈ s.worlds, MassBound (s.integral w).masses.event (event (s.name w)) ∧
    MassBound (s.integral w).masses.complement (other (s.name w))

noncomputable def Study.trueMass (s : Study W) (p : Prior) (a : String → ℝ) : ℝ :=
  weightedMass s.integralRows (fun r => weight p r.1) (fun r => a r.1.2)

theorem Study.trueMass_add (s : Study W) (p : Prior) (a b : String → ℝ) :
    s.trueMass p (fun k => a k + b k) = s.trueMass p a + s.trueMass p b :=
  CalibratedPosteriorBounds.weightedMass_add s.integralRows (fun r => weight p r.1)
    (fun r => a r.1.2) (fun r => b r.1.2)

def Study.conditionalSound (s : Study W) : Prop :=
  ∀ (name : String) (p : Prior) (views : List (String × ScenarioView)) (v : ScenarioView)
    (c : FlatConditional), s.priors.lookup name = some p → s.scenarioViews = some views →
    views.lookup name = some v → v.conditional = some c → ∀ a b : String → ℝ,
    s.massBounds a b → 0 < s.trueMass p a + s.trueMass p b →
    Contains c.target (s.trueMass p a / (s.trueMass p a + s.trueMass p b))

def Study.robustSound (s : Study W) : Prop :=
  ∀ (hull : Band), s.robust = some (some hull) → ∀ (name : String) (p : Prior),
    s.priors.lookup name = some p → ∀ a b : String → ℝ, s.massBounds a b →
    0 < s.trueMass p a + s.trueMass p b → Contains hull (s.trueMass p a / (s.trueMass p a + s.trueMass p b))

private theorem lookup_member {α : Type*} {rows : List (String × α)} {name : String} {x : α}
    (h : rows.lookup name = some x) : (name,x) ∈ rows := by
  obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private def namedMap {α β : Type*} (f : α → Option β) : String × α → Option (String × β)
  | (name,x) => do return (name, ← f x)

private theorem named_lookup {α β : Type*} (f : α → Option β) (xs : List (String × α))
    {ys : List (String × β)} {name : String} {x : α} (run : xs.mapM (namedMap f) = some ys)
    (selected : xs.lookup name = some x) : ∃ y, f x = some y ∧ ys.lookup name = some y := by
  induction xs generalizing ys with
  | nil => simp at selected
  | cons entry rest ih =>
    obtain ⟨k,value⟩ := entry
    rw [List.mapM_cons] at run
    cases hv : f value with
    | none => simp [namedMap,hv] at run
    | some v =>
      cases hr : rest.mapM (namedMap f) with
      | none => simp [namedMap,hv,hr] at run
      | some tail =>
        have equal : (k,v)::tail = ys := by simpa [namedMap,hv,hr] using run
        subst ys
        by_cases same : name = k
        · subst k
          have ex : value=x := Option.some.inj (by simpa using selected)
          subst x
          exact ⟨v,hv,by simp⟩
        · have different : (name == k) = false := by simpa using same
          have sel : rest.lookup name = some x := by simpa [List.lookup_cons,different] using selected
          obtain ⟨out,hf,hm⟩ := ih hr sel
          exact ⟨out,hf,by simpa [List.lookup_cons,different] using hm⟩

theorem map_some_member {α β : Type*} (f : α → Option β) (xs : List α) {ys : List β}
    (run : xs.mapM f = some ys) {x : α} (member : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at member
  | cons z zs ih =>
    rw [List.mapM_cons] at run
    cases head : f z with
    | none => simp [head] at run
    | some v =>
      cases tail : zs.mapM f with
      | none => simp [head,tail] at run
      | some bs =>
        have eq : v::bs=ys := by simpa [head,tail] using run
        subst ys
        rcases List.mem_cons.mp member with rfl | hm
        · exact ⟨v,by simp,head⟩
        · obtain ⟨b,hb,hf⟩ := ih tail hm
          exact ⟨b,List.mem_cons_of_mem _ hb,hf⟩

private theorem weights_at (s : Study W) (ok : s.registeredWeightsOK = true) {k p}
    (selected : s.priors.lookup k = some p) :
    ∀ r ∈ s.integralRows, p.lookup r.1 = some (weight p r.1) ∧ 0 ≤ weight p r.1 := by
  have good := List.all_eq_true.mp ok (k,p) (lookup_member selected)
  intro r member
  have one := List.all_eq_true.mp good r member
  cases h : p.lookup r.1 with
  | none => simp [h] at one
  | some v =>
    have nonneg : 0 ≤ v := by simpa [h] using one
    simp [weight,h,nonneg]

private def runPrior (s : Study W) (p : Prior) :=
  CalibratedPosteriorMixture.scenario [""] s.withheld s.ordered s.integralRows p

private theorem named_report (s : Study W) {p : Prior} {name : String}
    (selected : s.priors.lookup name = some p) {reports : List (String × ScenarioReport)}
    (computed : s.scenarios = some reports) :
    ∃ r, runPrior s p = some r ∧ reports.lookup name = some r := by
  exact named_lookup (runPrior s) s.priors computed selected

theorem Study.view_of_prior (s : Study W) {p : Prior} {name : String} {views : List (String × ScenarioView)}
    (selected : s.priors.lookup name = some p) (computed : s.scenarioViews = some views) :
    ∃ v, views.lookup name = some v := by
  obtain ⟨reports,run,flat⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨r,_,present⟩ := named_report s selected run
  have fm : reports.mapM (namedMap CalibratedPosteriorMixture.ScenarioReport.flat) = some views := flat
  obtain ⟨v,_,hv⟩ := named_lookup CalibratedPosteriorMixture.ScenarioReport.flat reports fm present
  exact ⟨v,hv⟩

private theorem flat_evidence {r : ScenarioReport} {v : ScenarioView} (computed : r.flat = some v) :
    v.normalizer = r.normalizer ∧ v.conditional.isSome = r.conditional.isSome := by
  cases h : r.conditional with
  | none =>
    have eq : (⟨r.normalizer,none⟩ : ScenarioView) = v := by
      simpa [CalibratedPosteriorMixture.ScenarioReport.flat,h] using computed
    subst v
    exact ⟨rfl,rfl⟩
  | some c =>
    unfold CalibratedPosteriorMixture.ScenarioReport.flat at computed
    rw [h] at computed
    obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp computed
    cases hv
    exact ⟨rfl,rfl⟩

private theorem view_evidence (s : Study W) (ok : s.registeredWeightsOK = true)
    {name : String} {p : Prior} {views : List (String × ScenarioView)} {v : ScenarioView}
    (selected : s.priors.lookup name = some p) (computed : s.scenarioViews = some views)
    (chosen : views.lookup name = some v) :
    v.normalizer = CalibratedPosteriorBounds.weightedBand s.integralRows (fun r => weight p r.1)
      (fun r => r.2.masses.evidence) ∧ (v.conditional.isSome = true ↔ 0 < v.normalizer.1) := by
  obtain ⟨reports,run,flat⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨r,registered,member⟩ := named_report s selected run
  have fm : reports.mapM (namedMap CalibratedPosteriorMixture.ScenarioReport.flat) = some views := flat
  obtain ⟨view,hv,present⟩ := named_lookup CalibratedPosteriorMixture.ScenarioReport.flat reports fm member
  have eq : view = v := Option.some.inj (present.symm.trans chosen)
  subst view
  obtain ⟨hn,hc⟩ := flat_evidence hv
  rw [hn,hc]
  exact CalibratedPosteriorBounds.scenario_normalizer [""] s.withheld s.ordered s.integralRows p
    (weight p) (fun row hm => (weights_at s ok selected row hm).1) registered

private theorem weighted_evidence (s : Study W) (ok : s.registeredWeightsOK = true)
    {name : String} {p : Prior} (selected : s.priors.lookup name = some p) (evidence : String → ℝ)
    (bounds : ∀ w ∈ s.worlds, MassBound (s.integral w).masses.evidence (evidence (s.name w))) :
    MassBound (CalibratedPosteriorBounds.weightedBand s.integralRows (fun r => weight p r.1)
      (fun r => r.2.masses.evidence)) (s.trueMass p evidence) := by
  apply CalibratedPosteriorBounds.weighted_mass_enclosed s.integralRows
    (fun r => weight p r.1) (fun r => r.2.masses.evidence) (fun r => evidence r.1.2)
    (fun row hm => (weights_at s ok selected row hm).2)
  intro row hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
  exact bounds w hw

/-- A named prior's published normalizer encloses its true evidence even
when the corresponding conditional report is undefined. -/
theorem Study.normalizer_encloses (s : Study W) (ok : s.registeredWeightsOK = true)
    {name : String} {p : Prior} {views : List (String × ScenarioView)} {v : ScenarioView}
    (selected : s.priors.lookup name = some p) (computed : s.scenarioViews = some views)
    (chosen : views.lookup name = some v) (evidence : String → ℝ)
    (bounds : ∀ w ∈ s.worlds, MassBound (s.integral w).masses.evidence (evidence (s.name w))) :
    MassBound v.normalizer (s.trueMass p evidence) := by
  rw [(view_evidence s ok selected computed chosen).1]
  exact weighted_evidence s ok selected evidence bounds

theorem Study.normalizer_positive_of_conditional (s : Study W) (ok : s.registeredWeightsOK = true)
    {name : String} {p : Prior} {views : List (String × ScenarioView)} {v : ScenarioView} {c : FlatConditional}
    (selected : s.priors.lookup name = some p) (computed : s.scenarioViews = some views)
    (chosen : views.lookup name = some v) (published : v.conditional = some c) :
    0 < v.normalizer.1 :=
  (view_evidence s ok selected computed chosen).2.mp (by simp [published])

private theorem flat_conditional {r : ScenarioReport} {v : ScenarioView} {flat : FlatConditional}
    (computed : r.flat = some v) (published : v.conditional = some flat) :
    ∃ c, r.conditional = some c ∧ c.target = flat.target ∧ c.orders = flat.orders := by
  cases h : r.conditional with
  | none =>
    have eq : (⟨r.normalizer,none⟩ : ScenarioView) = v := by
      simpa [CalibratedPosteriorMixture.ScenarioReport.flat,h] using computed
    subst v; cases published
  | some c =>
    refine ⟨c,rfl,?_⟩
    unfold CalibratedPosteriorMixture.ScenarioReport.flat at computed
    rw [h] at computed
    obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp computed
    cases hw
    cases published
    exact ⟨rfl,rfl⟩

private theorem report_bound (s : Study W) (ok : s.registeredWeightsOK = true)
    {name : String} {p : Prior} (selected : s.priors.lookup name = some p)
    {r : ScenarioReport} (run : runPrior s p = some r) {c : CalibratedPosteriorMixture.Conditional}
    (pub : r.conditional = some c) (a b : String → ℝ) (bounds : s.massBounds a b)
    (positive : 0 < s.trueMass p a + s.trueMass p b) :
    Contains c.target (s.trueMass p a / (s.trueMass p a + s.trueMass p b)) := by
  have weights := weights_at s ok selected
  apply CalibratedPosteriorBounds.scenario_target_encloses [""] s.withheld s.ordered s.integralRows p
    (weight p) (fun row hm => (weights row hm).1) run pub (fun k => a k.2) (fun k => b k.2)
    (fun row hm => (weights row hm).2) _ _ positive
  · intro row hm
    obtain ⟨world,hw,rfl⟩ := List.mem_map.mp hm
    exact (bounds world hw).1
  · intro row hm
    obtain ⟨world,hw,rfl⟩ := List.mem_map.mp hm
    exact (bounds world hw).2

theorem Study.conditional_sound (s : Study W) (hw : s.registeredWeightsOK = true) :
    s.conditionalSound := by
  intro name p views v c selected computed chosen pub a b bounds positive
  obtain ⟨reports,run,flat⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨r,hr,member⟩ := named_report s selected run
  have fm : reports.mapM (namedMap CalibratedPosteriorMixture.ScenarioReport.flat) = some views := flat
  obtain ⟨view,hv,hview⟩ := named_lookup CalibratedPosteriorMixture.ScenarioReport.flat reports fm member
  have eq : view=v := Option.some.inj (hview.symm.trans chosen)
  subst view
  obtain ⟨original,hc,same,_⟩ := flat_conditional hv pub
  rw [← same]
  exact report_bound s hw selected hr hc a b bounds positive

def Study.orderMassBounds (s : Study W) (d : Direction) (a b : String → ℝ) : Prop :=
  ∀ w ∈ s.worlds, MassBound (d.part (s.integral w).masses) (a (s.name w)) ∧
    MassBound (d.other (s.integral w).masses) (b (s.name w))

def Study.orderSound (s : Study W) : Prop :=
  ∀ (d : Direction) (name : String) (p : Prior) (views : List (String × ScenarioView)) (v : ScenarioView)
    (c : FlatConditional) (band : Band), s.ordered = true → s.priors.lookup name = some p →
    s.scenarioViews = some views → views.lookup name = some v → v.conditional = some c →
    c.orders[d.index]? = some band → ∀ a b : String → ℝ, s.orderMassBounds d a b →
    0 < s.trueMass p a + s.trueMass p b →
    Contains band (s.trueMass p a / (s.trueMass p a + s.trueMass p b))

theorem Study.order_sound (s : Study W) (ok : s.registeredWeightsOK = true) : s.orderSound := by
  intro d name p views v c band ordered selected computed chosen pub entry a b bounds positive
  obtain ⟨reports,run,flat⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨r,hr,member⟩ := named_report s selected run
  have fm : reports.mapM (namedMap CalibratedPosteriorMixture.ScenarioReport.flat) = some views := flat
  obtain ⟨view,hv,hview⟩ := named_lookup CalibratedPosteriorMixture.ScenarioReport.flat reports fm member
  have eq : view = v := Option.some.inj (hview.symm.trans chosen)
  subst view
  obtain ⟨original,hc,_,same⟩ := flat_conditional hv pub
  unfold runPrior at hr
  rw [ordered] at hr
  rw [← same] at entry
  have weights := weights_at s ok selected
  apply CalibratedPosteriorBounds.scenario_order_encloses [""] s.withheld d s.integralRows p (weight p)
    (fun row hm => (weights row hm).1) hr hc entry (fun k => a k.2) (fun k => b k.2)
    (fun row hm => (weights row hm).2) _ _ positive
  · intro row hm
    obtain ⟨world,h,rfl⟩ := List.mem_map.mp hm
    exact (bounds world h).1
  · intro row hm
    obtain ⟨world,h,rfl⟩ := List.mem_map.mp hm
    exact (bounds world h).2

private def extendHull (p q : Band) : Band := (min p.1 q.1,max p.2 q.2)

private theorem inside_hull (p : Band) (ps : List Band) (y : ℝ)
    (inside : Contains p y ∨ ∃ q ∈ ps, Contains q y) : Contains (ps.foldl extendHull p) y := by
  induction ps generalizing p with
  | nil =>
    rcases inside with h | ⟨q,h,_⟩
    · exact h
    · simp at h
  | cons q qs ih =>
    apply ih
    rcases inside with h | ⟨b,hb,h⟩
    · left
      exact ⟨(by exact_mod_cast min_le_left p.1 q.1 : ((extendHull p q).1:ℝ) ≤ (p.1:ℝ)).trans h.1,
        h.2.trans (by exact_mod_cast le_max_left p.2 q.2 : (p.2:ℝ) ≤ ((extendHull p q).2:ℝ))⟩
    · rcases List.mem_cons.mp hb with eq | hm
      · subst b
        left
        exact ⟨(by exact_mod_cast min_le_right p.1 q.1 : ((extendHull p q).1:ℝ) ≤ (q.1:ℝ)).trans h.1,
          h.2.trans (by exact_mod_cast le_max_right p.2 q.2 : (q.2:ℝ) ≤ ((extendHull p q).2:ℝ))⟩
      · exact Or.inr ⟨b,hm,h⟩

def hull? : List Band → Option Band
  | [] => none
  | p :: ps => some (ps.foldl extendHull p)

private theorem robust_report (s : Study W) {name : String} {p : Prior} {hull : Band}
    (selected : s.priors.lookup name = some p) (computed : s.robust = some (some hull)) :
    ∃ r c, runPrior s p = some r ∧ r.conditional = some c := by
  obtain ⟨reports,run,result⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨r,priorRun,member⟩ := named_report s selected run
  let target := fun pair : String × ScenarioReport => pair.2.conditional.map (fun c => c.target)
  change (match reports.mapM target with
    | some (q::qs) => some (some (qs.foldl extendHull q))
    | _ => some none) = some (some hull) at result
  cases hs : reports.mapM target with
  | none => simp [hs] at result
  | some bands =>
    obtain ⟨_,_,found⟩ := map_some_member target reports hs (lookup_member member)
    obtain ⟨c,hc,_⟩ := Option.map_eq_some_iff.mp found
    exact ⟨r,c,priorRun,hc⟩

/-- Publication of the all-prior hull requires a defined conditional for every
registered prior. Its positive evidence bound also applies before flattening. -/
theorem Study.trueMass_positive_of_robust (s : Study W) (ok : s.registeredWeightsOK = true)
    {name : String} {p : Prior} {hull : Band} (selected : s.priors.lookup name = some p)
    (computed : s.robust = some (some hull)) (evidence : String → ℝ)
    (bounds : ∀ w ∈ s.worlds, MassBound (s.integral w).masses.evidence (evidence (s.name w))) :
    0 < s.trueMass p evidence := by
  obtain ⟨r,c,run,hc⟩ := robust_report s selected computed
  obtain ⟨normalizer,enabled⟩ := CalibratedPosteriorBounds.scenario_normalizer [""] s.withheld s.ordered
    s.integralRows p (weight p) (fun row hm => (weights_at s ok selected row hm).1) run
  have bound := weighted_evidence s ok selected evidence bounds
  rw [← normalizer] at bound
  exact bound.positive_of_lower (enabled.mp (by simp [hc]))

theorem Study.conditional_of_robust (s : Study W) {name : String} {p : Prior} {hull : Band}
    {views : List (String × ScenarioView)} {v : ScenarioView} (selected : s.priors.lookup name = some p)
    (published : s.robust = some (some hull)) (computed : s.scenarioViews = some views)
    (chosen : views.lookup name = some v) : ∃ c, v.conditional = some c := by
  obtain ⟨r,c,original,hc⟩ := robust_report s selected published
  obtain ⟨reports,run,flat⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨other,again,member⟩ := named_report s selected run
  have same := Option.some.inj (again.symm.trans original)
  subst other
  have fm : reports.mapM (namedMap CalibratedPosteriorMixture.ScenarioReport.flat) = some views := flat
  obtain ⟨view,hv,present⟩ := named_lookup CalibratedPosteriorMixture.ScenarioReport.flat reports fm member
  have eq := Option.some.inj (present.symm.trans chosen)
  subst view
  have enabled := (flat_evidence hv).2
  cases h : v.conditional with
  | none => simp [h,hc] at enabled
  | some f => exact ⟨f,rfl⟩

theorem hull_contains {bands : List Band} {bound p : Band} (run : hull? bands = some bound)
    (member : p ∈ bands) (x : ℝ) (inside : Contains p x) : Contains bound x := by
  cases bands with
  | nil => simp [hull?] at run
  | cons h t =>
    have eq : t.foldl extendHull h = bound := Option.some.inj run
    rw [← eq]
    apply inside_hull
    rcases List.mem_cons.mp member with rfl | hm
    · exact Or.inl inside
    · exact Or.inr ⟨p,hm,inside⟩

theorem Study.robust_sound (s : Study W) (hw : s.registeredWeightsOK = true) :
    s.robustSound := by
  intro hull computed name p selected a b bounds positive
  obtain ⟨reports,run,result⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨r,priorRun,member⟩ := named_report s selected run
  let target := fun pair : String × ScenarioReport => pair.2.conditional.map (fun c => c.target)
  change (match reports.mapM target with
    | some (q::qs) => some (some (qs.foldl extendHull q))
    | _ => some none) = some (some hull) at result
  cases hs : reports.mapM target with
  | none => simp [hs] at result
  | some bands =>
    obtain ⟨chosen,inBands,found⟩ := map_some_member target reports hs (lookup_member member)
    obtain ⟨c,original,equal⟩ := Option.map_eq_some_iff.mp found
    have htarget := report_bound s hw selected priorRun original a b bounds positive
    have chosenBound : Contains chosen (s.trueMass p a / (s.trueMass p a + s.trueMass p b)) := equal ▸ htarget
    cases bands with
    | nil => simp at inBands
    | cons q qs =>
      have eq : qs.foldl extendHull q = hull := by simpa [hs] using result
      rw [← eq]
      apply inside_hull
      rcases List.mem_cons.mp inBands with eqb | hm
      · exact Or.inl (eqb ▸ chosenBound)
      · exact Or.inr ⟨chosen,hm,chosenBound⟩

#print axioms Study.conditional_sound
#print axioms Study.normalizer_encloses
#print axioms Study.normalizer_positive_of_conditional
#print axioms Study.trueMass_positive_of_robust
#print axioms Study.trueMass_add
#print axioms Study.robust_sound
#print axioms Study.order_sound
end SciCert.UQ.CalibratedPosteriorStudy
