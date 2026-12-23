import SciCert.UQ.CalibrationChronologyMixture
import SciCert.UQ.ConvexEvidence

/-! The convex hull mixes complete prior tables. All vertices and all real
mixtures use the same original physical integrals. -/
namespace SciCert.UQ.CalibrationChronologyFamily

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds
open CalibrationChronologyMixture
open ConvexEvidence (Combination average vertex)
open scoped BigOperators

def generator (roster : Roster) (rows : List Row) (p : Prior) : View :=
  let e := normalizerBand rows p
  if e.2 = 0 then ⟨"ZERO_EVIDENCE",e,none⟩
  else ⟨if 0 < e.1 then "BOUNDED" else "POSITIVE_NORMALIZER_UNRESOLVED",
    e,some (roster.queries.map fun q => (q,queryBand rows p q))⟩

def generators (roster : Roster) (rows : List Row) (priors : List (String × Prior)) : Reports :=
  priors.map fun (name,p) => (name,generator roster rows p)

def hasPositive (gs : Reports) : Bool := gs.any fun v => decide (0 < v.2.evidence.1)
def hasZero (gs : Reports) : Bool := gs.any fun v => decide (v.2.evidence.2 = 0)
def allPositive (gs : Reports) : Bool := gs.all fun v => decide (0 < v.2.evidence.1)
def allZero (gs : Reports) : Bool := gs.all fun v => decide (v.2.evidence.2 = 0)

def familyStatus (gs : Reports) : String :=
  if allPositive gs then "all-positive"
  else if allZero gs then "zero-evidence"
  else if hasPositive gs && hasZero gs then "partly-defined"
  else "positivity-unresolved"

def resultKind (gs : Reports) : String :=
  if hasPositive gs then "outer-enclosure"
  else if allZero gs then "zero-evidence"
  else "unresolved"

def evidenceHull (gs : Reports) : Option Band :=
  CalibratedPosteriorStudy.hull? (gs.map fun g => g.2.evidence)

def conditionalHull (gs : Reports) (q : Query) : Option Band :=
  CalibratedPosteriorStudy.hull? (gs.filterMap fun g => g.2.bounds.bind (·.lookup q))

def familyHulls (roster : Roster) (gs : Reports) : Option (List (Query × Band)) :=
  if hasPositive gs then roster.queries.mapM (fun q => (conditionalHull gs q).map (fun b => (q,b))) else none

def rowWeights (priors : List (String × Prior)) (rows : List Row) : Bool :=
  decide (∀ x ∈ priors, (rows.map (weight x.2)).sum = 1)

private theorem generator_evidence (roster : Roster) (rows : List Row) (p : Prior) :
    (generator roster rows p).evidence = normalizerBand rows p := by
  unfold generator
  dsimp only
  split <;> rfl

noncomputable section

abbrev Mix (priors : List (String × Prior)) := Combination priors.length

def mixedWeight {priors : List (String × Prior)} (p : Mix priors) (r : Row) : ℝ :=
  average p fun i => (weight (priors.get i).2 r : ℝ)

def mixedMass {priors : List (String × Prior)} (rows : List Row) (p : Mix priors)
    (m : Masses) (field : Mass) : ℝ :=
  average p fun i => trueMass rows (priors.get i).2 m field

def mixedPart {priors : List (String × Prior)} (rows : List Row) (p : Mix priors)
    (m : Masses) (q : Query) : ℝ :=
  average p fun i => numerator rows (priors.get i).2 m q

theorem mixed_mass_as_weights {priors : List (String × Prior)} (rows : List Row) (p : Mix priors)
    (m : Masses) (field : Mass) : mixedMass rows p m field = (rows.map fun r => mixedWeight p r * m r field).sum := by
  induction rows with
  | nil => simp [mixedMass,average,trueMass,weightedMass]
  | cons r tail ih =>
    simp only [mixedMass,average,trueMass,weightedMass,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [mixedWeight,average,Finset.sum_mul,mul_assoc]

theorem mixed_part_as_weights {priors : List (String × Prior)} (rows : List Row) (p : Mix priors)
    (m : Masses) (q : Query) :
    mixedPart rows p m q =
      match q with
      | .target => (rows.map fun r => mixedWeight p r * m r .event).sum
      | .forecast => (rows.map fun r => mixedWeight p r * m r .future).sum
      | .order d => (rows.map fun r => mixedWeight p r * m r (.order d)).sum
      | other => ((rows.filter (selectsGroup other)).map fun r => mixedWeight p r * m r .evidence).sum := by
  cases q <;> exact mixed_mass_as_weights _ _ _ _

private theorem weights_at {roster rows priors} (ok : valid roster rows priors = true)
    (i : Fin priors.length) (r : Row) (member : r ∈ rows) : 0 ≤ weight (priors.get i).2 r := by
  obtain ⟨_,_,_,_,entries⟩ := of_decide_eq_true ok
  exact ((entries _ (List.get_mem priors i)).2.2 r member).1

theorem mixed_prior {roster rows priors} (ok : valid roster rows priors = true) (normalized : rowWeights priors rows = true)
    (p : Mix priors) : (∀ r ∈ rows, 0 ≤ mixedWeight p r) ∧ (rows.map (mixedWeight p)).sum = 1 := by
  constructor
  · intro r hr
    change 0 ≤ ∑ i : Fin priors.length, p.value i * (weight (priors.get i).2 r : ℝ)
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.nonnegative i) (by exact_mod_cast weights_at ok i r hr))
  · have castSum (f : Row → ℚ) (rs : List Row) :
        (((rs.map f).sum : ℚ) : ℝ) = (rs.map fun r => (f r : ℝ)).sum := by
      induction rs with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]
    have table : ∀ x ∈ priors, (rows.map (weight x.2)).sum = 1 := of_decide_eq_true normalized
    have unit (i : Fin priors.length) : trueMass rows (priors.get i).2 (fun _ _ => 1) .evidence = 1 := by
      have z := congrArg (fun q : ℚ => (q : ℝ)) (table _ (List.get_mem priors i))
      dsimp only at z
      rw [castSum] at z
      simpa only [trueMass,weightedMass,mul_one,Rat.cast_one] using z
    have total : mixedMass rows p (fun _ _ => 1) .evidence = 1 := by
      simpa only [mixedMass,average,unit,mul_one] using p.normalized
    simpa only [mixed_mass_as_weights,mul_one] using total

structure Sound (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (m : Masses) : Prop where
  prior : ∀ p : Mix priors, (∀ r ∈ rows, 0 ≤ mixedWeight p r) ∧ (rows.map (mixedWeight p)).sum = 1
  induced : ∀ (p : Mix priors) field, mixedMass rows p m field =
    (rows.map fun r => mixedWeight p r * m r field).sum
  evidence : ∀ b, evidenceHull (generators roster rows priors) = some b →
    ∀ p : Mix priors, Contains b (mixedMass rows p m .evidence)
  positive : ∀ p : Mix priors, 0 < mixedMass rows p m .evidence ↔
    ∃ i, 0 < p.value i ∧ 0 < trueMass rows (priors.get i).2 m .evidence
  existence : hasPositive (generators roster rows priors) = true →
    ∃ p : Mix priors, 0 < mixedMass rows p m .evidence
  allPositive : familyStatus (generators roster rows priors) = "all-positive" →
    ∀ p : Mix priors, 0 < mixedMass rows p m .evidence
  allZero : familyStatus (generators roster rows priors) = "zero-evidence" →
    ∀ p : Mix priors, mixedMass rows p m .evidence = 0
  partlyDefined : familyStatus (generators roster rows priors) = "partly-defined" →
    (∃ p : Mix priors, 0 < mixedMass rows p m .evidence) ∧
    ∃ p : Mix priors, mixedMass rows p m .evidence = 0
  vertexBounds : ∀ i : Fin priors.length, ∀ q ∈ roster.queries,
    let g := generator roster rows (priors.get i).2
    let z := trueMass rows (priors.get i).2 m .evidence
    MassBound g.evidence z ∧
    (0 < z → ∃ b, g.bounds.bind (·.lookup q) = some b ∧ Contains b (numerator rows (priors.get i).2 m q / z))
  conditionalBounds : ∀ q ∈ roster.queries, ∀ b, conditionalHull (generators roster rows priors) q = some b →
    ∀ p : Mix priors, 0 < mixedMass rows p m .evidence →
      Contains b (mixedPart rows p m q / mixedMass rows p m .evidence)
  familyBounds : ∀ q ∈ roster.queries, ∀ bounds,
    familyHulls roster (generators roster rows priors) = some bounds →
    ∃ b, (q,b) ∈ bounds ∧ (∃ p : Mix priors, 0 < mixedMass rows p m .evidence) ∧
      ∀ p : Mix priors, 0 < mixedMass rows p m .evidence → Contains b (mixedPart rows p m q / mixedMass rows p m .evidence)

theorem sound (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (m : Masses)
    (ok : valid roster rows priors = true) (normalized : rowWeights priors rows = true)
    (values : RowBounds roster rows m) : Sound roster rows priors m := by
  let gs := generators roster rows priors
  let z := fun i : Fin priors.length => trueMass rows (priors.get i).2 m .evidence
  let g := fun i : Fin priors.length => generator roster rows (priors.get i).2
  have bound i : MassBound (g i).evidence (z i) := by
    rw [show (g i).evidence = normalizerBand rows (priors.get i).2 from generator_evidence _ _ _]
    exact weighted_mass_enclosed rows (weight (priors.get i).2) (fun r => band r .evidence)
      (fun r => m r .evidence) (weights_at ok i) (fun r hr => (values r hr).1 .evidence)
  have nonnegative i : 0 ≤ z i :=
    (by exact_mod_cast (bound i).nonnegative : (0:ℝ) ≤ (g i).evidence.1).trans (bound i).lower
  have listed i : ((priors.get i).1,g i) ∈ gs :=
    List.mem_map.mpr ⟨priors.get i,List.get_mem priors i,by dsimp only [g]⟩
  have indexOf entry (used : entry ∈ gs) : ∃ i, ((priors.get i).1,g i) = entry := by
    obtain ⟨p,member,equal⟩ := List.mem_map.mp used
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp member
    refine ⟨i,?_⟩
    rw [show g i = generator roster rows (priors.get i).2 from rfl,hi]
    cases p
    exact equal
  have vertexBound i q (requested : q ∈ roster.queries) (positive : 0 < z i) :
      ∃ b, (g i).bounds.bind (·.lookup q) = some b ∧ Contains b (numerator rows (priors.get i).2 m q / z i) := by
    have possible : (normalizerBand rows (priors.get i).2).2 ≠ 0 := by
      intro zero
      exact positive.ne' ((bound i).zero_of_upper (by simpa [g,generator_evidence] using zero))
    refine ⟨queryBand rows (priors.get i).2 q,?_,query_sound _ _ _ _ (weights_at ok i) values positive q requested⟩
    simp only [g,generator,possible,if_false,Option.bind_some]
    exact lookup_map_query _ _ q requested
  have positiveVertex (positive : hasPositive gs = true) : ∃ p : Mix priors, 0 < mixedMass rows p m .evidence := by
    obtain ⟨item,member,lower⟩ := List.any_eq_true.mp positive
    obtain ⟨i,hi⟩ := indexOf item member
    have pos : 0 < (g i).evidence.1 := by
      have sign : 0 < item.2.evidence.1 := of_decide_eq_true lower
      simpa [← hi] using sign
    refine ⟨vertex i, ?_⟩
    change 0 < average (vertex i) z
    rw [ConvexEvidence.at_vertex]
    exact (bound i).positive_of_lower pos
  have classification :
      (familyStatus gs = "all-positive" → allPositive gs = true) ∧
      (familyStatus gs = "zero-evidence" → allZero gs = true) ∧
      (familyStatus gs = "partly-defined" → hasPositive gs = true ∧ hasZero gs = true) := by
    cases a : allPositive gs <;> cases b : allZero gs <;> cases c : hasPositive gs <;> cases d : hasZero gs <;>
      simp [familyStatus,a,b,c,d]
  have conditional (q : Query) (requested : q ∈ roster.queries) (b : Band)
      (hull : conditionalHull gs q = some b) (p : Mix priors) (total : 0 < mixedMass rows p m .evidence) :
      Contains b (mixedPart rows p m q / mixedMass rows p m .evidence) := by
    apply ConvexEvidence.ratio_enclosed p (fun i => numerator rows (priors.get i).2 m q) z b nonnegative ?_ ?_ total
    · intro i zero
      exact numerator_at_zero roster rows (priors.get i).2 m (weights_at ok i) values q requested zero
    · intro i hi
      obtain ⟨c,entry,inside⟩ := vertexBound i q requested hi
      exact CalibratedPosteriorStudy.hull_contains hull
        (List.mem_filterMap.mpr ⟨_,listed i,entry⟩) _ inside
  refine ⟨mixed_prior ok normalized,fun p field => mixed_mass_as_weights rows p m field,?_,
    fun p => ConvexEvidence.positive_iff p z nonnegative,positiveVertex,?_,?_,?_,?_,conditional,?_⟩
  · intro b run p
    apply ConvexEvidence.average_contains p z b
    intro i
    exact CalibratedPosteriorStudy.hull_contains run
      (List.mem_map.mpr ⟨_,listed i,rfl⟩) _ ⟨(bound i).lower,(bound i).upper⟩
  · intro status p
    have pos i : 0 < z i := (bound i).positive_of_lower (of_decide_eq_true
      (List.all_eq_true.mp (classification.1 status) _ (listed i)))
    obtain ⟨i,used⟩ : ∃ i, 0 < p.value i := by
      by_contra! missing
      have zero i := le_antisymm (missing i) (p.nonnegative i)
      have one := p.normalized
      simp [zero] at one
    exact (ConvexEvidence.positive_iff p z nonnegative).mpr ⟨i,used,pos i⟩
  · intro status p
    have empty i : z i = 0 := (bound i).zero_of_upper (of_decide_eq_true
      (List.all_eq_true.mp (classification.2.1 status) _ (listed i)))
    change (∑ i, p.value i * z i) = 0
    simp [empty]
  · intro status
    obtain ⟨positive,zero⟩ := classification.2.2 status
    obtain ⟨item,member,upper⟩ := List.any_eq_true.mp zero
    obtain ⟨i,hi⟩ := indexOf item member
    have nil : (g i).evidence.2 = 0 := by
      have sign : item.2.evidence.2 = 0 := of_decide_eq_true upper
      simpa [← hi] using sign
    exact ⟨positiveVertex positive,vertex i,(ConvexEvidence.at_vertex i z).trans ((bound i).zero_of_upper nil)⟩
  · exact fun i q req => ⟨bound i,vertexBound i q req⟩
  · intro q requested table run
    unfold familyHulls at run
    split at run
    · rename_i positive
      obtain ⟨entry,inTable,found⟩ := CalibratedPosteriorStudy.map_some_member
        (fun q => (conditionalHull gs q).map (fun b => (q,b))) _ run requested
      obtain ⟨b,hull,same⟩ := Option.map_eq_some_iff.mp found
      exact ⟨b,same.symm ▸ inTable,positiveVertex positive,conditional q requested b hull⟩
    · cases run

#print axioms mixed_prior
#print axioms mixed_part_as_weights
#print axioms sound
end
end SciCert.UQ.CalibrationChronologyFamily
