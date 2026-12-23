import SciCert.UQ.CalibrationChronologyFamily

/-! Certify a probability interval with distinct enclosing and attained
bounds. Witness vertices bracket the actual ratios under the same
physical likelihood, and convex prior coefficients attain the bracket. -/
namespace SciCert.UQ.CalibrationChronologyAttainment

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains)
open CalibrationChronologyMixture (Roster Row Query Prior Reports Masses trueMass numerator)

structure Report where
  inner : Option Band
  outer : Option Band
  exact : Bool
  status : String
  deriving DecidableEq

abbrev Anchors (n : Nat) := Fin n × Fin n

def names (priors : List (String × Prior)) (anchors : Option (Anchors priors.length)) :
    Option (String × String) :=
  anchors.map fun (i,j) => ((priors.get i).1,(priors.get j).1)

private def anchor (roster : Roster) (rows : List Row) (p : Prior) (q : Query) : Option Band :=
  let v := CalibrationChronologyFamily.generator roster rows p
  if 0 < v.evidence.1 then v.bounds.bind (·.lookup q) else none

private def anchorsChecked (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (q : Query)
    (anchors : Option (Anchors priors.length)) (inner : Option Band) : Bool :=
  match anchors,inner with
  | none,none => true
  | some (i,j),some band =>
    match anchor roster rows (priors.get i).2 q, anchor roster rows (priors.get j).2 q with
    | some left,some right => decide (left.2 = band.1 ∧ right.1 = band.2 ∧ band.1 ≤ band.2)
    | _,_ => false
  | _,_ => false

private def classify (gs : Reports) (r : Report) : String :=
  if r.outer.isNone then "zero-evidence"
  else if r.exact then "exact"
  else if CalibrationChronologyFamily.hasPositive gs then "bounded"
  else "positivity-unresolved"

def checked (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (q : Query)
    (anchors : Option (Anchors priors.length)) (out : Report) : Bool :=
  let gs := CalibrationChronologyFamily.generators roster rows priors
  decide (q ∈ roster.queries ∧ out.outer = CalibrationChronologyFamily.conditionalHull gs q ∧
    out.exact = decide (out.inner = out.outer) ∧ out.status = classify gs out) &&
    anchorsChecked roster rows priors q anchors out.inner

noncomputable section

def covered (bounds : Option Band) (x : ℝ) : Prop := ∃ band, bounds = some band ∧ Contains band x

def Attainable (rows : List Row) (priors : List (String × Prior)) (m : Masses) (query : Query) (x : ℝ) : Prop :=
  ∃ mix : CalibrationChronologyFamily.Mix priors, 0 < CalibrationChronologyFamily.mixedMass rows mix m .evidence ∧
    CalibrationChronologyFamily.mixedPart rows mix m query /
      CalibrationChronologyFamily.mixedMass rows mix m .evidence = x

structure Sound (rows : List Row) (priors : List (String × Prior)) (m : Masses) (query : Query)
    (report : Report) : Prop where
  inner : ∀ x, covered report.inner x → Attainable rows priors m query x
  outer : ∀ x, Attainable rows priors m query x → covered report.outer x
  exact : report.exact = true → ∀ x, Attainable rows priors m query x ↔ covered report.outer x

private theorem anchor_sound (roster : Roster) (rows : List Row) (priors : List (String × Prior))
    (m : Masses) (family : CalibrationChronologyFamily.Sound roster rows priors m) (i : Fin priors.length)
    (q : Query) (requested : q ∈ roster.queries) {band : Band} (run : anchor roster rows (priors.get i).2 q = some band) :
    0 < trueMass rows (priors.get i).2 m .evidence ∧ Contains band
      (numerator rows (priors.get i).2 m q / trueMass rows (priors.get i).2 m .evidence) := by
  have bounds := family.vertexBounds i q requested
  unfold anchor at run
  dsimp only at run
  split at run
  · rename_i lower
    have positive := bounds.1.positive_of_lower lower
    obtain ⟨same,issued,inside⟩ := bounds.2 positive
    have eq : same = band := Option.some.inj (issued.symm.trans run)
    exact ⟨positive,eq ▸ inside⟩
  · cases run

private theorem inner_sound (roster : Roster) (rows : List Row) (priors : List (String × Prior))
    (m : Masses) (family : CalibrationChronologyFamily.Sound roster rows priors m) (q : Query)
    (requested : q ∈ roster.queries) (anchors : Option (Anchors priors.length)) (inner : Option Band)
    (ok : anchorsChecked roster rows priors q anchors inner = true) (x : ℝ) (claimed : covered inner x) :
    Attainable rows priors m q x := by
  obtain ⟨band,rfl,inside⟩ := claimed
  cases anchors with
  | none => simp [anchorsChecked] at ok
  | some pair =>
    obtain ⟨i,j⟩ := pair
    cases a : anchor roster rows (priors.get i).2 q with
    | none => simp only [anchorsChecked,a] at ok; contradiction
    | some left =>
      cases b : anchor roster rows (priors.get j).2 q with
      | none => simp only [anchorsChecked,a,b] at ok; contradiction
      | some right =>
        have verified : left.2 = band.1 ∧ right.1 = band.2 ∧ band.1 ≤ band.2 :=
          of_decide_eq_true (by simpa only [anchorsChecked,a,b] using ok)
        obtain ⟨zi,lo⟩ := anchor_sound roster rows priors m family i q requested a
        obtain ⟨zj,hi⟩ := anchor_sound roster rows priors m family j q requested b
        have bottom : (left.2 : ℝ) ≤ x := by rw [verified.1]; exact inside.1
        have top : x ≤ (right.1 : ℝ) := by rw [verified.2.1]; exact inside.2
        have low := lo.2.trans bottom
        have high := top.trans hi.1
        exact ConvexEvidence.attain_between (fun k => numerator rows (priors.get k).2 m q)
          (fun k => trueMass rows (priors.get k).2 m .evidence) i j zi zj x low high

/-- The inner endpoints use independently checked posterior bounds at two
positive vertices. Exactness requires the attained and enclosing sets to coincide. -/
theorem sound (roster : Roster) (rows : List Row) (priors : List (String × Prior))
    (m : Masses) (family : CalibrationChronologyFamily.Sound roster rows priors m) (q : Query)
    (anchors : Option (Anchors priors.length)) (out : Report)
    (ok : checked roster rows priors q anchors out = true) : Sound rows priors m q out := by
  unfold checked at ok
  obtain ⟨report,brackets⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨requested,outer,exactness,_⟩ := of_decide_eq_true report
  have inner x := inner_sound roster rows priors m family q requested anchors out.inner brackets x
  have surrounding x (achieved : Attainable rows priors m q x) : covered out.outer x := by
    obtain ⟨mix,positive,eq⟩ := achieved
    rw [outer]
    cases enclosure : CalibrationChronologyFamily.conditionalHull
        (CalibrationChronologyFamily.generators roster rows priors) q with
    | some band =>
      exact ⟨band,rfl,by simpa only [eq] using family.conditionalBounds q requested band enclosure mix positive⟩
    | none =>
      obtain ⟨i,_,vertexPositive⟩ := (family.positive mix).mp positive
      let view := CalibrationChronologyFamily.generator roster rows (priors.get i).2
      obtain ⟨band,published,_⟩ := (family.vertexBounds i q requested).2 vertexPositive
      have listed : ((priors.get i).1,view) ∈ CalibrationChronologyFamily.generators roster rows priors :=
        List.mem_map.mpr ⟨priors.get i,List.get_mem priors i,by unfold view; cases priors.get i; rfl⟩
      have kept : band ∈ (CalibrationChronologyFamily.generators roster rows priors).filterMap
          (fun v => v.2.bounds.bind (·.lookup q)) :=
        List.mem_filterMap.mpr ⟨_,listed,published⟩
      unfold CalibrationChronologyFamily.conditionalHull at enclosure
      cases result : (CalibrationChronologyFamily.generators roster rows priors).filterMap
          (fun v => v.2.bounds.bind (·.lookup q)) with
      | nil => simp [result] at kept
      | cons head rest => simp [result,CalibratedPosteriorStudy.hull?] at enclosure
  refine ⟨inner,surrounding,?_⟩
  intro issuedExact x
  have equal : out.inner = out.outer := of_decide_eq_true (exactness.symm.trans issuedExact)
  exact ⟨surrounding x,fun present => inner x (equal.symm ▸ present)⟩

#print axioms sound
end
end SciCert.UQ.CalibrationChronologyAttainment
