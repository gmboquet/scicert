import SciCert.UQ.StratigraphicPosteriorMeasure
import SciCert.UQ.CalibratedOrderMeasure

/-! The declared prior family is the convex hull of the baseline and its
contamination endpoints. All endpoint and interior priors share the same
realized likelihood and physical target on the original dated cells. -/
namespace SciCert.UQ.StratigraphicPriorSensitivity

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (label?)
open AffinePolygonMoments (Band)
open StratigraphicPosteriorOriginals (Reconstruction Prior WorldId)
open StratigraphicPosteriorReports (Rows weight mass)
open StratigraphicPosteriorMeasure (PhysicalMasses)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass weighted_mass_enclosed weightedMass_add
  probability_encloses)
open CalibratedPosteriorMixture (probability)
open scoped BigOperators

structure Registration where
  baseline : String
  fraction : ℚ
  alternatives : List String
  deriving DecidableEq

private def fields (request : Value) : Option (List (String × Value)) := do
  let .object fields := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? fields "format")
  let .object q ← field? fields "prior_sensitivity" | none
  let optional := ["retain_modes"].filter fun key => (q.lookup key).isSome
  object? (["baseline","contamination","alternatives"] ++ optional) (.object q)

private def modeFlag (q : List (String × Value)) : Option Bool :=
  match q.lookup "retain_modes" with
  | none => some false
  | some (.bool enabled) => some enabled
  | _ => none

def retainsModes (request : Value) : Option Bool :=
  (fields request).bind modeFlag

def read (request : Value) : Option Registration := do
  let q ← fields request
  let _ ← modeFlag q
  let baseline ← label? (← field? q "baseline")
  let fraction ← rational? 96 (← field? q "contamination")
  let names ← array? label? (← field? q "alternatives")
  guard (0 ≤ fraction ∧ fraction ≤ 1 ∧ 0 < names.length ∧ names.length ≤ 63 ∧ names.Nodup ∧ baseline ∉ names)
  return ⟨baseline,fraction,names.mergeSort (fun a b => a ≤ b)⟩

abbrev Vertices := List (String × Prior)

def vertices (s : Reconstruction) (q : Registration) : Option Vertices := do
  let base ← s.priors.lookup q.baseline
  let alternatives ← q.alternatives.mapM fun label => do return (label, ← s.priors.lookup label)
  if q.fraction = 0 then return [(q.baseline,base)]
  return (q.baseline,base) :: alternatives.map fun (label,other) =>
    (label,s.worldIds.map fun id => (id,(1-q.fraction)*weight base id + q.fraction*weight other id))

def checks (rows : Rows) (vs : Vertices) : Bool :=
  decide ((vs.map Prod.fst).Nodup ∧ vs ≠ [] ∧ (rows.map Prod.fst).Nodup) &&
  vs.all (fun (_,p) =>
    decide ((rows.map fun r => weight p r.1).sum = 1) &&
    rows.all (fun r => match p.lookup r.1 with | none => false | some w => decide (0 ≤ w)))

structure Report where
  normalizer : Band
  status : String
  probability : Option Band
  deriving DecidableEq

abbrev Reports := List (String × Report)

def normalizer (rows : Rows) (p : Prior) : Band :=
  weightedBand rows (fun r => weight p r.1) (fun r => r.2.masses.evidence)

def targetMass (rows : Rows) (p : Prior) (outside : Bool) : Band :=
  weightedBand rows (fun r => weight p r.1)
    (fun r => if outside then r.2.masses.complement else r.2.masses.event)

def vertexReport (rows : Rows) (p : Prior) : Report :=
  let z := normalizer rows p
  if 0 < z.1 then
    ⟨z,"BOUNDED",some (probability (targetMass rows p false) (targetMass rows p true))⟩
  else ⟨z,if z.2 = 0 then "ZERO_EVIDENCE" else "POSITIVE_NORMALIZER_UNRESOLVED",none⟩

def reports (rows : Rows) (vs : Vertices) : Reports :=
  vs.map fun (name,p) => (name,vertexReport rows p)

def hull (rs : Reports) : Option Band :=
  (rs.mapM (fun (r : String × Report) => r.2.probability)).bind CalibratedPosteriorStudy.hull?

def replay (study : Option Reconstruction) (request : Value) (phase : Bool) : Option (Rows × Vertices) := do
  let s ← study
  let q ← read request
  let rows ← s.phaseIntegrals phase
  let vs ← vertices s q
  return (rows,vs)

noncomputable section

open MeasureTheory Set
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (integrate_records)
open CalibratedPosteriorMeasure

/-- All vertex priors use the integrals of one shared collection of physical
realizations. Full evidence is the sum of the original event and complement. -/
structure WorldBounds (row : WorldId × CalibratedPolygonPosterior.Integrated) (a b : ℝ) : Prop where
  evidence : MassBound row.2.masses.evidence (a+b)
  event : MassBound row.2.masses.event a
  complement : MassBound row.2.masses.complement b

def nonnegative (rows : Rows) : Bool :=
  rows.all fun r => decide (0 ≤ r.2.masses.evidence.1 ∧ 0 ≤ r.2.masses.event.1 ∧ 0 ≤ r.2.masses.complement.1)

theorem world_bounds (s : Reconstruction) (phase : Bool) (rows : Rows)
    (opened : s.phaseIntegrals phase = some rows)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true) (signed : nonnegative rows = true) (a b : WorldId → ℝ)
    (actual : PhysicalMasses s phase a b) :
    ∀ row ∈ rows, WorldBounds row (a row.1) (b row.1) := by
  intro row used
  obtain ⟨archive,registered,w,world,identity,reported⟩ := s.phaseIntegrals_source phase opened used
  obtain ⟨regions,selected,m,included,excluded⟩ := actual archive registered w world
  have src := source archive registered
  have geo := List.all_eq_true.mp geometry archive registered
  have sep := List.all_eq_true.mp separation archive registered
  have computed := src.replayed w world phase regions row.2 selected reported
  obtain ⟨prior,verified,ordered⟩ := archive.phase_geometry src geo sep w world phase regions row.2 selected reported
  let likelihood := registeredLikelihood w.registered m.reading
  have regionVerified (d : Region) (hd : d ∈ regions) : d.verified = true :=
    List.all_eq_true.mp verified d (integrate_records computed hd)
  have disjoint := datedSeparation_sound regions archive.inputs.dateCoordinate regionVerified ordered
  have localInt (d : Region) (hd : d ∈ regions) : IntegrableOn likelihood (domain d.rows) :=
    registeredLikelihood_integrable d (regionVerified d hd) w.registered m.reading (m.measured d hd)
  have integrable := (regionalIntegral_support regions likelihood disjoint localInt).1
  have inside := datedSupport_subset regions (src.contained phase regions selected)
  have partition : (∫ x in datedSupport regions, likelihood x ∂uniformPrior archive.inputs.prior) =
      m.eventMass + m.complementMass :=
    CalibratedOrderMeasure.support_partition archive.inputs.prior prior (datedSupport regions)
      (targetEvent m.target archive.inputs.event) inside m.measurable likelihood integrable
  have bounded := archive.phase_measure src geo sep w world phase regions row.2 selected reported
    m.reading m.target m.measurable m.adopted m.measured m.within
  have signs : 0 ≤ row.2.masses.evidence.1 ∧ 0 ≤ row.2.masses.event.1 ∧ 0 ≤ row.2.masses.complement.1 :=
    of_decide_eq_true (List.all_eq_true.mp signed row used)
  rw [identity,included,excluded]
  refine ⟨⟨signs.1,?_,?_⟩,⟨signs.2.1,bounded.2.1.1,bounded.2.1.2⟩,
    ⟨signs.2.2,bounded.2.2.1,bounded.2.2.2⟩⟩
  · rw [← partition]
    exact bounded.1.1
  · rw [← partition]
    exact bounded.1.2

private theorem vertex_weights {rows : Rows} {vs : Vertices} (verified : checks rows vs = true)
    {v : String × Prior} (member : v ∈ vs) {row : WorldId × CalibratedPolygonPosterior.Integrated}
    (used : row ∈ rows) : 0 ≤ weight v.2 row.1 := by
  obtain ⟨name,p⟩ := v
  have named := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).2 (name,p) member
  have selected := List.all_eq_true.mp (Bool.and_eq_true_iff.mp named).2 row used
  cases found : p.lookup row.1 with
  | none => simp [found] at selected
  | some w => simpa [weight,found] using selected

def denominator (rows : Rows) (p : Prior) (a b : WorldId → ℝ) := mass rows p a + mass rows p b

theorem vertex_probability (rows : Rows) (p : Prior) (a b : WorldId → ℝ)
    (hw : ∀ row ∈ rows, 0 ≤ weight p row.1)
    (bounded : ∀ row ∈ rows, WorldBounds row (a row.1) (b row.1)) :
    let report := vertexReport rows p
    MassBound report.normalizer (denominator rows p a b) ∧
    (∀ band, report.probability = some band →
      0 < denominator rows p a b ∧ Contains band (mass rows p a / denominator rows p a b)) := by
  have z := weighted_mass_enclosed rows (fun r => weight p r.1) (fun r => r.2.masses.evidence)
    (fun r => a r.1 + b r.1) hw (fun r h => (bounded r h).evidence)
  have partition : mass rows p (fun id => a id + b id) = denominator rows p a b :=
    weightedMass_add rows (fun r => weight p r.1) (fun r => a r.1) (fun r => b r.1)
  change MassBound (normalizer rows p) (mass rows p (fun id => a id + b id)) at z
  rw [partition] at z
  have reportZ : (vertexReport rows p).normalizer = normalizer rows p := by
    dsimp only [vertexReport]
    split <;> rfl
  refine ⟨by rw [reportZ]; exact z,?_⟩
  intro band published
  by_cases lower : 0 < (normalizer rows p).1
  · have has : probability (targetMass rows p false) (targetMass rows p true) = band := by
      simpa [vertexReport,lower] using published
    have inside := probability_encloses
      (weighted_mass_enclosed rows (fun r => weight p r.1) (fun r => r.2.masses.event)
        (fun r => a r.1) hw (fun r h => (bounded r h).event))
      (weighted_mass_enclosed rows (fun r => weight p r.1) (fun r => r.2.masses.complement)
        (fun r => b r.1) hw (fun r h => (bounded r h).complement))
      (z.positive_of_lower lower)
    refine ⟨z.positive_of_lower lower,?_⟩
    rw [← has]
    exact inside
  · simp [vertexReport,lower] at published

/-- A continuous rather than enumerated family of mixtures of the endpoint
priors. The coefficients are real and chosen independently of this replay. -/
structure Combination (vs : Vertices) where
  value : Fin vs.length → ℝ
  nonnegative : ∀ i, 0 ≤ value i
  normalized : ∑ i, value i = 1

def mixedMass (rows : Rows) {vs : Vertices} (p : Combination vs) (part : WorldId → ℝ) : ℝ :=
  ∑ i : Fin vs.length, p.value i * mass rows (vs.get i).2 part

def mixedWeight {vs : Vertices} (p : Combination vs) (id : WorldId) : ℝ :=
  ∑ i : Fin vs.length, p.value i * (weight (vs.get i).2 id : ℝ)

theorem mixedMass_as_weights (rows : Rows) {vs : Vertices} (p : Combination vs) (part : WorldId → ℝ) :
    mixedMass rows p part = (rows.map fun r => mixedWeight p r.1 * part r.1).sum := by
  induction rows with
  | nil => simp [mixedMass,mass,weightedMass]
  | cons row rest ih =>
    simp only [mixedMass,mass,weightedMass,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [mixedWeight,Finset.sum_mul,mul_assoc]

/-- The decoded vertices and all their admitted combinations are genuine
probability weights on the original world roster. -/
theorem mixed_prior {rows : Rows} {vs : Vertices} (verified : checks rows vs = true) (p : Combination vs) :
    (∀ r ∈ rows, 0 ≤ mixedWeight p r.1) ∧ (rows.map fun r => mixedWeight p r.1).sum = 1 := by
  constructor
  · intro r used
    unfold mixedWeight
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (p.nonnegative i) (by exact_mod_cast vertex_weights verified (List.get_mem vs i) used)
  · have castSum (prior : Prior) (rs : Rows) : (((rs.map fun r => weight prior r.1).sum : ℚ) : ℝ) =
        (rs.map fun r => (weight prior r.1 : ℝ)).sum := by
      induction rs with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]
    have unitMass (i : Fin vs.length) : mass rows (vs.get i).2 (fun _ => 1) = 1 := by
      cases found : vs.get i with
      | mk name prior =>
        have member : (name,prior) ∈ vs := found ▸ List.get_mem vs i
        have registered := List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).2 (name,prior) member
        have total : (rows.map fun r => weight prior r.1).sum = 1 :=
          of_decide_eq_true (Bool.and_eq_true_iff.mp registered).1
        have realTotal := congrArg (fun q : ℚ => (q : ℝ)) total
        simp only [castSum] at realTotal
        simpa only [found,mass,weightedMass,mul_one,Rat.cast_one] using realTotal
    have one : mixedMass rows p (fun _ => 1) = 1 := by
      simpa only [mixedMass,unitMass,mul_one] using p.normalized
    simpa only [mixedMass_as_weights,mul_one] using one

private theorem convex_ratio {vs : Vertices} (p : Combination vs) (a z : Fin vs.length → ℝ) (band : Band)
    (positive : ∀ i, 0 < z i) (bounded : ∀ i, Contains band (a i / z i)) :
    0 < (∑ i, p.value i * z i) ∧ Contains band ((∑ i, p.value i * a i) / (∑ i, p.value i * z i)) := by
  have chosen : ∃ i, 0 < p.value i := by
    by_contra miss
    have zero (i) : p.value i = 0 := le_antisymm (le_of_not_gt (fun h => miss ⟨i,h⟩)) (p.nonnegative i)
    simpa [zero] using p.normalized
  obtain ⟨i,used⟩ := chosen
  have nonnegative (j) : 0 ≤ p.value j * z j := mul_nonneg (p.nonnegative j) (positive j).le
  have denominatorPositive : 0 < ∑ j, p.value j * z j :=
    (mul_pos used (positive i)).trans_le (Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i))
  refine ⟨denominatorPositive,?_,?_⟩
  · apply (le_div_iff₀ denominatorPositive).mpr
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have point := mul_le_mul_of_nonneg_left ((le_div_iff₀ (positive j)).mp (bounded j).1) (p.nonnegative j)
    simpa only [mul_left_comm] using point
  · apply (div_le_iff₀ denominatorPositive).mpr
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have point := mul_le_mul_of_nonneg_left ((div_le_iff₀ (positive j)).mp (bounded j).2) (p.nonnegative j)
    simpa only [mul_left_comm] using point

/-- The same partition masses support every admitted convex combination.
The normalized mixture keeps the original endpoint evidences in its denominator. -/
def FamilyEnclosures (rows : Rows) (vs : Vertices) (a b : WorldId → ℝ) : Prop :=
  (∀ v ∈ vs, MassBound (vertexReport rows v.2).normalizer (denominator rows v.2 a b) ∧
    ∀ band, (vertexReport rows v.2).probability = some band →
      0 < denominator rows v.2 a b ∧ Contains band (mass rows v.2 a / denominator rows v.2 a b)) ∧
  (∀ p : Combination vs, (∀ r ∈ rows, 0 ≤ mixedWeight p r.1) ∧
    (rows.map fun r => mixedWeight p r.1).sum = 1) ∧
  ∀ band, hull (reports rows vs) = some band → ∀ p : Combination vs,
    0 < mixedMass rows p a + mixedMass rows p b ∧
      Contains band (mixedMass rows p a / (mixedMass rows p a + mixedMass rows p b))

theorem enclose_family (rows : Rows) (vs : Vertices) (a b : WorldId → ℝ)
    (verified : checks rows vs = true)
    (rowBounds : ∀ r ∈ rows, WorldBounds r (a r.1) (b r.1)) : FamilyEnclosures rows vs a b := by
  have each (v : String × Prior) (member : v ∈ vs) := vertex_probability rows v.2 a b
    (fun r used => vertex_weights verified member used) rowBounds
  refine ⟨each,mixed_prior verified,?_⟩
  intro band reported p
  unfold hull at reported
  obtain ⟨bands,all,selected⟩ := Option.bind_eq_some_iff.mp reported
  have perVertex (i : Fin vs.length) :
      0 < denominator rows (vs.get i).2 a b ∧
      Contains band (mass rows (vs.get i).2 a / denominator rows (vs.get i).2 a b) := by
    have v := List.get_mem vs i
    have r : ((vs.get i).1,vertexReport rows (vs.get i).2) ∈ reports rows vs :=
      List.mem_map.mpr ⟨vs.get i,v,rfl⟩
    obtain ⟨localBand,used,found⟩ := CalibratedPosteriorStudy.map_some_member (fun r => r.2.probability)
      (reports rows vs) all r
    have bounded := (each (vs.get i) v).2 localBand found
    exact ⟨bounded.1,CalibratedPosteriorStudy.hull_contains selected used _ bounded.2⟩
  have covered := convex_ratio p (fun i => mass rows (vs.get i).2 a)
    (fun i => denominator rows (vs.get i).2 a b) band (fun i => (perVertex i).1) (fun i => (perVertex i).2)
  simpa only [mixedMass,denominator,mul_add,Finset.sum_add_distrib] using covered

def Sound (s : Reconstruction) (q : Registration) (phase : Bool) : Prop :=
  ∀ rows vs, s.phaseIntegrals phase = some rows → vertices s q = some vs →
    ∀ a b : WorldId → ℝ, PhysicalMasses s phase a b → FamilyEnclosures rows vs a b

theorem sound (s : Reconstruction) (q : Registration) (phase : Bool)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true)
    (verified : ∀ rows vs, s.phaseIntegrals phase = some rows → vertices s q = some vs →
      nonnegative rows = true ∧ checks rows vs = true) :
    Sound s q phase := by
  intro rows vs opened registered a b actual
  obtain ⟨signed,weights⟩ := verified rows vs opened registered
  exact enclose_family rows vs a b weights
    (world_bounds s phase rows opened source geometry separation signed a b actual)

#print axioms enclose_family
#print axioms world_bounds
#print axioms vertex_probability
#print axioms mixedMass_as_weights
#print axioms mixed_prior
#print axioms sound
end
end SciCert.UQ.StratigraphicPriorSensitivity
