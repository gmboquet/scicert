import SciCert.UQ.CalibratedPosteriorBounds
import Mathlib.Data.Finset.Prod

/-! Count a finite acceptance event using inner and outer certificates.
The product model combines separate fitted acquisition groups and an
independent count observation conditional on the selected history. -/
namespace SciCert.Statistics.FiniteFittedLikelihood

open SciCert.UQ.AffinePolygonMoments (Band)
open SciCert.UQ.CalibratedPosteriorBounds
open SciCert.UQ.CalibratedPosteriorMixture (probability subtractEndpoints)

def ageBand {α : Type*} (population inner outer : Finset α) : Band :=
  ((inner.card : ℚ) / population.card, (outer.card : ℚ) / population.card)

noncomputable def ageMass {α : Type*} (population accepted : Finset α) : ℝ :=
  (accepted.card : ℝ) / population.card

private def consAge : (ℕ × List ℕ) ↪ List ℕ where
  toFun pair := pair.1 :: pair.2
  inj' := by
    rintro ⟨age, ages⟩ ⟨other, others⟩ equal
    change age :: ages = other :: others at equal
    exact Prod.ext (List.cons.inj equal).1 (List.cons.inj equal).2

/-- Each tuple assigns one age per axis, indexed by the registered group order. -/
def ageRectangle : List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | axis :: axes => (axis ×ˢ ageRectangle axes).map consAge

theorem mem_ageRectangle_cons {axis : Finset ℕ} {axes : List (Finset ℕ)} {age : ℕ} {ages : List ℕ} :
    age :: ages ∈ ageRectangle (axis :: axes) ↔ age ∈ axis ∧ ages ∈ ageRectangle axes := by
  change age :: ages ∈ (axis ×ˢ ageRectangle axes).map consAge ↔ _
  constructor
  · intro member
    obtain ⟨pair, product, equal⟩ := Finset.mem_map.mp member
    have same : pair = (age, ages) := consAge.injective equal
    subst pair
    exact Finset.mem_product.mp product
  · intro member
    exact Finset.mem_map.mpr ⟨(age, ages), Finset.mem_product.mpr member, rfl⟩

theorem ageRectangle_mono {population accepted : List (Finset ℕ)}
    (contained : List.Forall₂ (· ⊆ ·) accepted population) :
    ageRectangle accepted ⊆ ageRectangle population := by
  induction contained with
  | nil => exact fun _ member => member
  | @cons inner outer inners outers subset _ ih =>
    intro tuple member
    change tuple ∈ (inner ×ˢ ageRectangle inners).map consAge at member
    obtain ⟨⟨age, ages⟩, product, rfl⟩ := Finset.mem_map.mp member
    obtain ⟨left, right⟩ := Finset.mem_product.mp product
    exact mem_ageRectangle_cons.mpr ⟨subset left, ih right⟩

theorem ageRectangle_nonempty (axes : List (Finset ℕ))
    (populated : ∀ axis ∈ axes, axis.Nonempty) : (ageRectangle axes).Nonempty := by
  induction axes with
  | nil => exact ⟨[], by simp [ageRectangle]⟩
  | cons axis rest ih =>
    obtain ⟨age, present⟩ := populated axis (by simp)
    obtain ⟨ages, assigned⟩ := ih (fun other member => populated other (List.mem_cons_of_mem _ member))
    exact ⟨age :: ages, mem_ageRectangle_cons.mpr ⟨present, assigned⟩⟩

@[simp] theorem ageRectangle_card_cons (axis : Finset ℕ) (axes : List (Finset ℕ)) :
    (ageRectangle (axis :: axes)).card = axis.card * (ageRectangle axes).card := by
  simp [ageRectangle, Finset.card_product]

/-- Exact mass of the joint event under the uniform law on the whole rectangle. -/
noncomputable def uniformRectangleMass (axes : List (Finset ℕ × Finset ℕ)) : ℝ :=
  ageMass (ageRectangle (axes.map Prod.fst)) (ageRectangle (axes.map Prod.snd))

theorem uniformRectangleMass_eq_product (axes : List (Finset ℕ × Finset ℕ)) :
    uniformRectangleMass axes = (axes.map fun axis => ageMass axis.1 axis.2).prod := by
  induction axes with
  | nil => simp [uniformRectangleMass, ageMass, ageRectangle]
  | cons axis axes ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]
    simp only [uniformRectangleMass, ageMass, List.map_cons, ageRectangle_card_cons, Nat.cast_mul]
    exact mul_div_mul_comm _ _ _ _

theorem ageMass_nonneg {α : Type*} (population accepted : Finset α) : 0 ≤ ageMass population accepted :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ageMass_pos_iff {α : Type*} {population accepted : Finset α} (contained : accepted ⊆ population) :
    0 < ageMass population accepted ↔ accepted.Nonempty := by
  classical
  constructor
  · intro positive
    by_contra empty
    have zero := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [ageMass, zero] at positive
  · intro nonempty
    have count := Finset.card_pos.mpr nonempty
    have total := count.trans_le (Finset.card_le_card contained)
    exact div_pos (by exact_mod_cast count) (by exact_mod_cast total)

theorem ageMass_enclosed {α : Type*} {population inner accepted outer : Finset α}
    (certain : inner ⊆ accepted) (possible : accepted ⊆ outer) :
    MassBound (ageBand population inner outer) (ageMass population accepted) := by
  have lower : (inner.card : ℝ) ≤ accepted.card := by
    exact_mod_cast Finset.card_le_card certain
  have upper : (accepted.card : ℝ) ≤ outer.card := by
    exact_mod_cast Finset.card_le_card possible
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simpa [ageBand,ageMass] using div_le_div_of_nonneg_right lower (Nat.cast_nonneg population.card)
  · simpa [ageBand,ageMass] using div_le_div_of_nonneg_right upper (Nat.cast_nonneg population.card)

def agePairs (keep : Nat × Nat → Bool) (first second : Finset Nat) : Finset (Nat × Nat) :=
  (first ×ˢ second).filter fun pair => keep pair

def ageOrder (order : Ordering) (pair : Nat × Nat) : Bool :=
  decide (compare pair.1 pair.2 = order)

def ageLagWindow (lower upper : Int) (pair : Nat × Nat) : Bool :=
  let lag := (pair.1 : Int) - (pair.2 : Int)
  decide (lower ≤ lag ∧ lag ≤ upper)

private theorem agePairs_mono {keep : Nat × Nat → Bool} {a b c d : Finset Nat}
    (left : a ⊆ c) (right : b ⊆ d) : agePairs keep a b ⊆ agePairs keep c d := by
  intro pair member
  unfold agePairs at member ⊢
  obtain ⟨product, kept⟩ := Finset.mem_filter.mp member
  obtain ⟨first, second⟩ := Finset.mem_product.mp product
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨left first, right second⟩, kept⟩

def agePairCountBand (keep : Nat × Nat → Bool) (aIn aOut bIn bOut : Finset Nat) : Band :=
  ((agePairs keep aIn bIn).card, (agePairs keep aOut bOut).card)

private theorem agePairCount_enclosed {keep : Nat × Nat → Bool} {aIn a aOut bIn b bOut : Finset Nat}
    (aLower : aIn ⊆ a) (aUpper : a ⊆ aOut) (bLower : bIn ⊆ b) (bUpper : b ⊆ bOut) :
    MassBound (agePairCountBand keep aIn aOut bIn bOut) (agePairs keep a b).card := by
  constructor
  · simpa [agePairCountBand] using
      (show (0 : ℚ) ≤ ((agePairs keep aIn bIn).card : ℚ) from Nat.cast_nonneg _)
  · simpa [agePairCountBand] using (show ((agePairs keep aIn bIn).card : ℝ) ≤ (agePairs keep a b).card by
      exact_mod_cast Finset.card_le_card (agePairs_mono (keep := keep) aLower bLower))
  · simpa [agePairCountBand] using (show ((agePairs keep a b).card : ℝ) ≤ (agePairs keep aOut bOut).card by
      exact_mod_cast Finset.card_le_card (agePairs_mono (keep := keep) aUpper bUpper))

/-- Conditioning on the fitted readouts leaves a uniform law on the two
accepted age sets. When either set is empty, this history has zero fitted mass. -/
noncomputable def agePairProbability (keep : Nat × Nat → Bool) (a b : Finset Nat) : ℝ :=
  let yes : ℝ := (agePairs keep a b).card
  let no : ℝ := (agePairs (fun pair => !keep pair) a b).card
  yes / (yes + no)

def agePairBand (keep : Nat × Nat → Bool) (aIn aOut bIn bOut : Finset Nat) : Band :=
  if aIn.Nonempty ∧ bIn.Nonempty then
    probability (agePairCountBand keep aIn aOut bIn bOut)
      (agePairCountBand (fun pair => !keep pair) aIn aOut bIn bOut)
  else (0,1)

theorem agePairBand_enclosed {keep : Nat × Nat → Bool} {aIn a aOut bIn b bOut : Finset Nat}
    (aLower : aIn ⊆ a) (aUpper : a ⊆ aOut) (bLower : bIn ⊆ b) (bUpper : b ⊆ bOut) :
    Contains (agePairBand keep aIn aOut bIn bOut) (agePairProbability keep a b) := by
  let yes : Finset (Nat × Nat) := agePairs keep a b
  let no : Finset (Nat × Nat) := agePairs (fun pair => !keep pair) a b
  have y0 : (0 : ℝ) ≤ yes.card := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ no.card := Nat.cast_nonneg _
  unfold agePairBand
  split
  next inner =>
    obtain ⟨⟨first, fa⟩, ⟨second, fb⟩⟩ := inner
    have pair : (first, second) ∈ a ×ˢ b := Finset.mem_product.mpr ⟨aLower fa, bLower fb⟩
    have total : (0 : ℝ) < (yes.card : ℝ) + no.card := by
      by_cases selected : keep (first, second) = true
      · have hit : (first, second) ∈ yes := Finset.mem_filter.mpr ⟨pair, selected⟩
        exact add_pos_of_pos_of_nonneg (by exact_mod_cast Finset.card_pos.mpr ⟨_, hit⟩) n0
      · have miss : (first, second) ∈ no := Finset.mem_filter.mpr ⟨pair, by simp [selected]⟩
        exact add_pos_of_nonneg_of_pos y0 (by exact_mod_cast Finset.card_pos.mpr ⟨_, miss⟩)
    exact probability_encloses (agePairCount_enclosed aLower aUpper bLower bUpper)
      (agePairCount_enclosed aLower aUpper bLower bUpper) total
  next _ =>
    have unit : (0 : ℝ) ≤ agePairProbability keep a b ∧ agePairProbability keep a b ≤ 1 := by
      change 0 ≤ (yes.card : ℝ) / (yes.card + no.card) ∧ (yes.card : ℝ) / (yes.card + no.card) ≤ 1
      constructor
      · exact div_nonneg y0 (add_nonneg y0 n0)
      · by_cases empty : (yes.card : ℝ) + no.card = 0
        · simp [empty]
        · exact (div_le_iff₀ (lt_of_le_of_ne (add_nonneg y0 n0) (Ne.symm empty))).2 (by linarith)
    simpa [Contains] using unit

def mulBand (a b : Band) : Band := (a.1 * b.1, a.2 * b.2)

theorem mul_enclosed {a b : Band} {u v : ℝ} (first : MassBound a u) (second : MassBound b v) :
    MassBound (mulBand a b) (u * v) := by
  have a0 : (0 : ℝ) ≤ a.1 := by exact_mod_cast first.nonnegative
  have b0 : (0 : ℝ) ≤ b.1 := by exact_mod_cast second.nonnegative
  have u0 := a0.trans first.lower
  have v0 := b0.trans second.lower
  constructor
  · exact mul_nonneg first.nonnegative second.nonnegative
  · simpa only [mulBand,Rat.cast_mul] using mul_le_mul first.lower second.lower b0 u0
  · simpa only [mulBand,Rat.cast_mul] using mul_le_mul first.upper second.upper v0 (u0.trans first.upper)

def complementWeightBand (weights : Band) : Band := (1 - weights.2, 1 - weights.1)

def conditionedMixtureWeightBand (weights first second : Band) : Band :=
  probability (mulBand weights first) (mulBand (complementWeightBand weights) second)

noncomputable def conditionedMixtureWeight (weight first second : ℝ) : ℝ :=
  weight * first / (weight * first + (1 - weight) * second)

/-- Update the first weight of a two-component law after observing a shared event. -/
theorem conditionedMixtureWeight_enclosed {weights first second : Band} {weight a b : ℝ}
    (unit : 0 ≤ weights.1 ∧ weights.2 ≤ 1) (weightBound : Contains weights weight)
    (firstBound : MassBound first a) (secondBound : MassBound second b)
    (positive : 0 < weight * a + (1 - weight) * b) :
    Contains (conditionedMixtureWeightBand weights first second) (conditionedMixtureWeight weight a b) := by
  have weighted : MassBound weights weight := ⟨unit.1, weightBound.1, weightBound.2⟩
  have other : MassBound (complementWeightBand weights) (1 - weight) := by
    constructor
    · exact sub_nonneg.mpr unit.2
    · simpa only [complementWeightBand, Rat.cast_sub, Rat.cast_one] using
        (sub_le_sub_left weightBound.2 (1 : ℝ))
    · simpa only [complementWeightBand, Rat.cast_sub, Rat.cast_one] using
        (sub_le_sub_left weightBound.1 (1 : ℝ))
  exact probability_encloses (mul_enclosed weighted firstBound) (mul_enclosed other secondBound) positive

def likelihoodDifferenceBand (first second : Band) : Band :=
  (first.1 - second.2, first.2 - second.1)

theorem likelihoodDifference_enclosed {first second : Band} {a b : ℝ}
    (ha : MassBound first a) (hb : MassBound second b) :
    Contains (likelihoodDifferenceBand first second) (a - b) := by
  constructor
  · simpa only [likelihoodDifferenceBand, Rat.cast_sub] using sub_le_sub ha.lower hb.upper
  · simpa only [likelihoodDifferenceBand, Rat.cast_sub] using sub_le_sub ha.upper hb.lower

/-- The observed likelihood ordering determines the direction of the update
for every nondegenerate two-history prior with positive total evidence. -/
theorem conditionedMixtureWeight_shift {weight a b : ℝ} (priorPositive : 0 < weight)
    (priorBelowOne : weight < 1) (evidence : 0 < weight * a + (1 - weight) * b) :
    (b < a → weight < conditionedMixtureWeight weight a b) ∧
    (a < b → conditionedMixtureWeight weight a b < weight) ∧
    (a = b → conditionedMixtureWeight weight a b = weight) := by
  have scale : 0 < weight * (1 - weight) := mul_pos priorPositive (sub_pos.mpr priorBelowOne)
  unfold conditionedMixtureWeight
  refine ⟨?_, ?_, ?_⟩
  · intro favored
    apply (lt_div_iff₀ evidence).mpr
    calc weight * (weight * a + (1 - weight) * b) =
          weight * a - (weight * (1 - weight)) * (a - b) := by ring
      _ < weight * a := sub_lt_self _ (mul_pos scale (sub_pos.mpr favored))
  · intro favored
    apply (div_lt_iff₀ evidence).mpr
    calc weight * a < weight * a + (weight * (1 - weight)) * (b - a) :=
          lt_add_of_pos_right _ (mul_pos scale (sub_pos.mpr favored))
      _ = weight * (weight * a + (1 - weight) * b) := by ring
  · intro same
    apply (div_eq_iff evidence.ne').mpr
    rw [same] <;> ring

#print axioms likelihoodDifference_enclosed
#print axioms conditionedMixtureWeight_shift

def productBand {ι : Type*} (rows : List ι) (bounds : ι → Band) : Band :=
  ((rows.map fun row => (bounds row).1).prod, (rows.map fun row => (bounds row).2).prod)

theorem product_enclosed {ι : Type*} {rows : List ι} {bounds : ι → Band} {value : ι → ℝ}
    (bounded : ∀ row ∈ rows, MassBound (bounds row) (value row)) :
    MassBound (productBand rows bounds) ((rows.map value).prod) := by
  induction rows with
  | nil => constructor <;> simp [productBand]
  | cons head tail ih =>
    have first := bounded head (by simp)
    have rest := ih (fun row member => bounded row (List.mem_cons_of_mem _ member))
    simpa [productBand,mulBand] using mul_enclosed first rest

def fittedBand {ι : Type*} (groups : List ι) (ageBounds : ι → Band) (fossil : Band) : Band :=
  mulBand (productBand groups ageBounds) fossil

theorem fitted_enclosed {ι : Type*} {groups : List ι} {ageBounds : ι → Band} {ageValues : ι → ℝ}
    {fossilBounds : Band} {fossil : ℝ}
    (ages : ∀ group ∈ groups, MassBound (ageBounds group) (ageValues group))
    (counts : MassBound fossilBounds fossil) :
    MassBound (fittedBand groups ageBounds fossilBounds) ((groups.map ageValues).prod * fossil) :=
  mul_enclosed (product_enclosed ages) counts

theorem posterior_enclosed {ι : Type*} {histories : List ι} {prior : ι → ℚ}
    {bands : ι → Band} {likelihood : ι → ℝ}
    (weights : ∀ history ∈ histories, 0 ≤ prior history)
    (fitted : ∀ history ∈ histories, MassBound (bands history) (likelihood history))
    (positive : 0 < (weightedBand histories prior bands).1) {selected : ι} (member : selected ∈ histories) :
    let part := scaleBand (prior selected) (bands selected)
    Contains (probability part (subtractEndpoints (weightedBand histories prior bands) part))
      ((prior selected : ℝ) * likelihood selected / weightedMass histories prior likelihood) :=
  selected_probability_encloses _ _ _ _ weights fitted
    ((weighted_mass_enclosed _ _ _ _ weights fitted).positive_of_lower positive) selected member

def envelope (first : Band) (rest : List Band) : Band :=
  rest.foldl (fun b c => (min b.1 c.1,max b.2 c.2)) first

theorem envelope_contains {first : Band} {rest : List Band} {b : Band} {x : ℝ}
    (member : b ∈ first :: rest) (bounded : Contains b x) :
    Contains (envelope first rest) x := by
  induction rest generalizing first b with
  | nil =>
    have eq : b = first := by simpa using member
    simpa [envelope,eq] using bounded
  | cons head tail ih =>
    let next : Band := (min first.1 head.1,max first.2 head.2)
    change Contains (envelope next tail) x
    rcases List.mem_cons.mp member with eq | remaining
    · subst b
      have low : (next.1 : ℝ) ≤ first.1 := by exact_mod_cast min_le_left first.1 head.1
      have high : (first.2 : ℝ) ≤ next.2 := by exact_mod_cast le_max_left first.2 head.2
      exact ih (first := next) (b := next) (by simp) ⟨low.trans bounded.1,bounded.2.trans high⟩
    · rcases List.mem_cons.mp remaining with eq | later
      · subst b
        have low : (next.1 : ℝ) ≤ head.1 := by exact_mod_cast min_le_right first.1 head.1
        have high : (head.2 : ℝ) ≤ next.2 := by exact_mod_cast le_max_right first.2 head.2
        exact ih (first := next) (b := next) (by simp) ⟨low.trans bounded.1,bounded.2.trans high⟩
      · exact ih (first := next) (b := b) (List.mem_cons_of_mem _ later) bounded

#print axioms ageMass_enclosed
#print axioms agePairBand_enclosed
#print axioms conditionedMixtureWeight_enclosed
#print axioms fitted_enclosed
#print axioms posterior_enclosed
#print axioms envelope_contains

end SciCert.Statistics.FiniteFittedLikelihood
