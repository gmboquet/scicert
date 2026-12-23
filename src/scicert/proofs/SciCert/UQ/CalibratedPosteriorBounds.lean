import SciCert.UQ.CalibratedPosteriorMixture
import SciCert.UQ.TriangularHistoryEnvelope

/-! Sound conditional probabilities for a finite mixture. The positive mass is the
true normalizer. Either cross-endpoint denominator in the executable ratio may vanish. -/
namespace SciCert.UQ.CalibratedPosteriorBounds

open AffinePolygonMoments (Band)
open CalibratedPosteriorMixture (probability WorldId subtractEndpoints)
open CalibratedPolygonPosterior (Masses Integrated addBand empty)

structure MassBound (band : Band) (mass : ℝ) : Prop where
  nonnegative : 0 ≤ band.1
  lower : (band.1 : ℝ) ≤ mass
  upper : mass ≤ (band.2 : ℝ)

def Contains (band : Band) (value : ℝ) : Prop :=
  (band.1 : ℝ) ≤ value ∧ value ≤ (band.2 : ℝ)

def meetBand (a b : Band) : Band := (max a.1 b.1,min a.2 b.2)

theorem MassBound.meet {l r : Band} {mass : ℝ}
    (left : MassBound l mass) (right : MassBound r mass) : MassBound (meetBand l r) mass := by
  refine ⟨left.nonnegative.trans (le_max_left _ _),?_,?_⟩
  · simpa only [meetBand,Rat.cast_max] using max_le left.lower right.lower
  · simpa only [meetBand,Rat.cast_min] using le_min left.upper right.upper

theorem MassBound.positive_of_lower {band : Band} {mass : ℝ} (h : MassBound band mass)
    (positive : 0 < band.1) : 0 < mass :=
  lt_of_lt_of_le (by exact_mod_cast positive) h.lower

theorem MassBound.zero_of_upper {band : Band} {mass : ℝ} (h : MassBound band mass)
    (zero : band.2 = 0) : mass = 0 := by
  apply le_antisymm
  · simpa [zero] using h.upper
  · exact (show (0 : ℝ) ≤ (band.1 : ℝ) by exact_mod_cast h.nonnegative).trans h.lower

/-- A zero lower cross-denominator forces complement mass zero. A zero upper
cross-denominator forces event mass zero. The positive normalizer distinguishes them. -/
theorem probability_encloses {part other : Band} {a b : ℝ}
    (ha : MassBound part a) (hb : MassBound other b) (positive : 0 < a+b) :
    Contains (probability part other) (a/(a+b)) := by
  obtain ⟨al,au⟩ := part
  obtain ⟨bl,bu⟩ := other
  obtain ⟨aln,alow,ahigh⟩ := ha
  obtain ⟨bln,blow,bhigh⟩ := hb
  change 0 ≤ al at aln
  change 0 ≤ bl at bln
  change (al:ℝ) ≤ a at alow
  change a ≤ (au:ℝ) at ahigh
  change (bl:ℝ) ≤ b at blow
  change b ≤ (bu:ℝ) at bhigh
  have al0 : (0:ℝ) ≤ al := by exact_mod_cast aln
  have bl0 : (0:ℝ) ≤ bl := by exact_mod_cast bln
  by_cases lo : al+bu=0
  · have e : (al:ℝ)+bu=0 := by exact_mod_cast lo
    have alz : al=0 := by exact_mod_cast (show (al:ℝ)=0 by linarith)
    have buz : bu=0 := by exact_mod_cast (show (bu:ℝ)=0 by linarith)
    have blz : bl=0 := by exact_mod_cast (show (bl:ℝ)=0 by linarith)
    have bz : b=0 := by linarith
    have an : a≠0 := ne_of_gt (by linarith)
    have aun : au≠0 := by exact_mod_cast (ne_of_gt (show (0:ℝ)<au by linarith))
    simp [Contains, probability, alz, buz, blz, bz, aun, an]
  · by_cases hi : au+bl=0
    · have e : (au:ℝ)+bl=0 := by exact_mod_cast hi
      have auz : au=0 := by exact_mod_cast (show (au:ℝ)=0 by linarith)
      have alz : al=0 := by exact_mod_cast (show (al:ℝ)=0 by linarith)
      have blz : bl=0 := by exact_mod_cast (show (bl:ℝ)=0 by linarith)
      have az : a=0 := by linarith
      have bun : bu≠0 := by exact_mod_cast (ne_of_gt (show (0:ℝ)<bu by linarith))
      simp [Contains, probability, auz, alz, blz, az, bun]
    · have lne : (al:ℝ)+bu≠0 := by exact_mod_cast lo
      have hne : (au:ℝ)+bl≠0 := by exact_mod_cast hi
      have lp : 0 < (al:ℝ)+bu := lt_of_le_of_ne (by linarith) (Ne.symm lne)
      have hp : 0 < (au:ℝ)+bl := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      simpa [Contains, probability, lo, hi] using
        (TriangularHistoryEnvelope.event_probability_enclosed al0 bl0 alow ahigh blow bhigh positive lp hp)

/-- Exact inputs publish the exact rational ratio, including event mass zero or complement mass zero. -/
theorem probability_point (a b : ℚ) (positive : 0 < a+b) :
    probability (a,a) (b,b) = (a/(a+b),a/(a+b)) := by
  simp [probability, positive.ne']

def weightedBand {ι : Type*} (worlds : List ι) (weight : ι → ℚ) (band : ι → Band) : Band :=
  ((worlds.map fun i => weight i * (band i).1).sum, (worlds.map fun i => weight i * (band i).2).sum)

def scaleBand (weight : ℚ) (b : Band) : Band := (weight*b.1,weight*b.2)

noncomputable def weightedMass {ι : Type*} (worlds : List ι) (weight : ι → ℚ) (mass : ι → ℝ) : ℝ :=
  (worlds.map fun i => (weight i : ℝ) * mass i).sum

theorem weightedMass_add {ι : Type*} (worlds : List ι) (weight : ι → ℚ) (a b : ι → ℝ) :
    weightedMass worlds weight (fun i => a i + b i) =
      weightedMass worlds weight a + weightedMass worlds weight b := by
  induction worlds with
  | nil => simp [weightedMass]
  | cons i rest ih =>
    simp only [weightedMass,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    linarith only [ih]

theorem weighted_mass_enclosed {ι : Type*} (worlds : List ι) (w : ι → ℚ) (band : ι → Band) (mass : ι → ℝ)
    (hw : ∀ i ∈ worlds, 0 ≤ w i) (h : ∀ i ∈ worlds, MassBound (band i) (mass i)) :
    MassBound (weightedBand worlds w band) (weightedMass worlds w mass) := by
  induction worlds with
  | nil => constructor <;> simp [weightedBand,weightedMass]
  | cons i rest ih =>
    have weight := hw i (by simp)
    have wr : (0:ℝ) ≤ w i := by exact_mod_cast weight
    have current := h i (by simp)
    have tail := ih (fun j hm => hw j (List.mem_cons_of_mem _ hm)) (fun j hm => h j (List.mem_cons_of_mem _ hm))
    constructor
    · simpa [weightedBand] using add_nonneg (mul_nonneg weight current.nonnegative) tail.nonnegative
    · simpa [weightedBand,weightedMass] using add_le_add (mul_le_mul_of_nonneg_left current.lower wr) tail.lower
    · simpa [weightedBand,weightedMass] using add_le_add (mul_le_mul_of_nonneg_left current.upper wr) tail.upper

theorem MassBound.scale {b : Band} {x : ℝ} (h : MassBound b x) {q : ℚ} (nonnegative : 0 ≤ q) :
    MassBound (scaleBand q b) ((q : ℝ)*x) := by
  have realSign : (0 : ℝ) ≤ q := by exact_mod_cast nonnegative
  exact ⟨mul_nonneg nonnegative h.nonnegative,
    by simpa only [scaleBand,Rat.cast_mul] using mul_le_mul_of_nonneg_left h.lower realSign,
    by simpa only [scaleBand,Rat.cast_mul] using mul_le_mul_of_nonneg_left h.upper realSign⟩

/-- Subtracting the weighted endpoints of a selected occurrence leaves the
band of the other occurrences, with the same likelihood and weights. -/
theorem weighted_remainder_enclosed {ι : Type*} (rows : List ι) (w : ι → ℚ) (band : ι → Band)
    (mass : ι → ℝ) (hw : ∀ r ∈ rows, 0 ≤ w r) (bounded : ∀ r ∈ rows, MassBound (band r) (mass r))
    (selected : ι) (member : selected ∈ rows) :
    MassBound (subtractEndpoints (weightedBand rows w band) (scaleBand (w selected) (band selected)))
      (weightedMass rows w mass - (w selected : ℝ)*mass selected) := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
    have tailW r (hr : r ∈ tail) := hw r (List.mem_cons_of_mem _ hr)
    have tailB r (hr : r ∈ tail) := bounded r (List.mem_cons_of_mem _ hr)
    rcases List.mem_cons.mp member with eq | later
    · subst selected
      simpa only [weightedBand,weightedMass,List.map_cons,List.sum_cons,subtractEndpoints,scaleBand,
        add_sub_cancel_left] using weighted_mass_enclosed tail w band mass tailW tailB
    · obtain ⟨tp,tl,tu⟩ := ih tailW tailB later
      obtain ⟨hp,hl,hu⟩ := (bounded head (by simp)).scale (hw head (by simp))
      constructor
      · simp only [subtractEndpoints,scaleBand,weightedBand,List.map_cons,List.sum_cons] at hp tp ⊢
        linarith only [hp,tp]
      · simp only [subtractEndpoints,scaleBand,weightedBand,weightedMass,List.map_cons,List.sum_cons,
          Rat.cast_sub,Rat.cast_add,Rat.cast_mul] at hl tl ⊢
        linarith only [hl,tl]
      · simp only [subtractEndpoints,scaleBand,weightedBand,weightedMass,List.map_cons,List.sum_cons,
          Rat.cast_sub,Rat.cast_add,Rat.cast_mul] at hu tu ⊢
        linarith only [hu,tu]

theorem selected_probability_encloses {ι : Type*} (rows : List ι) (w : ι → ℚ) (band : ι → Band)
    (mass : ι → ℝ) (hw : ∀ r ∈ rows, 0 ≤ w r) (bounded : ∀ r ∈ rows, MassBound (band r) (mass r))
    (positive : 0 < weightedMass rows w mass) (selected : ι) (member : selected ∈ rows) :
    let part := scaleBand (w selected) (band selected)
    Contains (probability part (subtractEndpoints (weightedBand rows w band) part))
      ((w selected : ℝ) * mass selected / weightedMass rows w mass) := by
  have total : (w selected : ℝ)*mass selected +
      (weightedMass rows w mass - (w selected : ℝ)*mass selected) = weightedMass rows w mass := by ring
  simpa only [total] using probability_encloses ((bounded selected member).scale (hw selected member))
    (weighted_remainder_enclosed rows w band mass hw bounded selected member)
    (by rw [total]; exact positive)

private theorem partitioned_sum {ι α : Type*} [AddCommMonoid α] (rows : List ι) (keep : ι → Bool)
    (f : ι → α) :
    (rows.map f).sum = ((rows.filter keep).map f).sum + ((rows.filter (fun x => !keep x)).map f).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    cases chosen : keep row <;>
      simp [List.filter_cons, chosen, ih, add_assoc, add_left_comm, add_comm]

/-- Group membership partitions the same mixture that supplies the
normalizer, including groups carrying zero posterior evidence. -/
theorem grouped_probability_encloses {ι : Type*} (rows : List ι) (keep : ι → Bool) (w : ι → ℚ)
    (band : ι → Band) (mass : ι → ℝ) (hw : ∀ r ∈ rows, 0 ≤ w r)
    (bounded : ∀ r ∈ rows, MassBound (band r) (mass r)) (positive : 0 < weightedMass rows w mass) :
    let part := weightedBand (rows.filter keep) w band
    Contains (probability part (subtractEndpoints (weightedBand rows w band) part))
      (weightedMass (rows.filter keep) w mass / weightedMass rows w mass) := by
  let selected := rows.filter keep
  let rest := rows.filter (fun r => !keep r)
  have among : ∀ (p : ι → Bool) {r}, r ∈ rows.filter p → r ∈ rows :=
    fun _ _ h => (List.mem_filter.mp h).1
  have total : weightedMass rows w mass = weightedMass selected w mass + weightedMass rest w mass :=
    partitioned_sum rows keep (fun r => (w r : ℝ)*mass r)
  have endpoints : weightedBand rows w band =
      addBand (weightedBand selected w band) (weightedBand rest w band) :=
    Prod.ext (partitioned_sum rows keep (fun r => w r * (band r).1))
      (partitioned_sum rows keep (fun r => w r * (band r).2))
  have other : subtractEndpoints (weightedBand rows w band) (weightedBand selected w band) =
      weightedBand rest w band := by
    rw [endpoints]
    simp [subtractEndpoints,addBand]
  dsimp only
  change Contains (probability (weightedBand selected w band)
    (subtractEndpoints (weightedBand rows w band) (weightedBand selected w band)))
    (weightedMass selected w mass / weightedMass rows w mass)
  rw [other,total]
  exact probability_encloses
    (weighted_mass_enclosed selected w band mass (fun r hr => hw r (among keep hr))
      (fun r hr => bounded r (among keep hr)))
    (weighted_mass_enclosed rest w band mass (fun r hr => hw r (among _ hr))
      (fun r hr => bounded r (among _ hr)))
    (by rwa [← total])

/-- Event and complement of each world retain the same registered weight. No
independence among uncertain endpoint errors or between numerator and normalizer is used. -/
theorem weighted_probability_encloses {ι : Type*} (worlds : List ι) (w : ι → ℚ)
    (event complement : ι → Band) (a b : ι → ℝ)
    (hw : ∀ i ∈ worlds, 0 ≤ w i) (ha : ∀ i ∈ worlds, MassBound (event i) (a i))
    (hb : ∀ i ∈ worlds, MassBound (complement i) (b i))
    (positive : 0 < weightedMass worlds w a + weightedMass worlds w b) :
    Contains (probability (weightedBand worlds w event) (weightedBand worlds w complement))
      (weightedMass worlds w a / (weightedMass worlds w a + weightedMass worlds w b)) :=
  probability_encloses (weighted_mass_enclosed worlds w event a hw ha)
    (weighted_mass_enclosed worlds w complement b hw hb) positive

def rationalMass {ι : Type*} (worlds : List ι) (weight mass : ι → ℚ) : ℚ :=
  (worlds.map fun i => weight i * mass i).sum

theorem weighted_probability_point {ι : Type*} (worlds : List ι) (w a b : ι → ℚ)
    (positive : 0 < rationalMass worlds w a + rationalMass worlds w b) :
    probability (weightedBand worlds w (fun i => (a i,a i))) (weightedBand worlds w (fun i => (b i,b i))) =
      let q := rationalMass worlds w a / (rationalMass worlds w a + rationalMass worlds w b)
      (q,q) :=
  probability_point _ _ positive

/-- Use exactly the scaling and addition of the executable scenario, including its
initial moments and prediction roster. -/
def weightedRows (rows : List (WorldId × Integrated)) (w : WorldId → ℚ) : List (WorldId × Masses) :=
  rows.map fun r => (r.1,r.2.masses.scale (w r.1))

def accumulate (rows : List (WorldId × Masses)) (seed : Masses) : Masses :=
  rows.foldl (fun acc row => acc.add row.2) seed

theorem lookup_weightedRows (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior)
    (w : WorldId → ℚ) (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1)) :
    rows.mapM (m := Option) (fun row => do
      let weight ← prior.lookup row.1
      pure (row.1, row.2.masses.scale weight)) =
      some (weightedRows rows w) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨key,r⟩ := row
    have here := lookup (key,r) (by simp)
    have tail := ih (fun j hm => lookup j (List.mem_cons_of_mem _ hm))
    rw [List.mapM_cons, tail]
    simp [weightedRows, here]

private theorem accumulate_field (rows : List (WorldId × Integrated)) (w : WorldId → ℚ) (seed : Masses)
    (field : Masses → Band)
    (add : ∀ (a b : Masses), field (a.add b) = addBand (field a) (field b))
    (scale : ∀ (r : Masses) (v : ℚ), field (r.scale v) = (v*(field r).1,v*(field r).2)) :
    field (accumulate (weightedRows rows w) seed) =
      addBand (field seed) (weightedBand rows (fun r => w r.1) (fun r => field r.2.masses)) := by
  induction rows generalizing seed with
  | nil => simp [weightedRows,accumulate,weightedBand,addBand]
  | cons row rest ih =>
    obtain ⟨key,r⟩ := row
    change field (accumulate (weightedRows rest w) (seed.add (r.masses.scale (w key)))) = _
    rw [ih, add, scale]
    simp [weightedBand,addBand,add_assoc]

theorem accumulated_event (rows : List (WorldId × Integrated)) (w : WorldId → ℚ) (withheld : List String) :
    (accumulate (weightedRows rows w) (empty withheld)).event =
      weightedBand rows (fun r => w r.1) (fun r => r.2.masses.event) := by
  simpa [empty,addBand] using
    (accumulate_field rows w (empty withheld) Masses.event (fun _ _ => rfl) (fun _ _ => rfl))

theorem accumulated_complement (rows : List (WorldId × Integrated)) (w : WorldId → ℚ) (withheld : List String) :
    (accumulate (weightedRows rows w) (empty withheld)).complement =
      weightedBand rows (fun r => w r.1) (fun r => r.2.masses.complement) := by
  simpa [empty,addBand] using
    (accumulate_field rows w (empty withheld) Masses.complement (fun _ _ => rfl) (fun _ _ => rfl))

/-- Both scenario branches publish the same prior-weighted evidence. A
successful report has a conditional exactly when its lower endpoint is positive. -/
theorem scenario_normalizer (groups withheld : List String) (order : Bool)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport}
    (run : CalibratedPosteriorMixture.scenario groups withheld order rows prior = some report) :
    report.normalizer = weightedBand rows (fun r => w r.1) (fun r => r.2.masses.evidence) ∧
      (report.conditional.isSome = true ↔ 0 < report.normalizer.1) := by
  let total := accumulate (weightedRows rows w) (empty withheld)
  have evidence : total.evidence = weightedBand rows (fun r => w r.1) (fun r => r.2.masses.evidence) := by
    simpa [total,empty,addBand] using
      (accumulate_field rows w (empty withheld) Masses.evidence (fun _ _ => rfl) (fun _ _ => rfl))
  unfold CalibratedPosteriorMixture.scenario at run
  rw [lookup_weightedRows rows prior w lookup] at run
  change (if total.evidence.1 = 0 then some ⟨total.evidence,none⟩ else _) = some report at run
  by_cases zero : total.evidence.1 = 0
  · rw [if_pos zero] at run
    cases run
    exact ⟨evidence,by simp [zero]⟩
  · rw [if_neg zero] at run
    obtain ⟨_,pass,hm⟩ := Option.bind_eq_some_iff.mp run
    change guard (0 < total.evidence.1 ∧ total.evidence.1 ≤ total.evidence.2) = some _ at pass
    have valid : 0 < total.evidence.1 ∧ total.evidence.1 ≤ total.evidence.2 := by
      by_contra failed
      simp [guard,failed] at pass
    obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨_,_,hr⟩ := Option.bind_eq_some_iff.mp hp
    cases hr
    refine ⟨evidence, ?_⟩
    simp only [Option.isSome_some, true_iff]
    exact valid.1

private theorem fold_evidence (rows : List (WorldId × Masses)) (initial : Band) :
    rows.foldl (fun acc r => addBand acc r.2.evidence) initial =
      addBand initial ((rows.map fun r => r.2.evidence.1).sum,(rows.map fun r => r.2.evidence.2).sum) := by
  induction rows generalizing initial with
  | nil => simp [addBand]
  | cons row rest ih =>
    rw [List.foldl_cons, ih]
    simp [addBand,add_assoc]

private theorem weighted_evidence (rows : List (WorldId × Integrated)) (w : WorldId → ℚ) :
    CalibratedPosteriorMixture.evidence (weightedRows rows w) =
      weightedBand rows (fun r => w r.1) (fun r => r.2.masses.evidence) := by
  unfold CalibratedPosteriorMixture.evidence
  rw [fold_evidence]
  simp [addBand,weightedBand,weightedRows,List.map_map,Function.comp_def,Masses.scale]

/-- A successful conditional retains every original world and named group.
Their probabilities use the same scaled evidence sums as the normalizer. -/
theorem scenario_alternatives (groups withheld : List String) (order : Bool)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport} {c : CalibratedPosteriorMixture.Conditional}
    (run : CalibratedPosteriorMixture.scenario groups withheld order rows prior = some report)
    (published : report.conditional = some c) :
    c.worlds = rows.map (fun r =>
        let part := scaleBand (w r.1) r.2.masses.evidence
        (r.1, probability part (subtractEndpoints report.normalizer part))) ∧
      c.groups = groups.map (fun name =>
        let part := weightedBand (rows.filter (fun r => r.1.1 == name)) (fun r => w r.1)
          (fun r => r.2.masses.evidence)
        (name, probability part (subtractEndpoints report.normalizer part))) := by
  let total := accumulate (weightedRows rows w) (empty withheld)
  unfold CalibratedPosteriorMixture.scenario at run
  rw [lookup_weightedRows rows prior w lookup] at run
  change (if total.evidence.1 = 0 then some ⟨total.evidence,none⟩ else _) = some report at run
  split at run
  · cases run
    cases published
  · obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp hp
    cases out
    cases published
    constructor
    · change (weightedRows rows w).map (fun row =>
        (row.1, probability row.2.evidence (subtractEndpoints total.evidence row.2.evidence))) =
          rows.map (fun r =>
            let part := scaleBand (w r.1) r.2.masses.evidence
            (r.1, probability part (subtractEndpoints total.evidence part)))
      rw [weightedRows, List.map_map]
      rfl
    · change groups.map (fun name =>
        let part := CalibratedPosteriorMixture.evidence ((weightedRows rows w).filter (fun r => r.1.1 == name))
        (name,probability part (subtractEndpoints total.evidence part))) = _
      apply List.map_congr_left
      intro name _
      have selected : (weightedRows rows w).filter (fun r => r.1.1 == name) =
          weightedRows (rows.filter (fun r => r.1.1 == name)) w := by
        simp only [weightedRows,List.filter_map,Function.comp_def]
      rw [selected,weighted_evidence]
      rfl

theorem accumulated_probability_encloses (rows : List (WorldId × Integrated)) (w : WorldId → ℚ)
    (withheld : List String) (a b : WorldId → ℝ)
    (hw : ∀ row ∈ rows, 0 ≤ w row.1)
    (ha : ∀ row ∈ rows, MassBound row.2.masses.event (a row.1))
    (hb : ∀ row ∈ rows, MassBound row.2.masses.complement (b row.1))
    (positive : 0 < weightedMass rows (fun r => w r.1) (fun r => a r.1) +
                    weightedMass rows (fun r => w r.1) (fun r => b r.1)) :
    let total := accumulate (weightedRows rows w) (empty withheld)
    let weighted := fun m : WorldId → ℝ => weightedMass rows (fun r => w r.1) (fun r => m r.1)
    Contains (probability total.event total.complement) (weighted a / (weighted a + weighted b)) := by
  dsimp only
  rw [accumulated_event,accumulated_complement]
  exact weighted_probability_encloses rows _ _ _ _ _ hw ha hb positive

/-- A successful conditional report publishes exactly the ratio of its accumulated,
prior-scaled event and complement masses. Other reported fields can fail separately. -/
theorem scenario_target (groups withheld : List String) (order : Bool)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport} {c : CalibratedPosteriorMixture.Conditional}
    (run : CalibratedPosteriorMixture.scenario groups withheld order rows prior = some report)
    (published : report.conditional = some c) :
    let total := accumulate (weightedRows rows w) (empty withheld)
    c.target = probability total.event total.complement := by
  let total := accumulate (weightedRows rows w) (empty withheld)
  unfold CalibratedPosteriorMixture.scenario at run
  rw [lookup_weightedRows rows prior w lookup] at run
  change (if total.evidence.1 = 0 then some ⟨total.evidence,none⟩ else _) = some report at run
  split at run
  · cases run
    cases published
  · obtain ⟨_, _, hm⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨_, _, hr⟩ := Option.bind_eq_some_iff.mp hp
    cases hr
    cases published
    rfl

private theorem weighted_singletons {ι : Type*} (worlds : List ι) (w : ι → ℚ) (band : ι → Band)
    (mass : ι → ℚ) (exactBands : ∀ i ∈ worlds, band i = (mass i,mass i)) :
    weightedBand worlds w band = (rationalMass worlds w mass,rationalMass worlds w mass) := by
  apply Prod.ext <;> simp only [weightedBand,rationalMass]
  all_goals
    apply congrArg (fun values : List ℚ => values.sum)
    apply List.map_congr_left
    intro i hi
    simp [exactBands i hi]

theorem scenario_target_point (groups withheld : List String) (order : Bool)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport} {c : CalibratedPosteriorMixture.Conditional}
    (run : CalibratedPosteriorMixture.scenario groups withheld order rows prior = some report)
    (published : report.conditional = some c) (a b : WorldId → ℚ)
    (ea : ∀ r ∈ rows, r.2.masses.event = (a r.1,a r.1))
    (eb : ∀ r ∈ rows, r.2.masses.complement = (b r.1,b r.1))
    (positive : 0 < rationalMass rows (fun r => w r.1) (fun r => a r.1) +
                    rationalMass rows (fun r => w r.1) (fun r => b r.1)) :
    let m := fun f : WorldId → ℚ => rationalMass rows (fun r => w r.1) (fun r => f r.1)
    c.target = (m a/(m a+m b),m a/(m a+m b)) := by
  rw [scenario_target groups withheld order rows prior w lookup run published,accumulated_event,accumulated_complement,
      weighted_singletons rows _ _ _ ea, weighted_singletons rows _ _ _ eb]
  exact probability_point _ _ positive

theorem scenario_target_encloses (groups withheld : List String) (order : Bool)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport} {c : CalibratedPosteriorMixture.Conditional}
    (run : CalibratedPosteriorMixture.scenario groups withheld order rows prior = some report)
    (published : report.conditional = some c) (a b : WorldId → ℝ)
    (hw : ∀ row ∈ rows, 0 ≤ w row.1)
    (ha : ∀ row ∈ rows, MassBound row.2.masses.event (a row.1))
    (hb : ∀ row ∈ rows, MassBound row.2.masses.complement (b row.1))
    (positive : 0 < weightedMass rows (fun r => w r.1) (fun r => a r.1) +
                    weightedMass rows (fun r => w r.1) (fun r => b r.1)) :
    let weighted := fun m : WorldId → ℝ => weightedMass rows (fun r => w r.1) (fun r => m r.1)
    Contains c.target (weighted a / (weighted a + weighted b)) := by
  rw [scenario_target groups withheld order rows prior w lookup run published]
  exact accumulated_probability_encloses rows w withheld a b hw ha hb positive

inductive Direction where | before | after | tie
  deriving DecidableEq

def Direction.index : Direction → Nat
  | .before => 0 | .after => 1 | .tie => 2

def Direction.part : Direction → Masses → Band
  | .before => Masses.before | .after => Masses.after | .tie => Masses.ties

/-- For a fixed order guard the same lower and upper likelihoods are used in the
event and its complement. Subtract endpoints from their matching evidence bounds. -/
def Direction.other (d : Direction) (m : Masses) : Band :=
  (m.evidence.1-(d.part m).1, m.evidence.2-(d.part m).2)

private theorem accumulated_order (d : Direction) (rows : List (WorldId × Integrated)) (w : WorldId → ℚ)
    (withheld : List String) :
    let summed := accumulate (weightedRows rows w) (empty withheld)
    d.part summed = weightedBand rows (fun r => w r.1) (fun r => d.part r.2.masses) ∧
      d.other summed = weightedBand rows (fun r => w r.1) (fun r => d.other r.2.masses) := by
  constructor
  · have h := accumulate_field rows w (empty withheld) d.part
      (fun a b => by cases d <;> rfl) (fun r v => by cases d <;> rfl)
    cases d <;> simpa [empty,Direction.part,addBand] using h
  · have h := accumulate_field rows w (empty withheld) d.other
      (fun a b => by cases d <;> apply Prod.ext <;>
        simp [Direction.other,Direction.part,Masses.add,addBand] <;> ring)
      (fun r v => by cases d <;> apply Prod.ext <;>
        simp [Direction.other,Direction.part,Masses.scale] <;> ring)
    cases d <;> simpa [empty,Direction.other,Direction.part,addBand] using h

theorem scenario_order (groups withheld : List String) (d : Direction)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport} {c : CalibratedPosteriorMixture.Conditional}
    (run : CalibratedPosteriorMixture.scenario groups withheld true rows prior = some report)
    (published : report.conditional = some c) :
    let total := accumulate (weightedRows rows w) (empty withheld)
    c.orders[d.index]? = some (probability (d.part total) (d.other total)) := by
  let total := accumulate (weightedRows rows w) (empty withheld)
  unfold CalibratedPosteriorMixture.scenario at run
  rw [lookup_weightedRows rows prior w lookup] at run
  change (if total.evidence.1 = 0 then some ⟨total.evidence,none⟩ else _) = some report at run
  split at run
  · cases run; cases published
  · obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨_,_,hr⟩ := Option.bind_eq_some_iff.mp hp
    cases hr
    cases published
    cases d <;> rfl

theorem scenario_order_encloses (groups withheld : List String) (d : Direction)
    (rows : List (WorldId × Integrated)) (prior : CalibratedPosteriorMixture.Prior) (w : WorldId → ℚ)
    (lookup : ∀ row ∈ rows, prior.lookup row.1 = some (w row.1))
    {report : CalibratedPosteriorMixture.ScenarioReport} {c : CalibratedPosteriorMixture.Conditional}
    (run : CalibratedPosteriorMixture.scenario groups withheld true rows prior = some report)
    (published : report.conditional = some c) {band : Band} (output : c.orders[d.index]? = some band)
    (a b : WorldId → ℝ) (hw : ∀ row ∈ rows, 0 ≤ w row.1)
    (ha : ∀ row ∈ rows, MassBound (d.part row.2.masses) (a row.1))
    (hb : ∀ row ∈ rows, MassBound (d.other row.2.masses) (b row.1))
    (positive : 0 < weightedMass rows (fun r => w r.1) (fun r => a r.1) +
                    weightedMass rows (fun r => w r.1) (fun r => b r.1)) :
    let weighted := fun m : WorldId → ℝ => weightedMass rows (fun r => w r.1) (fun r => m r.1)
    Contains band (weighted a / (weighted a + weighted b)) := by
  have eq := Option.some.inj (output.symm.trans (scenario_order groups withheld d rows prior w lookup run published))
  dsimp only
  rw [eq, (accumulated_order d rows w withheld).1, (accumulated_order d rows w withheld).2]
  exact weighted_probability_encloses rows _ _ _ _ _ hw ha hb positive

#print axioms probability_encloses
#print axioms probability_point
#print axioms weighted_mass_enclosed
#print axioms weighted_probability_encloses
#print axioms weighted_probability_point
#print axioms lookup_weightedRows
#print axioms scenario_normalizer
#print axioms accumulated_event
#print axioms accumulated_complement
#print axioms accumulated_probability_encloses
#print axioms scenario_target
#print axioms scenario_target_point
#print axioms scenario_target_encloses
#print axioms scenario_order
#print axioms scenario_order_encloses
end SciCert.UQ.CalibratedPosteriorBounds
