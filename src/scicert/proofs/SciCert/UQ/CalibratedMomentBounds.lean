import SciCert.UQ.CalibratedPosteriorStudyBounds

/-! Signed first moments and their conditional means under named finite mixtures. -/
namespace SciCert.UQ.CalibratedMomentBounds

open AffinePolygonMoments (Band)
open CalibratedPolygonPosterior (FirstMoment Masses Integrated hull addBand)
open CalibratedPosteriorBounds (Contains MassBound weightedMass)
open CalibratedPosteriorMixture (WorldId Prior FlatConditional ScenarioView mean)
open CalibratedPosteriorStudy (Study)

/-- A support bound uses the same evidence as the numerator. An empty
support carries zero evidence, even if the interval for the numerator is wide. -/
def ValidMoment (m : FirstMoment) (e v : ℝ) : Prop :=
  Contains m.bounds v ∧ match m.support with
  | none => e = 0 ∧ v = 0
  | some b => (b.1 : ℝ) * e ≤ v ∧ v ≤ (b.2 : ℝ) * e

theorem ValidMoment.zero : ValidMoment ⟨(0,0),none⟩ 0 0 := by
  simp [ValidMoment,Contains]

theorem ValidMoment.scale {m : FirstMoment} {e v : ℝ} (h : ValidMoment m e v) {q : ℚ} (hq : 0 ≤ q) :
    ValidMoment (m.scale q) ((q : ℝ)*e) ((q : ℝ)*v) := by
  obtain ⟨bounds,support⟩ := h
  have nonnegative : (0 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · simpa [Contains,FirstMoment.scale] using And.intro
      (mul_le_mul_of_nonneg_left bounds.1 nonnegative) (mul_le_mul_of_nonneg_left bounds.2 nonnegative)
  · by_cases zero : q = 0
    · simp [FirstMoment.scale,zero]
    · cases hs : m.support with
      | none =>
        simp only [hs] at support
        simp [FirstMoment.scale,zero,hs,support.1,support.2]
      | some b =>
        simp only [hs] at support
        simpa [FirstMoment.scale,zero,hs,mul_left_comm] using And.intro
          (mul_le_mul_of_nonneg_left support.1 nonnegative) (mul_le_mul_of_nonneg_left support.2 nonnegative)

theorem ValidMoment.add {a b : FirstMoment} {e f x y : ℝ} (ha : ValidMoment a e x)
    (hb : ValidMoment b f y) (he : 0 ≤ e) (hf : 0 ≤ f) : ValidMoment (a.add b) (e+f) (x+y) := by
  obtain ⟨ab,asup⟩ := ha
  obtain ⟨bb,bsup⟩ := hb
  constructor
  · simpa [Contains,FirstMoment.add,addBand] using And.intro (add_le_add ab.1 bb.1) (add_le_add ab.2 bb.2)
  · cases h : a.support with
    | none =>
      simp only [h] at asup
      simpa [FirstMoment.add,hull,h,asup.1,asup.2] using bsup
    | some s =>
      simp only [h] at asup
      cases k : b.support with
      | none =>
        simp only [k] at bsup
        simpa [FirstMoment.add,hull,h,k,bsup.1,bsup.2] using asup
      | some t =>
        simp only [k] at bsup
        simp only [FirstMoment.add,hull,h,k,Rat.cast_min,Rat.cast_max,mul_add]
        exact ⟨add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) he).trans asup.1)
                    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hf).trans bsup.1),
          add_le_add (asup.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he))
                    (bsup.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf))⟩

private theorem quotient_range (a l u z : ℝ) (positive : 0 < l) (lo : l ≤ z) (hi : z ≤ u) :
    min (a/l) (a/u) ≤ a/z ∧ a/z ≤ max (a/l) (a/u) := by
  have zp := positive.trans_le lo
  have up := zp.trans_le hi
  by_cases sign : 0 ≤ a
  · exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_left sign zp hi),
           (div_le_div_of_nonneg_left sign positive lo).trans (le_max_left _ _)⟩
  · have left : a/l ≤ a/z := (div_le_div_iff₀ positive zp).mpr
          (mul_le_mul_of_nonpos_left lo (le_of_not_ge sign))
    have right : a/z ≤ a/u := (div_le_div_iff₀ zp up).mpr
          (mul_le_mul_of_nonpos_left hi (le_of_not_ge sign))
    exact ⟨(min_le_left _ _).trans left,right.trans (le_max_right _ _)⟩

/-- Four rational corner quotients handle moments on either side of zero. -/
theorem mean_encloses {m : FirstMoment} {z b : Band} {e v : ℝ}
    (moment : ValidMoment m e v) (evidence : MassBound z e) (positive : 0 < z.1)
    (reported : mean z m = some b) : Contains b (v/e) := by
  have lp : (0 : ℝ) < z.1 := by exact_mod_cast positive
  have ep := lp.trans_le evidence.lower
  obtain ⟨vb,hs⟩ := moment
  cases h : m.support with
  | none => simp [mean,h] at reported
  | some s =>
    simp only [h] at hs
    unfold mean at reported
    rw [h] at reported
    cases Option.some.inj reported
    have lower := (quotient_range m.bounds.1 z.1 z.2 e lp evidence.lower evidence.upper).1
    have upper := (quotient_range m.bounds.2 z.1 z.2 e lp evidence.lower evidence.upper).2
    simp only [Contains,Rat.cast_min,Rat.cast_max,Rat.cast_div,max_le_iff,le_min_iff]
    exact ⟨⟨(le_div_iff₀ ep).mpr hs.1,(min_le_left _ _).trans
      (lower.trans (div_le_div_of_nonneg_right vb.1 ep.le))⟩,
      ⟨(div_le_iff₀ ep).mpr hs.2,((div_le_div_of_nonneg_right vb.2 ep.le).trans upper).trans
        (le_max_right _ _)⟩⟩

def worldMoment (key : Option String) (m : Masses) : Option FirstMoment :=
  match key with
  | none => some m.moment
  | some k => m.predictions.lookup k

def reportedMean (key : Option String) (c : FlatConditional) : Option Band :=
  match key with
  | none => some c.targetMean
  | some k => c.predictions.lookup k

/-- Select predictions by registered channel name, including in worlds with zero weight. -/
def blend (p : Prior) (key : Option String) : List (WorldId × Integrated) → Option FirstMoment
  | [] => some ⟨(0,0),none⟩
  | (id,row) :: rest => do
    let q ← p.lookup id
    guard (0 ≤ q)
    let m ← worldMoment key row.masses
    return (m.scale q).add (← blend p key rest)

/-- Original prior weights act on both evidence and the signed numerator. -/
theorem blended {p : Prior} {key : Option String} (rows : List (WorldId × Integrated))
    (e v : WorldId × Integrated → ℝ) {out : FirstMoment} (run : blend p key rows = some out)
    (valid : ∀ r ∈ rows, 0 ≤ e r ∧ ∀ m, worldMoment key r.2.masses = some m → ValidMoment m (e r) (v r)) :
    let w := fun r : WorldId × Integrated => (p.lookup r.1).getD 0
    0 ≤ weightedMass rows w e ∧ ValidMoment out (weightedMass rows w e) (weightedMass rows w v) := by
  dsimp only
  induction rows generalizing out with
  | nil =>
    have eq : (⟨(0,0),none⟩ : FirstMoment) = out := Option.some.inj run
    simpa [← eq,weightedMass] using And.intro (le_refl (0:ℝ)) ValidMoment.zero
  | cons row tail ih =>
    obtain ⟨id,r⟩ := row
    unfold blend at run
    obtain ⟨q,hq,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,check,run⟩ := Option.bind_eq_some_iff.mp run
    have nonnegative : 0 ≤ q := by
      by_contra bad
      simp [guard,bad] at check
    obtain ⟨m,hm,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨remaining,ht,finish⟩ := Option.bind_eq_some_iff.mp run
    cases Option.some.inj finish
    have current := valid (id,r) (by simp)
    obtain ⟨tailPos,tailValid⟩ := ih ht (fun x member => valid x (List.mem_cons_of_mem _ member))
    have currentPos := mul_nonneg (show (0:ℝ) ≤ q by exact_mod_cast nonnegative) current.1
    have combined := ((current.2 m hm).scale nonnegative).add tailValid currentPos tailPos
    simpa only [weightedMass,List.map_cons,List.sum_cons,hq,Option.getD_some] using
      And.intro (add_nonneg currentPos tailPos) combined

variable {W : Type}
open CalibratedPosteriorStudy

def meanCheck (s : Study W) (p : Prior) (z : Band) (c : FlatConditional) (key : Option String) : Bool :=
  match blend p key s.integralRows, reportedMean key c with
  | some m, some b => decide (mean z m = some b)
  | _, _ => false

def meansOK (s : Study W) : Bool :=
  match s.scenarioViews with
  | none => false
  | some views => s.priors.all fun (k,p) =>
    match views.lookup k with
    | none => false
    | some v => match v.conditional with
      | none => true
      | some c => (none :: s.withheld.map some).all (meanCheck s p v.normalizer c)

theorem named_mean_encloses (s : Study W) (checked : meansOK s = true)
    (weights : s.registeredWeightsOK = true) {name : String} {p : Prior} {views : List (String × ScenarioView)}
    {view : ScenarioView} {c : FlatConditional} {key : Option String} {band : Band}
    (selected : s.priors.lookup name = some p) (viewsEq : s.scenarioViews = some views)
    (named : views.lookup name = some view) (conditioned : view.conditional = some c)
    (registered : key ∈ none :: s.withheld.map some) (reported : reportedMean key c = some band)
    (e v : String → ℝ) (models : ∀ row ∈ s.worlds,
      MassBound (s.integral row).masses.evidence (e (s.name row)) ∧
      ∀ m, worldMoment key (s.integral row).masses = some m → ValidMoment m (e (s.name row)) (v (s.name row))) :
    0 < s.trueMass p e ∧ Contains band (s.trueMass p v / s.trueMass p e) := by
  have member : (name,p) ∈ s.priors := by
    obtain ⟨a,b,roster,_⟩ := List.lookup_eq_some_iff.mp selected
    rw [roster]
    simp
  simp only [meansOK,viewsEq] at checked
  have row := List.all_eq_true.mp checked (name,p) member
  simp only [named,conditioned] at row
  have one := List.all_eq_true.mp row key registered
  cases h : blend p key s.integralRows with
  | none => simp [meanCheck,h] at one
  | some m =>
    have eq : mean view.normalizer m = some band := of_decide_eq_true (by simpa [meanCheck,h,reported] using one)
    have ev := s.normalizer_encloses weights selected viewsEq named e (fun r hr => (models r hr).1)
    have pos := s.normalizer_positive_of_conditional weights selected viewsEq named conditioned
    refine ⟨ev.positive_of_lower pos,mean_encloses ?_ ev pos eq⟩
    apply (blended s.integralRows (fun r => e r.1.2) (fun r => v r.1.2) h ?_).2
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨bound,valid⟩ := models w hw
    exact ⟨(show (0 : ℝ) ≤ ((s.integral w).masses.evidence.1 : ℝ) by exact_mod_cast bound.nonnegative).trans bound.lower,valid⟩

#print axioms mean_encloses
#print axioms named_mean_encloses
end SciCert.UQ.CalibratedMomentBounds
