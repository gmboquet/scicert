import SciCert.UQ.CoupledGuardedResponse
import SciCert.UQ.CoupledThresholdOriginals

/-! Decode the original single-reset rule and corresponding passage request.
The original box or a certified prior projection bounds every fitted channel before the guard. -/
namespace SciCert.UQ.CoupledGuardedOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open CoupledGuardedResponse (Law Branches covered components)
open CoupledHistoryOriginals (World)
open DissipativeWindowOriginals (Window)
open AffineFeasibility (Fits)
open AffineProjection (covers Interval)

private def packet (req : Value) := do
  let fs ← object? ["format","model_digest","target_id","steps","window","guard","response"] req
  literal? "scicert-coupled-guarded-response-request/1" (← field? fs "format")
  return fs

/-- Reconstruct canonical child bytes' value, independently of member order in the parent. -/
def passageRequest (req : Value) : Option Value := do
  let f ← packet req
  let g ← object? ["direction","threshold","unit"] (← field? f "guard")
  let win ← object? ["lower","upper","time_datum","time_unit"] (← field? f "window")
  let guardRow := Value.object [("direction",← field? g "direction"),("threshold",← field? g "threshold"),
    ("unit",← field? g "unit")]
  let window := Value.object [("lower",← field? win "lower"),("time_datum",← field? win "time_datum"),
    ("time_unit",← field? win "time_unit"),("upper",← field? win "upper")]
  return .object [("format",.string "scicert-coupled-threshold-passage-request/1"),("guard",guardRow),
    ("model_digest",← field? f "model_digest"),("steps",← field? f "steps"),
    ("target_id",← field? f "target_id"),("window",window)]

def response (req : Value) (displayUnit : String) : Option Law := do
  let f ← packet req
  let r ← object? ["rate_per_second","reset_offset","reset_scale","time_unit","unit"] (← field? f "response")
  literal? displayUnit (← field? r "unit")
  literal? "s" (← field? r "time_unit")
  return ⟨← rational? 256 (← field? r "reset_scale"),← rational? 256 (← field? r "reset_offset"),
    ← rational? 256 (← field? r "rate_per_second")⟩

def readingAges {n} (w : World n) : List (String × Interval) :=
  (w.channels.map (fun c => (c.name,c.probe.age.range n w.box))).mergeSort (fun a b => a.1 ≤ b.1)

def before {n} (w : World n) (win : Window) : Bool :=
  w.channels.all (fun c => decide ((c.probe.age.range n w.box).2 ≤ win.lower))

def Pretrigger {n} (w : World n) (win : Window) : Prop :=
  ∀ z, Fits n w.prior z → ∀ c ∈ w.channels,
    ProxyCalibration.inside c.calibration.ageBand (c.probe.age.value z) ∧
      c.probe.age.value z ≤ (win.lower : ℝ)

theorem pretrigger {n} (w : World n) (win : Window) (adopted : before w win = true) : Pretrigger w win := by
  intro z hz c hc
  have age := ContinuousForwardOriginals.affine_age_bounds c.probe.age w.box z (w.in_box z hz)
  have beforeCut : (c.probe.age.range n w.box).2 ≤ win.lower :=
    of_decide_eq_true ((List.all_eq_true.mp adopted) c hc)
  exact ⟨⟨(by exact_mod_cast c.ageLo : (c.calibration.ageBand.1:ℝ) ≤ ((c.probe.age.range n w.box).1:ℝ)).trans age.1,
    age.2.trans (by exact_mod_cast c.ageHi)⟩,age.2.trans (by exact_mod_cast beforeCut)⟩

abbrev OriginalChannel {n} (w : World n) :=
  CoupledHistoryOriginals.Channel w.law w.box w.start w.h w.steps

abbrev AgeTrees := List (String × CalibratedProjection.Tree)
abbrev AgeBands := List (String × Interval)

/-- Only channels whose recorded box crosses the cutoff use a constrained
projection. Tree keys follow lexical channel order regardless of fit search order. -/
def fallbackNames {n} (w : World n) (win : Window) : List String :=
  ((w.channels.filter (fun c => decide (win.lower < (c.probe.age.range n w.box).2))).map
    CoupledHistoryOriginals.Channel.name).mergeSort (· ≤ ·)

def priorForm {n} (w : World n) (form : ContinuousForwardOriginals.Form) (tree : CalibratedProjection.Tree) :
    Option (List Interval) :=
  CalibratedProjection.check n w.prior form.base form.coefficients 0 [] tree

/-- Endpoint witnesses and dual bounds determine the full image of an
affine observable on the original nuisance prior, before conditioning on sensors. -/
theorem prior_form_exact {n} (w : World n) (form : ContinuousForwardOriginals.Form)
    (tree : CalibratedProjection.Tree) (b : Interval) (ok : priorForm w form tree = some [b]) (y : ℝ) :
    ProxyCalibration.inside b y ↔ ∃ z, Fits n w.prior z ∧ form.value z = y := by
  have range := CalibratedProjection.check_iff (n := n) (prior := w.prior) (offset := form.base)
    (coeffs := form.coefficients) (radius := 0) (channels := []) (tree := tree) ok (le_refl _) y
  constructor
  · intro h
    obtain ⟨z,⟨hz,_⟩,radius⟩ := range.mp (Or.inl h)
    have eq : y-form.value z = 0 := abs_nonpos_iff.mp (by simpa only [Rat.cast_zero] using radius)
    exact ⟨z,hz,(sub_eq_zero.mp eq).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hit := range.mpr ⟨z,⟨hz,by simp⟩,by rw [Rat.cast_zero]; change |form.value z-form.value z| ≤ (0:ℝ); simp⟩
    simpa only [AffineProjection.covers,or_false,AffineProjection.inside,ProxyCalibration.inside] using hit

def priorAge {n} (w : World n) (c : OriginalChannel w) := priorForm w c.probe.age

theorem prior_age_exact {n} (w : World n) (c : OriginalChannel w) (tree : CalibratedProjection.Tree)
    (b : Interval) (ok : priorAge w c tree = some [b]) (y : ℝ) :
    ProxyCalibration.inside b y ↔ ∃ z, Fits n w.prior z ∧ c.probe.age.value z = y :=
  prior_form_exact w c.probe.age tree b ok y

private def channelAgeOK {n} (w : World n) (win : Window) (published : AgeBands) (trees : AgeTrees)
    (c : OriginalChannel w) : Bool :=
  match published.lookup c.name with
  | none => false
  | some b =>
    let box := c.probe.age.range n w.box
    if box.2 ≤ win.lower then decide (b = box) && (trees.lookup c.name).isNone
    else match trees.lookup c.name with
      | none => false
      | some tree => decide (b.1 ≤ b.2 ∧ b.2 ≤ win.lower ∧ priorAge w c tree = some [b])

def checkedAges {n} (w : World n) (win : Window) (published : AgeBands) (trees : AgeTrees) : Bool :=
  decide (published.map Prod.fst = (readingAges w).map Prod.fst ∧ (published.map Prod.fst).Nodup ∧
    trees.map Prod.fst = fallbackNames w win) && w.channels.all (channelAgeOK w win published trees)

def AgeBounds {n} (w : World n) (win : Window) (published : AgeBands) (trees : AgeTrees) : Prop :=
  published.map Prod.fst = (readingAges w).map Prod.fst ∧ (published.map Prod.fst).Nodup ∧
  trees.map Prod.fst = fallbackNames w win ∧ ∀ c ∈ w.channels, ∃ b, published.lookup c.name = some b ∧
    b.2 ≤ win.lower ∧ (∀ z, Fits n w.prior z → ProxyCalibration.inside b (c.probe.age.value z)) ∧
    (if (c.probe.age.range n w.box).2 ≤ win.lower then b = c.probe.age.range n w.box ∧ trees.lookup c.name = none
     else ∃ tree, trees.lookup c.name = some tree ∧
       (∀ y : ℝ, ProxyCalibration.inside b y ↔ ∃ z, Fits n w.prior z ∧ c.probe.age.value z = y) ∧ b.1 ≤ b.2)

theorem checked_pretrigger {n} (w : World n) (win : Window) (published : AgeBands) (trees : AgeTrees)
    (ok : checkedAges w win published trees = true) : Pretrigger w win ∧ AgeBounds w win published trees := by
  obtain ⟨keys,channels⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨names,unique,fallback⟩ := of_decide_eq_true keys
  have sound : AgeBounds w win published trees := by
    refine ⟨names,unique,fallback,?_⟩
    intro c hc
    have accepted := List.all_eq_true.mp channels c hc
    cases pub : published.lookup c.name with
    | none => simp [channelAgeOK,pub] at accepted
    | some b =>
      refine ⟨b,by simp only [pub],?_⟩
      by_cases beforeCut : (c.probe.age.range n w.box).2 ≤ win.lower
      · obtain ⟨same,unused⟩ := (show b = c.probe.age.range n w.box ∧ (trees.lookup c.name).isNone = true from by
          simpa only [channelAgeOK,pub,if_pos beforeCut,Bool.and_eq_true,decide_eq_true_eq] using accepted)
        subst b
        rw [if_pos beforeCut]
        refine ⟨beforeCut,fun z hz => ContinuousForwardOriginals.affine_age_bounds c.probe.age w.box z (w.in_box z hz),
          rfl,?_⟩
        cases t : trees.lookup c.name with
        | none => rfl
        | some tree => simp [t] at unused
      · cases t : trees.lookup c.name with
        | none => simp [channelAgeOK,pub,beforeCut,t] at accepted
        | some tree =>
          have cert : b.1 ≤ b.2 ∧ b.2 ≤ win.lower ∧ priorAge w c tree = some [b] := by
            simpa only [channelAgeOK,pub,if_neg beforeCut,t,decide_eq_true_eq] using accepted
          have exactRange := prior_age_exact w c tree b cert.2.2
          rw [if_neg beforeCut]
          exact ⟨cert.2.1,fun z hz => (exactRange _).mpr ⟨z,hz,rfl⟩,tree,by simp only [t],exactRange,cert.1⟩
  refine ⟨?_,sound⟩
  intro z hz c hc
  obtain ⟨b,_,beforeCut,contains,_⟩ := sound.2.2.2 c hc
  have age := ContinuousForwardOriginals.affine_age_bounds c.probe.age w.box z (w.in_box z hz)
  exact ⟨⟨(by exact_mod_cast c.ageLo : (c.calibration.ageBand.1:ℝ) ≤ ((c.probe.age.range n w.box).1:ℝ)).trans age.1,
    age.2.trans (by exact_mod_cast c.ageHi)⟩,(contains z hz).2.trans (by exact_mod_cast beforeCut)⟩

theorem AgeBounds.fallback_iff {n : Nat} {w : World n} {win : Window} {published : AgeBands} {trees : AgeTrees}
    (sound : AgeBounds w win published trees) (c : OriginalChannel w) (member : c ∈ w.channels) :
    (∃ tree, trees.lookup c.name = some tree) ↔ win.lower < (c.probe.age.range n w.box).2 := by
  obtain ⟨_,_,_,_,mode⟩ := sound.2.2.2 c member
  by_cases enough : (c.probe.age.range n w.box).2 ≤ win.lower
  · rw [if_pos enough] at mode
    simp [mode.2,not_lt_of_ge enough]
  · rw [if_neg enough] at mode
    obtain ⟨t,found,_⟩ := mode
    exact ⟨fun _ => lt_of_not_ge enough,fun _ => ⟨t,found⟩⟩

/-- Both endpoints of a tightened age band have original feasible assignments.
This is a claim about the registered nuisance prior, before using the readings. -/
theorem AgeBounds.fallback_extrema {n : Nat} {w : World n} {win : Window} {published : AgeBands} {trees : AgeTrees}
    (sound : AgeBounds w win published trees) (c : OriginalChannel w) (member : c ∈ w.channels)
    (needed : win.lower < (c.probe.age.range n w.box).2) (b : Interval) (reported : published.lookup c.name = some b) :
    (∃ z, Fits n w.prior z ∧ c.probe.age.value z = (b.1:ℝ)) ∧
    (∃ z, Fits n w.prior z ∧ c.probe.age.value z = (b.2:ℝ)) := by
  obtain ⟨p,found,_,_,mode⟩ := sound.2.2.2 c member
  have same := Option.some.inj (found.symm.trans reported)
  subst p
  rw [if_neg (not_le_of_gt needed)] at mode
  obtain ⟨_,_,range,ordered⟩ := mode
  have realOrder : (b.1:ℝ) ≤ b.2 := by exact_mod_cast ordered
  exact ⟨(range _).mp ⟨le_rfl,realOrder⟩,(range _).mp ⟨realOrder,le_rfl⟩⟩

def regions (bs : List Branches) : List Interval := AffineProjection.normalize (bs.flatMap components)

private theorem covers_mem (y : ℝ) (bands : List Interval) :
    covers y bands ↔ ∃ b ∈ bands, AffineProjection.inside y b := by
  induction bands with
  | nil => simp [covers]
  | cons a rest ih =>
    simp only [covers,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨b,m,h⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr m,h⟩
    · rintro ⟨b,(rfl | m),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,m,h⟩

theorem branch_union (bs : List Branches) (b : Branches) (member : b ∈ bs) (y : ℝ)
    (hy : covered b y) : covers y (regions bs) := by
  rw [regions,AffineProjection.covers_normalize]
  obtain ⟨band,hit,value⟩ := (covers_mem y _).mp ((CoupledGuardedResponse.covered_iff b y).mp hy)
  exact (covers_mem y _).mpr ⟨band,List.mem_flatMap.mpr ⟨b,member,hit⟩,value⟩

def publishedHull (fit : String) (bs : List Branches) : Option Interval :=
  if fit = "inhabited" then DissipativeWindowProjection.displayHull 1 0 (regions bs) else none

def publishedRegions (fit : String) (bs : List Branches) : Option (List Interval) :=
  if fit = "inhabited" then some (regions bs) else none

theorem hull_encloses (bs : List Branches) (fit : String) (known : fit = "inhabited") (y : ℝ)
    (inside : covers y (regions bs)) :
    ∃ band, publishedHull fit bs = some band ∧ ProxyCalibration.inside band y := by
  obtain ⟨b,h,contains⟩ := DissipativeWindowProjection.display_encloses 1 0 (by norm_num) _ y inside
  exact ⟨b,by simpa [publishedHull,known] using h,
    by simpa [AffineProjection.inside,ProxyCalibration.inside] using contains⟩

def kind (fit : String) : String :=
  if fit = "inhabited" then "outer-enclosure" else if fit = "excluded" then "empty-world-class" else "unresolved"

/-- Information about a true terminal value carried by the named or pooled publication. -/
def Enclosed (bs : List Branches) (intervals : Option (List Interval)) (hull : Option Interval)
    (y : ℝ) : Prop :=
  covers y (regions bs) ∧ (∀ rs, intervals = some rs → covers y rs) ∧
    (∀ b, hull = some b → ProxyCalibration.inside b y)

theorem published_encloses (fit : String) (bs : List Branches) (rs : Option (List Interval))
    (hull : Option Interval) (reported : publishedRegions fit bs = rs ∧ publishedHull fit bs = hull)
    (y : ℝ) (inside : covers y (regions bs)) : Enclosed bs rs hull y := by
  refine ⟨inside, ?_, ?_⟩
  · intro bands h
    rw [← reported.1, publishedRegions] at h
    split at h
    · cases h; exact inside
    · cases h
  · intro band h
    by_cases known : fit = "inhabited"
    · obtain ⟨b,hb,member⟩ := hull_encloses bs fit known y inside
      have eq : b = band := Option.some.inj (hb.symm.trans (reported.2.trans h))
      simpa only [← eq] using member
    · rw [← reported.2] at h
      simp [publishedHull,known] at h

#print axioms prior_age_exact
#print axioms prior_form_exact
#print axioms checked_pretrigger
#print axioms AgeBounds.fallback_iff
#print axioms AgeBounds.fallback_extrema
#print axioms pretrigger
#print axioms branch_union
#print axioms hull_encloses
#print axioms published_encloses
end SciCert.UQ.CoupledGuardedOriginals
