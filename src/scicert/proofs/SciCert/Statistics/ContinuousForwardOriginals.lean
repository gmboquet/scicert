import SciCert.Statistics.AffineMeasurementOriginals

/-! Original-input reconstruction for continuous affine histories with a
quadratic reference correction. Age and additive calibration are affine
functions of the same real nuisance coordinates. The checker widens each
reading by a derived reduction bound and its declared structural envelope. -/
namespace SciCert.Statistics.ContinuousForwardOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffineFeasibility (Row entry)
open AffineMeasurementOriginals (Fields named label? inventory priorRows Document readFiles)
open scoped BigOperators

abbrev Projection := List Row × List ((ℚ × List ℚ) × List Row)

private def rq := rational? 256

private def interval (v : Value) : Option (ℚ × ℚ) := do
  let .array [a,b] := v | none
  let lo ← rq a
  let hi ← rq b
  guard (lo ≤ hi)
  return (lo, hi)

structure Form where
  base : ℚ
  coefficients : List ℚ
  deriving DecidableEq

def form? (axes : List String) (v : Value) : Option Form := do
  let f ← object? ["constant","coefficients"] v
  let base ← rq (← field? f "constant")
  let .object terms ← field? f "coefficients" | none
  guard (terms.all fun p => axes.contains p.1)
  let coefficients ← axes.mapM fun axis =>
    match terms.lookup axis with
    | none => some 0
    | some q => rq q
  return ⟨base, coefficients⟩

def Form.sample (n : Nat) (initial age calibration : Form) (start rate : ℚ) : Form :=
  ⟨initial.base + rate * (age.base - start) + calibration.base,
    List.ofFn fun (j : Fin n) => entry initial.coefficients j +
      rate * entry age.coefficients j + entry calibration.coefficients j⟩

def Form.range (n : Nat) (f : Form) (box : Fin n → ℚ × ℚ) : ℚ × ℚ :=
  let ends := fun (j : Fin n) => (entry f.coefficients j * (box j).1, entry f.coefficients j * (box j).2)
  (f.base + (List.ofFn fun j => min (ends j).1 (ends j).2).sum,
   f.base + (List.ofFn fun j => max (ends j).1 (ends j).2).sum)

def reductionRadius (curvature start upper : ℚ) : ℚ :=
  |curvature| * (upper - start)^2

noncomputable def Form.value {n : Nat} (f : Form) (x : Fin n → ℝ) : ℝ :=
  (f.base : ℝ) + ∑ j : Fin n, (entry f.coefficients j : ℝ) * x j

/-- Substitution into the nominal trajectory and an additive calibration uses
the same real nuisance vector in every term. -/
theorem nominal_composition {n : Nat} (initial age calibration : Form) (start rate : ℚ)
    (x : Fin n → ℝ) :
    (Form.sample n initial age calibration start rate).value x =
      initial.value x + (rate : ℝ) * (age.value x - start) + calibration.value x := by
  simp only [Form.value, Form.sample, entry, List.getElem?_ofFn, Fin.isLt, dite_true,
    Option.getD_some, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

def InBox {n : Nat} (box : Fin n → ℚ × ℚ) (x : Fin n → ℝ) : Prop :=
  ∀ j, ((box j).1 : ℝ) ≤ x j ∧ x j ≤ ((box j).2 : ℝ)

/-- The sign-aware affine age interval contains the evaluated age for all
real coordinates in the registered box, including its boundary. -/
theorem affine_age_bounds {n : Nat} (f : Form) (box : Fin n → ℚ × ℚ) (x : Fin n → ℝ)
    (hx : InBox box x) :
    ((f.range n box).1 : ℝ) ≤ f.value x ∧ f.value x ≤ ((f.range n box).2 : ℝ) := by
  have mulBounds (j : Fin n) :
      (min (entry f.coefficients j * (box j).1) (entry f.coefficients j * (box j).2) : ℝ) ≤
          (entry f.coefficients j : ℝ) * x j ∧
      (entry f.coefficients j : ℝ) * x j ≤
          (max (entry f.coefficients j * (box j).1) (entry f.coefficients j * (box j).2) : ℝ) := by
    by_cases h : 0 ≤ (entry f.coefficients j : ℝ)
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx j).1 h),
              (mul_le_mul_of_nonneg_left (hx j).2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx j).2 (le_of_not_ge h)),
              (mul_le_mul_of_nonpos_left (hx j).1 (le_of_not_ge h)).trans (le_max_left _ _)⟩
  simp only [Form.range, Form.value, Fin.sum_ofFn, Rat.cast_add, Rat.cast_sum, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨add_le_add_left (Finset.sum_le_sum fun j _ => (mulBounds j).1) _,
         add_le_add_left (Finset.sum_le_sum fun j _ => (mulBounds j).2) _⟩

/-- Removing the quadratic term gives this exact-rational uniform radius
on all admitted ages. The clock guard ensures nonnegative elapsed time. -/
theorem reduction_encloses (curvature start upper : ℚ) (age : ℝ)
    (hstart : (start : ℝ) ≤ age) (hupper : age ≤ (upper : ℝ)) :
    |(curvature : ℝ) * (age - start)^2| ≤ (reductionRadius curvature start upper : ℝ) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg (age - (start : ℝ)))]
  unfold reductionRadius
  push_cast
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hstart) (sub_le_sub_right hupper _) 2

private structure State where
  type : Measures.Ty
  support : String
  initial : Form
  rate : ℚ
  curvature : ℚ

private structure Dynamics where
  states : List (String × State)
  start : ℚ
  finish : ℚ
  datum : String

private def coefficient? (ty : Measures.Ty) (power : Int) (v : Value) : Option ℚ := do
  let f ← object? ["value","dimension"] v
  let d ← MeasureSource.dimension? (← field? f "dimension")
  guard (d.product { time := power } = ty.dimension)
  rq (← field? f "value")

private def dynamics? (axes : List String) (v : Value) : Option Dynamics := do
  let f ← object? ["format","states","supports","time_unit","time_datum","start","end",
                  "initial","rate","curvature"] v
  literal? "scicert-continuous-affine-dynamics/1" (← field? f "format")
  literal? "s" (← field? f "time_unit")
  let .string datum ← field? f "time_datum" | none
  guard (Measures.digestSyntax datum)
  let start ← rq (← field? f "start")
  let finish ← rq (← field? f "end")
  guard (start < finish)
  let .object units ← field? f "states" | none
  let names := units.map Prod.fst
  guard (1 ≤ names.length ∧ names.length ≤ 64 ∧ names.Nodup ∧ names.all named)
  let supports ← object? names (← field? f "supports")
  let initials ← object? names (← field? f "initial")
  let rates ← object? names (← field? f "rate")
  let curvatures ← object? names (← field? f "curvature")
  let states ← units.mapM fun (name, raw) => do
    let u ← MeasureSource.unit? 256 raw
    guard (u.type = Measures.Ty.difference u.type.dimension ∧ u.scale = 1 ∧ u.offset = 0)
    let support ← label? (← field? supports name)
    let initial ← form? axes (← field? initials name)
    let rate ← coefficient? u.type 1 (← field? rates name)
    let curvature ← coefficient? u.type 2 (← field? curvatures name)
    return (name, ⟨u.type, support, initial, rate, curvature⟩)
  return ⟨states, start, finish, datum⟩

private structure Channel where
  source : String
  probe : Value
  type : Measures.Ty
  age : ℚ × ℚ
  reading : ℚ × ℚ

private def channel (observed : List (String × Value)) (roster probes : Fields) (name : String) :
    Option Channel := do
  let f ← object? ["quantity","support","unit","source"] (← field? roster name)
  let quantity ← label? (← field? f "quantity")
  let support ← label? (← field? f "support")
  let chart ← MeasureSource.unit? 256 (← field? f "unit")
  let .string pin ← field? f "source" | none
  guard (Measures.digestSyntax pin)
  let probe ← field? probes name
  let pf ← object? ["state","support","time_datum","age","structural_error","calibration"] probe
  literal? support (← field? pf "support")
  let .string datum ← field? pf "time_datum" | none
  let obs ← object? ["format","channel","quantity","support","unit","time_unit","time_datum",
                    "age","value","absolute_error"] (← observed.lookup pin)
  literal? "scicert-bounded-channel-observation/4" (← field? obs "format")
  literal? name (← field? obs "channel")
  literal? quantity (← field? obs "quantity")
  literal? support (← field? obs "support")
  literal? "s" (← field? obs "time_unit")
  literal? datum (← field? obs "time_datum")
  let age ← interval (← field? obs "age")
  let u ← MeasureSource.unit? 256 (← field? obs "unit")
  guard (u.type = chart.type)
  let center ← rq (← field? obs "value")
  let error ← rq (← field? obs "absolute_error")
  guard (0 ≤ error)
  return ⟨pin, probe, chart.type, age, ((center-error)*u.scale+u.offset, (center+error)*u.scale+u.offset)⟩

structure Response where
  base : ℚ
  coefficients : List ℚ
  ageLower : ℚ
  ageUpper : ℚ
  reduction : ℚ
  structural : ℚ
  measured : Option (ℚ × ℚ × ℚ × ℚ)
  deriving DecidableEq

def Response.radius (r : Response) : ℚ := r.reduction + r.structural

/-- A single probe of the original continuous reference history. Every
affine form uses the same axis order and shares the same argument. -/
structure Profile where
  initial : Form
  age : Form
  calibration : Form
  start : ℚ
  rate : ℚ
  curvature : ℚ
  structural : ℚ

def Profile.summary {n : Nat} (p : Profile) (box : Fin n → ℚ × ℚ)
    (measured : Option (ℚ × ℚ × ℚ × ℚ)) : Response :=
  let limits := p.age.range n box
  let nominal := Form.sample n p.initial p.age p.calibration p.start p.rate
  ⟨nominal.base, nominal.coefficients, limits.1, limits.2,
   reductionRadius p.curvature p.start limits.2, p.structural, measured⟩

noncomputable def Profile.reference {n : Nat} (p : Profile) (x : Fin n → ℝ) (discrepancy : ℝ) : ℝ :=
  let elapsed := p.age.value x - p.start
  p.initial.value x + (p.rate : ℝ) * elapsed + p.calibration.value x +
    (p.curvature : ℝ) * elapsed^2 + discrepancy

/-- The exact operation used by original reconstruction encloses the reference
profile plus any structural discrepancy within its own declared budget. -/
theorem profile_reference_enclosed {n : Nat} (p : Profile) (box : Fin n → ℚ × ℚ)
    (measured : Option (ℚ × ℚ × ℚ × ℚ)) (x : Fin n → ℝ) (discrepancy : ℝ)
    (hx : InBox box x) (hclock : p.start ≤ (p.age.range n box).1)
    (hstructural : |discrepancy| ≤ (p.structural : ℝ)) :
    let summary := p.summary box measured
    |p.reference x discrepancy - Form.value ⟨summary.base, summary.coefficients⟩ x| ≤ (summary.radius : ℝ) := by
  have times := affine_age_bounds p.age box x hx
  have hstart : (p.start : ℝ) ≤ p.age.value x := by
    exact (by exact_mod_cast hclock : (p.start : ℝ) ≤ ((p.age.range n box).1 : ℝ)).trans times.1
  have herror := reduction_encloses p.curvature p.start (p.age.range n box).2 (p.age.value x) hstart times.2
  change |p.reference x discrepancy -
    (Form.sample n p.initial p.age p.calibration p.start p.rate).value x| ≤
    ((reductionRadius p.curvature p.start (p.age.range n box).2 + p.structural : ℚ) : ℝ)
  rw [nominal_composition, Rat.cast_add]
  unfold Profile.reference
  rw [show p.initial.value x + (p.rate : ℝ) * (p.age.value x - p.start) + p.calibration.value x +
      (p.curvature : ℝ) * (p.age.value x - p.start)^2 + discrepancy -
      (p.initial.value x + (p.rate : ℝ) * (p.age.value x - p.start) + p.calibration.value x) =
      (p.curvature : ℝ) * (p.age.value x - p.start)^2 + discrepancy by ring]
  exact (abs_add_le _ _).trans (add_le_add herror hstructural)

/-- Every compatible reference reading satisfies the widened pair of
inequalities at the same shared coordinates. -/
theorem reference_channel_enclosed (base shift lower upper radius reference : ℝ)
    (herror : |reference - (base + shift)| ≤ radius)
    (hreading : lower ≤ reference ∧ reference ≤ upper) :
    shift ≤ upper + radius - base ∧ -shift ≤ base - lower + radius := by
  obtain ⟨left, right⟩ := abs_le.mp herror
  exact ⟨by linarith [hreading.2], by linarith [hreading.1]⟩

/-- With radius zero the widened rows characterize an exact reference reading.
Combining this equivalence across channels retains the one shared assignment. -/
theorem exact_channel_iff (base shift lower upper reference : ℝ)
    (herror : |reference - (base + shift)| ≤ 0) :
    (shift ≤ upper - base ∧ -shift ≤ base - lower) ↔ lower ≤ reference ∧ reference ≤ upper := by
  have heq : reference = base + shift := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm herror (abs_nonneg _)))
  rw [heq]
  constructor <;> intro bounds <;> exact ⟨by linarith [bounds.1, bounds.2], by linarith [bounds.1, bounds.2]⟩

/-- The private last coordinate represents the full target error envelope.
At zero radius the target value equals the nominal affine response. -/
theorem target_remainder_exists (nominal reference radius : ℝ)
    (herror : |reference - nominal| ≤ radius) :
    ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧ nominal + radius * u = reference := by
  have hn : 0 ≤ radius := (abs_nonneg _).trans herror
  rcases eq_or_lt_of_le hn with zero | positive
  · subst radius
    have heq : reference = nominal := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm herror (abs_nonneg _)))
    exact ⟨0, by norm_num, by norm_num, by simp [heq]⟩
  · obtain ⟨left, right⟩ := abs_le.mp herror
    refine ⟨(reference - nominal) / radius, (le_div_iff₀ positive).2 ?_,
      (div_le_iff₀ positive).2 ?_, ?_⟩
    · linarith
    · linarith
    · field_simp
      ring

structure CheckedProbe {n : Nat} (box : Fin n → ℚ × ℚ) where
  profile : Profile
  finish : ℚ
  clockStart : profile.start ≤ (profile.age.range n box).1
  clockEnd : (profile.age.range n box).2 ≤ finish
  structuralNonneg : 0 ≤ profile.structural

private def applyProbe (axes : List String) (box : Fin axes.length → ℚ × ℚ) (d : Dynamics)
    (probe : Value) (expected : Measures.Ty) (isChannel : Bool) : Option (CheckedProbe box) := do
  let keys := ["state","support","time_datum","age","structural_error"]
  let p ← object? (if isChannel then "calibration" :: keys else keys) probe
  let name ← label? (← field? p "state")
  let s ← d.states.lookup name
  guard (s.type = expected)
  literal? d.datum (← field? p "time_datum")
  literal? s.support (← field? p "support")
  let age ← form? axes (← field? p "age")
  let structural ← rq (← field? p "structural_error")
  let calibration ← if isChannel then form? axes (← field? p "calibration") else pure ⟨0, []⟩
  let profile : Profile := ⟨s.initial, age, calibration, d.start, s.rate, s.curvature, structural⟩
  if h : d.start ≤ (age.range axes.length box).1 ∧ (age.range axes.length box).2 ≤ d.finish ∧ 0 ≤ structural then
    return ⟨profile, d.finish, h.1, h.2.1, h.2.2⟩
  else none

/-- Decode the common dynamics law once. Each probe supplies the unit type
of the quantity sampled at its own position on the common clock. -/
def probeReader (axes : List String) (box : Fin axes.length → ℚ × ℚ) (law : Value) :
    Option (Value → Measures.Ty → Bool → Option (CheckedProbe box)) := do
  let d ← dynamics? axes law
  return applyProbe axes box d

private def extendedCoefficients (n : Nat) (coefficients : List ℚ) (last : ℚ) : List ℚ :=
  List.ofFn (Fin.snoc (fun j : Fin n => entry coefficients j) last)

def Response.targetCoefficients (n : Nat) (r : Response) : List ℚ :=
  extendedCoefficients n r.coefficients r.radius

def Response.widenedRows (n : Nat) (r : Response) (lower upper : ℚ) : List Row :=
  let coeffs := extendedCoefficients n r.coefficients 0
  [⟨coeffs, upper + r.radius - r.base⟩, ⟨coeffs.map Neg.neg, r.base - lower + r.radius⟩]

def Satisfies {n : Nat} (x : Fin n → ℝ) (row : Row) : Prop :=
  (∑ j : Fin n, (entry row.coeffs j : ℝ) * x j) ≤ (row.bound : ℝ)

private theorem dot_extended {n : Nat} (coefficients : List ℚ) (last : ℚ) (x : Fin n → ℝ) (u : ℝ) :
    (∑ j : Fin (n+1), (entry (extendedCoefficients n coefficients last) j : ℝ) * Fin.snoc (α := fun _ => ℝ) x u j) =
    (∑ j : Fin n, (entry coefficients j : ℝ) * x j) + (last : ℝ) * u := by
  simp only [extendedCoefficients, entry, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.eta, Fin.snoc_castSucc, Fin.snoc_last]

private theorem dot_negative {n : Nat} (as : List ℚ) (x : Fin n → ℝ) :
    (∑ j : Fin n, (entry (as.map Neg.neg) j : ℝ) * x j) =
      -∑ j : Fin n, (entry as j : ℝ) * x j := by
  have atEntry (i : Nat) : entry (as.map Neg.neg) i = -entry as i := by
    simp only [entry, List.getElem?_map]
    cases as[i]? <;> simp
  simp_rw [atEntry, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- The two actual row constructors have the expected real interpretation.
The private last coordinate changes the target only. -/
theorem widened_rows_iff {n : Nat} (x : Fin n → ℝ) (u : ℝ) (r : Response) (lower upper : ℚ) :
    (∀ row ∈ r.widenedRows n lower upper, Satisfies (Fin.snoc x u) row) ↔
    (let shift := ∑ j : Fin n, (entry r.coefficients j : ℝ) * x j
     shift ≤ (upper : ℝ) + r.radius - r.base ∧ -shift ≤ (r.base : ℝ) - lower + r.radius) := by
  simp [Response.widenedRows, Satisfies, dot_negative, dot_extended]

theorem target_coefficients_value {n : Nat} (x : Fin n → ℝ) (u : ℝ) (r : Response) :
    (Form.mk r.base (r.targetCoefficients n)).value (Fin.snoc x u) =
      (Form.mk r.base r.coefficients).value x + (r.radius : ℝ) * u := by
  simp only [Form.value, Response.targetCoefficients, dot_extended]
  ring

structure MeasuredProfile where
  profile : Profile
  ageLower : ℚ
  ageUpper : ℚ
  lower : ℚ
  upper : ℚ

def MeasuredProfile.response {n : Nat} (c : MeasuredProfile) (box : Fin n → ℚ × ℚ) : Response :=
  c.profile.summary box (some (c.ageLower, c.ageUpper, c.lower, c.upper))

/-- One shared nuisance point fits all original reference readings. Its extension
witnesses every widened channel row simultaneously, and has the true target
value under the emitted target coefficients. -/
theorem joint_reference_enclosed {n : Nat} (box : Fin n → ℚ × ℚ) (x : Fin n → ℝ)
    (target : Profile) (targetDiscrepancy : ℝ) (channels : List MeasuredProfile)
    (discrepancy : MeasuredProfile → ℝ)
    (hx : InBox box x)
    (htime : target.start ≤ (target.age.range n box).1)
    (hstructural : |targetDiscrepancy| ≤ (target.structural : ℝ))
    (hchannel : ∀ c ∈ channels, c.profile.start ≤ (c.profile.age.range n box).1 ∧
      |discrepancy c| ≤ (c.profile.structural : ℝ) ∧
      (c.lower : ℝ) ≤ c.profile.reference x (discrepancy c) ∧
        c.profile.reference x (discrepancy c) ≤ (c.upper : ℝ)) :
    let r := target.summary box none
    ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧
      (Form.mk r.base (r.targetCoefficients n)).value (Fin.snoc x u) = target.reference x targetDiscrepancy ∧
      ∀ c ∈ channels, ∀ row ∈ (c.response box).widenedRows n c.lower c.upper,
        Satisfies (Fin.snoc x u) row := by
  let r := target.summary box none
  have targetError := profile_reference_enclosed target box none x targetDiscrepancy hx htime hstructural
  obtain ⟨u, hlo, hhi, hvalue⟩ := target_remainder_exists _ _ _ targetError
  refine ⟨u, hlo, hhi, (target_coefficients_value x u r).trans hvalue, ?_⟩
  intro c hc
  obtain ⟨hclock, hstructure, hreading⟩ := hchannel c hc
  have herr := profile_reference_enclosed c.profile box
    (some (c.ageLower, c.ageUpper, c.lower, c.upper)) x (discrepancy c) hx hclock hstructure
  exact (widened_rows_iff x u (c.response box) c.lower c.upper).2
    (reference_channel_enclosed _ _ _ _ _ _ herr hreading)

/-- At zero radius the emitted channel rows and the reference reading have
the same compatibility condition for any shared nuisance assignment. -/
theorem exact_widened_rows_iff {n : Nat} (box : Fin n → ℚ × ℚ) (x : Fin n → ℝ) (u : ℝ)
    (c : MeasuredProfile) (discrepancy : ℝ) (hx : InBox box x)
    (hclock : c.profile.start ≤ (c.profile.age.range n box).1)
    (hstructural : |discrepancy| ≤ (c.profile.structural : ℝ)) (zero : (c.response box).radius = 0) :
    (∀ row ∈ (c.response box).widenedRows n c.lower c.upper, Satisfies (Fin.snoc x u) row) ↔
    ((c.lower : ℝ) ≤ c.profile.reference x discrepancy ∧ c.profile.reference x discrepancy ≤ (c.upper : ℝ)) := by
  rw [widened_rows_iff]
  have herror := profile_reference_enclosed c.profile box
    (some (c.ageLower, c.ageUpper, c.lower, c.upper)) x discrepancy hx hclock hstructural
  change |c.profile.reference x discrepancy - Form.value
    ⟨(c.response box).base, (c.response box).coefficients⟩ x| ≤ ((c.response box).radius : ℝ) at herror
  simpa only [zero, Rat.cast_zero, add_zero] using
    (exact_channel_iff _ _ (c.lower : ℝ) (c.upper : ℝ) _ (by simpa only [zero, Rat.cast_zero] using herror))

structure CheckedChannel {n : Nat} (box : Fin n → ℚ × ℚ) where
  probe : CheckedProbe box
  age : ℚ × ℚ
  lower : ℚ
  upper : ℚ
  ageLower : age.1 ≤ (probe.profile.age.range n box).1
  ageUpper : (probe.profile.age.range n box).2 ≤ age.2

def CheckedChannel.measuredProfile {n} {box : Fin n → ℚ × ℚ} (c : CheckedChannel box) : MeasuredProfile :=
  ⟨c.probe.profile, c.age.1, c.age.2, c.lower, c.upper⟩

def CheckedChannel.response {n} {box : Fin n → ℚ × ℚ} (c : CheckedChannel box) : Response :=
  c.measuredProfile.response box

private def applyChannel (axes : List String) (box : Fin axes.length → ℚ × ℚ) (d : Dynamics)
    (observed : Channel) : Option (CheckedChannel box) := do
  let probe ← applyProbe axes box d observed.probe observed.type true
  let limits := probe.profile.age.range axes.length box
  if h : observed.age.1 ≤ limits.1 ∧ limits.2 ≤ observed.age.2 then
    return ⟨probe, observed.age, observed.reading.1, observed.reading.2, h.1, h.2⟩
  else none

structure Study where
  projection : Projection
  details : List (Response × List Response)
  deriving DecidableEq

private def padRow (n : Nat) (r : Row) : Row :=
  ⟨extendedCoefficients n r.coeffs 0, r.bound⟩

private def boxRow {n : Nat} (i : Fin n) (a bound : ℚ) : Row :=
  ⟨extendedCoefficients n (List.ofFn fun (j : Fin n) => if j = i then a else 0) 0, bound⟩

private def remainderRow (n : Nat) (a : ℚ) : Row :=
  ⟨extendedCoefficients n [] a, 1⟩

def priorWithRemainder {n : Nat} (box : Fin n → ℚ × ℚ) (restrictions : List Row) : List Row :=
  (List.ofFn fun j => [boxRow j 1 (box j).2, boxRow j (-1) (-(box j).1)]).flatten ++
    [remainderRow n 1, remainderRow n (-1)] ++ restrictions.map (padRow n)

private theorem padded_row_iff {n : Nat} (x : Fin n → ℝ) (u : ℝ) (r : Row) :
    Satisfies (Fin.snoc x u) (padRow n r) ↔ Satisfies x r := by
  simp [Satisfies, padRow, dot_extended]

private theorem box_row_iff {n : Nat} (x : Fin n → ℝ) (u : ℝ) (i : Fin n) (a bound : ℚ) :
    Satisfies (Fin.snoc x u) (boxRow i a bound) ↔ (a : ℝ) * x i ≤ (bound : ℝ) := by
  let coeffs := List.ofFn (fun j : Fin n => if j = i then a else 0)
  change (∑ j : Fin (n+1), (entry (extendedCoefficients n coeffs 0) j : ℝ) *
      Fin.snoc (α := fun _ => ℝ) x u j) ≤ (bound : ℝ) ↔ _
  rw [dot_extended]
  have atEntry (j : Fin n) : entry coeffs j = if j = i then a else 0 := by
    simp only [coeffs, entry, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some, Fin.eta]
  have castCoeff (j : Fin n) :
      (entry coeffs j : ℝ) * x j = if j = i then (a : ℝ) * x j else 0 := by
    rw [atEntry]
    split <;> simp
  simp only [Rat.cast_zero, zero_mul, add_zero, castCoeff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem remainder_row_iff {n : Nat} (x : Fin n → ℝ) (u : ℝ) (a : ℚ) :
    Satisfies (Fin.snoc x u) (remainderRow n a) ↔ (a : ℝ) * u ≤ 1 := by
  change (∑ j : Fin (n+1), (entry (extendedCoefficients n [] a) j : ℝ) *
    Fin.snoc (α := fun _ => ℝ) x u j) ≤ ((1 : ℚ) : ℝ) ↔ _
  rw [dot_extended]
  simp [entry]

private theorem satisfies_prior_iff {n : Nat} (box : Fin n → ℚ × ℚ) (restrictions : List Row)
    (x : Fin n → ℝ) (u : ℝ) :
    (∀ row ∈ priorWithRemainder box restrictions, Satisfies (Fin.snoc x u) row) ↔
    InBox box x ∧ -1 ≤ u ∧ u ≤ 1 ∧ (∀ row ∈ restrictions, Satisfies x row) := by
  have boxEffect : (∀ row ∈ (List.ofFn fun j =>
      [boxRow j 1 (box j).2, boxRow j (-1) (-(box j).1)]).flatten, Satisfies (Fin.snoc x u) row) ↔
      InBox box x := by
    rw [List.forall_mem_flatten, List.forall_mem_ofFn_iff]
    simp [box_row_iff, InBox, and_comm]
  simp only [priorWithRemainder, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, List.forall_mem_map, padded_row_iff, remainder_row_iff,
    Rat.cast_one, Rat.cast_neg, one_mul, neg_mul, boxEffect]
  grind

private theorem fits_rows_iff (n : Nat) (rows : List Row) (x : Fin n → ℝ) :
    AffineFeasibility.Fits n rows x ↔ ∀ row ∈ rows, Satisfies x row := by
  constructor
  · intro h row hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

structure CheckedWorld {n : Nat} (box : Fin n → ℚ × ℚ) where
  target : CheckedProbe box
  channels : List (CheckedChannel box)

abbrev ProjectedWorld := (ℚ × List ℚ) × List Row

def CheckedWorld.details {n} {box : Fin n → ℚ × ℚ} (w : CheckedWorld box) :
    Response × List Response :=
  (w.target.profile.summary box none, w.channels.map CheckedChannel.response)

def CheckedWorld.channelRows {n} {box : Fin n → ℚ × ℚ} (w : CheckedWorld box) : List Row :=
  w.channels.flatMap fun c => c.response.widenedRows n c.lower c.upper

def CheckedWorld.projection {n} {box : Fin n → ℚ × ℚ}
    (w : CheckedWorld box) (priorRows : List Row) : ProjectedWorld :=
  let r := w.details.1
  ((r.base, r.targetCoefficients n), priorRows ++ w.channelRows)

structure CheckedStudy (n : Nat) where
  box : Fin n → ℚ × ℚ
  restrictions : List Row
  worlds : List (CheckedWorld box)

def CheckedStudy.prior {n} (s : CheckedStudy n) : List Row :=
  priorWithRemainder s.box s.restrictions

def CheckedStudy.summary {n} (s : CheckedStudy n) : Study :=
  ⟨(s.prior, s.worlds.map (fun w => w.projection s.prior)), s.worlds.map CheckedWorld.details⟩

def exactWorld (w : Response × List Response) : Bool :=
  w.1.radius == 0 && w.2.all (fun c => c.radius == 0)

def CheckedStudy.allExact {n} (s : CheckedStudy n) : Bool :=
  s.summary.details.all exactWorld

/-- Every registered schedule keeps the evaluated age on the original clock
throughout the common box. -/
theorem CheckedProbe.age_in_clock {n} {box : Fin n → ℚ × ℚ} (p : CheckedProbe box)
    (x : Fin n → ℝ) (hx : InBox box x) :
    (p.profile.start : ℝ) ≤ p.profile.age.value x ∧ p.profile.age.value x ≤ (p.finish : ℝ) := by
  have limits := affine_age_bounds p.profile.age box x hx
  exact ⟨(by exact_mod_cast p.clockStart : (p.profile.start : ℝ) ≤
    ((p.profile.age.range n box).1 : ℝ)).trans limits.1,
    limits.2.trans (by exact_mod_cast p.clockEnd)⟩

/-- The observed age interval is verified against the same original schedule. -/
theorem CheckedChannel.age_in_observation {n} {box : Fin n → ℚ × ℚ} (c : CheckedChannel box)
    (x : Fin n → ℝ) (hx : InBox box x) :
    (c.age.1 : ℝ) ≤ c.probe.profile.age.value x ∧ c.probe.profile.age.value x ≤ (c.age.2 : ℝ) := by
  have limits := affine_age_bounds c.probe.profile.age box x hx
  exact ⟨(by exact_mod_cast c.ageLower : (c.age.1 : ℝ) ≤
    ((c.probe.profile.age.range n box).1 : ℝ)).trans limits.1,
    limits.2.trans (by exact_mod_cast c.ageUpper)⟩

/-- A compatible reference reading admits a discrepancy in its declared
structural envelope and lies inside the original measurement bounds. -/
def CheckedChannel.compatible {n} {box : Fin n → ℚ × ℚ} (c : CheckedChannel box)
    (x : Fin n → ℝ) : Prop :=
  ∃ d : ℝ, |d| ≤ (c.probe.profile.structural : ℝ) ∧
    (c.lower : ℝ) ≤ c.probe.profile.reference x d ∧ c.probe.profile.reference x d ≤ (c.upper : ℝ)

def CheckedWorld.referenceAttains {n} {box : Fin n → ℚ × ℚ}
    (w : CheckedWorld box) (restrictions : List Row) (prior : Bool) (y : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, InBox box x ∧ (∀ row ∈ restrictions, Satisfies x row) ∧
    (if prior then True else ∀ c ∈ w.channels, c.compatible x) ∧
    ∃ d : ℝ, |d| ≤ (w.target.profile.structural : ℝ) ∧ w.target.profile.reference x d = y

def worldAttains {n : Nat} (y : ℝ) (w : ProjectedWorld) : Prop :=
  ∃ x, AffineFeasibility.Fits n w.2 x ∧ (Form.mk w.1.1 w.1.2).value x = y

def attained {n : Nat} (y : ℝ) : List ProjectedWorld → Prop
  | [] => False
  | w :: ws => worldAttains (n := n) y w ∨ attained (n := n) y ws

def projectedPossible {n : Nat} : Bool → ℝ → Option Projection → Prop
  | _, _, none => False
  | false, y, some (_,ws) => attained (n := n+1) y ws
  | true, y, some (rs,ws) => attained (n := n+1) y (ws.map (fun w => (w.1,rs)))

def referencePossible {n : Nat} (prior : Bool) (y : ℝ) : Option (CheckedStudy n) → Prop
  | none => False
  | some s => ∃ w ∈ s.worlds, w.referenceAttains s.restrictions prior y

private def CheckedWorld.rowsFor {n} {box : Fin n → ℚ × ℚ} (w : CheckedWorld box)
    (restrictions : List Row) (prior : Bool) : List Row :=
  priorWithRemainder box restrictions ++ (if prior then [] else w.channelRows)

private theorem CheckedWorld.fits_rowsFor {n} {box : Fin n → ℚ × ℚ} (w : CheckedWorld box)
    (restrictions : List Row) (prior : Bool) (x : Fin n → ℝ) (u : ℝ) :
    AffineFeasibility.Fits (n+1) (w.rowsFor restrictions prior) (Fin.snoc x u) ↔
      InBox box x ∧ -1 ≤ u ∧ u ≤ 1 ∧ (∀ row ∈ restrictions, Satisfies x row) ∧
       (if prior then True else ∀ c ∈ w.channels, ∀ r ∈ c.response.widenedRows n c.lower c.upper,
          Satisfies (Fin.snoc x u) r) := by
  rw [fits_rows_iff]
  cases prior
  · simp only [CheckedWorld.rowsFor, Bool.false_eq_true, if_false, List.forall_mem_append, satisfies_prior_iff]
    simp only [CheckedWorld.channelRows, List.forall_mem_flatMap]
    tauto
  · simp [CheckedWorld.rowsFor, satisfies_prior_iff]

private theorem CheckedWorld.reference_enclosed {n} {box : Fin n → ℚ × ℚ}
    (w : CheckedWorld box) (restrictions : List Row) (prior : Bool) (y : ℝ) :
    w.referenceAttains restrictions prior y →
      worldAttains (n := n+1) y ((w.details.1.base, w.details.1.targetCoefficients n), w.rowsFor restrictions prior) := by
  rintro ⟨x, hx, hrestrictions, hchannels, d, hd, value⟩
  have herror := profile_reference_enclosed w.target.profile box none x d hx w.target.clockStart hd
  obtain ⟨u, ulo, uhi, uvalue⟩ := target_remainder_exists _ _ _ herror
  refine ⟨Fin.snoc x u, (w.fits_rowsFor restrictions prior x u).2 ⟨hx, ulo, uhi, hrestrictions, ?_⟩, ?_⟩
  · cases prior
    · intro c hc
      obtain ⟨e, he, reading⟩ := hchannels c hc
      have error := profile_reference_enclosed c.probe.profile box
        (some (c.age.1, c.age.2, c.lower, c.upper)) x e hx c.probe.clockStart he
      exact (widened_rows_iff x u c.response c.lower c.upper).2
        (reference_channel_enclosed _ _ _ _ _ _ error reading)
    · trivial
  · exact (target_coefficients_value x u w.details.1).trans (uvalue.trans value)

private theorem CheckedWorld.exact_reference {n} {box : Fin n → ℚ × ℚ}
    (w : CheckedWorld box) (restrictions : List Row) (prior : Bool) (y : ℝ) (hExact : exactWorld w.details = true) :
    worldAttains (n := n+1) y ((w.details.1.base, w.details.1.targetCoefficients n), w.rowsFor restrictions prior) →
      w.referenceAttains restrictions prior y := by
  rintro ⟨z, hrows, hvalue⟩
  let x := Fin.init z
  let u := z (Fin.last n)
  change AffineFeasibility.Fits (n+1) (w.rowsFor restrictions prior) z at hrows
  have hz : Fin.snoc (α := fun _ => ℝ) x u = z := Fin.snoc_init_self z
  rw [← hz] at hrows hvalue
  obtain ⟨hx, _, _, hrestrictions, hchannels⟩ := (w.fits_rowsFor restrictions prior x u).1 hrows
  simp only [exactWorld, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hExact
  have targetZero : w.details.1.radius = 0 := hExact.1
  have channelZero (c : CheckedChannel box) (hc : c ∈ w.channels) : c.response.radius = 0 :=
    hExact.2 c.response (List.mem_map.mpr ⟨c, hc, rfl⟩)
  refine ⟨x, hx, hrestrictions, ?_, 0, ?_, ?_⟩
  · cases prior
    · intro c hc
      have nonneg : |(0 : ℝ)| ≤ (c.probe.profile.structural : ℝ) := by
        rw [abs_zero]
        exact_mod_cast c.probe.structuralNonneg
      exact ⟨0, nonneg, (exact_widened_rows_iff box x u c.measuredProfile 0 hx c.probe.clockStart
        nonneg (channelZero c hc)).mp (hchannels c hc)⟩
    · trivial
  · rw [abs_zero]
    exact_mod_cast w.target.structuralNonneg
  · have nonneg : |(0 : ℝ)| ≤ (w.target.profile.structural : ℝ) := by
      rw [abs_zero]
      exact_mod_cast w.target.structuralNonneg
    have err := profile_reference_enclosed w.target.profile box none x 0 hx w.target.clockStart nonneg
    change |w.target.profile.reference x 0 - (Form.mk w.details.1.base w.details.1.coefficients).value x| ≤
      (w.details.1.radius : ℝ) at err
    have same := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (by simpa only [targetZero, Rat.cast_zero] using err) (abs_nonneg _)))
    change (Form.mk w.details.1.base (w.details.1.targetCoefficients n)).value (Fin.snoc x u) = y at hvalue
    rw [target_coefficients_value, targetZero, Rat.cast_zero, zero_mul, add_zero] at hvalue
    exact same.trans hvalue

theorem attained_iff {n : Nat} (y : ℝ) (ws : List ProjectedWorld) :
    attained (n := n) y ws ↔ ∃ w ∈ ws, worldAttains (n := n) y w := by
  induction ws with
  | nil => simp [attained]
  | cons w ws ih => simp [attained, ih]

private theorem projected_study_iff {n : Nat} (s : CheckedStudy n) (prior : Bool) (y : ℝ) :
    projectedPossible (n := n) prior y (some s.summary.projection) ↔
    ∃ w ∈ s.worlds, worldAttains (n := n+1) y
      ((w.details.1.base, w.details.1.targetCoefficients n), w.rowsFor s.restrictions prior) := by
  cases prior <;> simp [projectedPossible, attained_iff, CheckedStudy.summary, CheckedStudy.prior,
      CheckedWorld.projection, CheckedWorld.rowsFor, List.map_map, Function.comp_def]

/-- Every attainable target of the reconstructed original continuous study is
in the projected relaxation, both before and after fitting the observations. -/
theorem reference_possible_enclosed {n : Nat} (decoded : Option (CheckedStudy n)) (prior : Bool) (y : ℝ) :
    referencePossible prior y decoded →
      projectedPossible (n := n) prior y (decoded.map (fun s => s.summary.projection)) := by
  cases decoded with
  | none => simp [referencePossible]
  | some s =>
    rintro ⟨w, member, attainable⟩
    exact (projected_study_iff s prior y).2 ⟨w, member, w.reference_enclosed s.restrictions prior y attainable⟩

/-- At zero response radii every projected target is attained by the original
continuous study, keeping the same nuisance assignment across all channels. -/
theorem exact_reference_possible_iff {n : Nat} (decoded : Option (CheckedStudy n)) (prior : Bool) (y : ℝ)
    (hExact : decoded.map CheckedStudy.allExact = some true) :
    referencePossible prior y decoded ↔
      projectedPossible (n := n) prior y (decoded.map (fun s => s.summary.projection)) := by
  refine ⟨reference_possible_enclosed decoded prior y, ?_⟩
  cases decoded with
  | none => simp [referencePossible, projectedPossible]
  | some s =>
    intro projected
    obtain ⟨w, member, attained⟩ := (projected_study_iff s prior y).1 projected
    have hAll : s.allExact = true := Option.some.inj hExact
    have hex : exactWorld w.details = true := List.all_eq_true.mp hAll _
      (List.mem_map.mpr ⟨w, member, rfl⟩)
    exact ⟨w, member, w.exact_reference s.restrictions prior y hex attained⟩

def reconstructStudy (ref : Value) (observed simulated : List (String × Value)) (request : Value)
    (modelDigest target : String) (axes priorNames channelNames worldNames : List String) :
    Option (CheckedStudy axes.length) := do
  let r ← object? ["format","model_digest","target_id"] request
  literal? "scicert-joint-identification-request/1" (← field? r "format")
  guard (Measures.digestSyntax modelDigest && named target)
  literal? modelDigest (← field? r "model_digest")
  literal? target (← field? r "target_id")
  let m ← object? ["format","model_id","target_id","target_coordinate","nuisance_bounds",
                   "nuisance_constraints","channels","worlds","probes"] ref
  literal? "scicert-finite-world-measurement-model/4" (← field? m "format")
  let _ ← label? (← field? m "model_id")
  literal? target (← field? m "target_id")
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? m "target_coordinate")
  let _ ← label? (← field? coord "canonical_meaning")
  let _ ← label? (← field? coord "display_unit")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  guard (!axes.contains "~target-remainder")
  let bounds ← inventory (← field? m "nuisance_bounds") axes 1
  let intervals ← axes.mapM fun axis => do interval (← field? bounds axis)
  let box : Fin axes.length → ℚ × ℚ := fun j => intervals[j.val]?.getD (0,0)
  let constraints ← inventory (← field? m "nuisance_constraints") priorNames 0
  let prior ← priorRows axes priorNames bounds constraints
  let restrictions := prior.drop (2 * axes.length)
  let roster ← inventory (← field? m "channels") channelNames 1
  let p ← object? ["target","channels"] (← field? m "probes")
  let ps ← object? channelNames (← field? p "channels")
  let observations ← channelNames.mapM (channel observed roster ps)
  let obsPins := observations.map Channel.source
  guard (obsPins.Nodup ∧ (observed.map Prod.fst).Perm obsPins)
  let targetProbe ← field? p "target"
  let worlds ← inventory (← field? m "worlds") worldNames 2
  let pins ← worldNames.mapM fun name => do
    let doc ← object? ["dynamics"] (← field? worlds name)
    let .string d ← field? doc "dynamics" | none
    guard (Measures.digestSyntax d && !obsPins.contains d)
    return d
  let available := simulated.map Prod.fst
  guard (available.Nodup ∧ available.all pins.contains)
  let projections ← simulated.mapM fun (pin, raw) => do
    let d ← dynamics? axes raw
    let target ← applyProbe axes box d targetProbe chart.type false
    let channels ← observations.mapM (applyChannel axes box d)
    let world : CheckedWorld box := ⟨target, channels⟩
    return (pin, world)
  let results ← pins.mapM (fun pin => projections.lookup pin)
  return ⟨box, restrictions, results⟩

def reconstructValues (ref : Value) (observed simulated : List (String × Value)) (request : Value)
    (modelDigest target : String) (axes priorNames channelNames worldNames : List String) :
    Option Study :=
  (reconstructStudy ref observed simulated request modelDigest target axes priorNames channelNames worldNames).map
    CheckedStudy.summary

def reconstructProjection (ref : Value) (observed simulated : List (String × Value)) (request : Value)
    (modelDigest target : String) (axes priorNames channelNames worldNames : List String) :
    Option Projection :=
  (reconstructValues ref observed simulated request modelDigest target axes priorNames channelNames worldNames).map
    Study.projection

private def read (raw : List UInt8) : Option Value := decodeBytes some raw {}

def reconstruct (model : List UInt8) (observed simulated : List (String × List UInt8)) (request : List UInt8)
    (modelDigest target : String) (axes priorNames channelNames worldNames : List String) : Option Study := do
  reconstructValues (← read model) (← readFiles observed) (← readFiles simulated) (← read request)
    modelDigest target axes priorNames channelNames worldNames

private theorem read_sound {raw v} (h : read raw = some v) : Document raw v := by
  obtain ⟨parsed, doc, adm, same⟩ := decodeBytes_sound h
  cases same
  exact ⟨doc,adm⟩

theorem reconstruct_sound {model observed simulated request pin target axes constraints channels worlds result}
    (h : reconstruct model observed simulated request pin target axes constraints channels worlds = some result) :
    ∃ m os ss r, Document model m ∧ Document request r ∧
      List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => f.1 = v.1 ∧ Document f.2 v.2)
        observed os ∧
      List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => f.1 = v.1 ∧ Document f.2 v.2)
        simulated ss ∧
      reconstructValues m os ss r pin target axes constraints channels worlds = some result := by
  cases hm : read model <;> simp [reconstruct, hm] at h
  rename_i m
  cases ho : readFiles observed <;> simp [ho] at h
  rename_i os
  cases hs : readFiles simulated <;> simp [hs] at h
  rename_i ss
  cases hr : read request <;> simp [hr] at h
  rename_i r
  exact ⟨m, os, ss, r, read_sound hm, read_sound hr,
    AffineMeasurementOriginals.readFiles_sound ho, AffineMeasurementOriginals.readFiles_sound hs, h⟩

#print axioms reconstruct_sound
#print axioms reference_possible_enclosed
#print axioms exact_reference_possible_iff
#print axioms CheckedProbe.age_in_clock
#print axioms CheckedChannel.age_in_observation
#print axioms nominal_composition
#print axioms affine_age_bounds
#print axioms reduction_encloses
#print axioms profile_reference_enclosed
#print axioms reference_channel_enclosed
#print axioms exact_channel_iff
#print axioms target_remainder_exists
#print axioms joint_reference_enclosed
#print axioms exact_widened_rows_iff
end SciCert.Statistics.ContinuousForwardOriginals
