import SciCert.UQ.AffinePolygonMoments
import SciCert.FEM.MeshPartition

/-! Exact affine implication and null-domain certificates. Candidate dual
multipliers are searched over small supports in two coordinates, and every
candidate is checked before it can justify a geometric conclusion. -/
namespace SciCert.UQ.AffineRegionBounds

open AffinePolygonMoments
open SciCert.FEM.SimplexIntegration
open Set MeasureTheory

def domain (rows : List Form) : Set (Coordinates 2) :=
  {x | ∀ f ∈ rows, 0 ≤ f.realValue x}

theorem mem_domain (rows : List Form) (x : Coordinates 2) :
    x ∈ domain rows ↔ ∀ f ∈ rows, 0 ≤ f.realValue x := Iff.rfl

theorem domain_cons (f : Form) (rows : List Form) :
    domain (f :: rows) = domain rows ∩ {x | 0 ≤ f.realValue x} := by
  ext x
  simp [domain, List.forall_mem_cons, and_comm]

theorem realValue_continuous (f : Form) : Continuous f.realValue := by
  unfold Form.realValue
  fun_prop

theorem domain_closed (rows : List Form) : IsClosed (domain rows) := by
  induction rows with
  | nil =>
    have all : domain [] = univ := by ext x; simp [domain]
    rw [all]
    exact isClosed_univ
  | cons f rest ih =>
    rw [domain_cons]
    exact ih.inter (isClosed_le continuous_const (realValue_continuous f))

theorem reverse_value (f : Form) (x : Coordinates 2) : f.reverse.realValue x = -f.realValue x := by
  simp [Form.reverse, Form.scale, Form.realValue, Rat.cast_mul]
  <;> ring

theorem shift_value (f : Form) (v : ℚ) (x : Coordinates 2) :
    (f.shift v).realValue x = f.realValue x + (v : ℝ) := by
  simp [Form.realValue,Form.shift,Rat.cast_add] <;> ring

theorem scale_value (f : Form) (v : ℚ) (x : Coordinates 2) :
    (f.scale v).realValue x = (v : ℝ) * f.realValue x := by
  simp [Form.realValue,Form.scale,Rat.cast_mul] <;> ring

def nonconstant (f : Form) : Bool := f.first != 0 || f.second != 0

private def oneWeight (p q : ℚ) (f : Form) : ℚ :=
  if f.first = 0 then q / f.second else p / f.first

private def pairWeights (p q : ℚ) (f g : Form) : ℚ × ℚ :=
  let det := f.first*g.second - f.second*g.first
  ((p*g.second-q*g.first)/det, (f.first*q-f.second*p)/det)

private def single (p q : ℚ) (accept : ℚ → Bool) (f : Form) : Bool :=
  let a := oneWeight p q f
  decide (0 ≤ a ∧ a*f.first = p ∧ a*f.second = q) && accept (a*f.base)

private def pair (p q : ℚ) (accept : ℚ → Bool) (f g : Form) : Bool :=
  let (a,b) := pairWeights p q f g
  decide (0 ≤ a ∧ 0 ≤ b ∧ a*f.first+b*g.first = p ∧ a*f.second+b*g.second = q) &&
    accept (a*f.base+b*g.base)

private def combination (rows : List Form) (p q : ℚ) (accept : ℚ → Bool) : Bool :=
  ((decide (p = 0 ∧ q = 0) && accept 0) || rows.any (single p q accept)) ||
    rows.any (fun f => rows.any (pair p q accept f))

/-- A checked nonnegative linear combination with the requested normal.
The checker relies on the final coefficient identities and signs. -/
private theorem combination_sound (rows : List Form) (p q : ℚ) (accept : ℚ → Bool)
    (good : combination rows p q accept = true) :
    ∃ c : ℚ, accept c = true ∧
      ∀ x ∈ domain rows, 0 ≤ ((⟨c,p,q⟩ : Form).realValue x) := by
  simp only [combination, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at good
  rcases good with ((⟨⟨rfl,rfl⟩,pass⟩ | ⟨f,hf,check⟩) | ⟨f,hf,g,hg,check⟩)
  · exact ⟨0, pass, fun x _ => by simp [Form.realValue]⟩
  · let a := oneWeight p q f
    change (decide (0 ≤ a ∧ a*f.first = p ∧ a*f.second = q) && accept (a*f.base)) = true at check
    obtain ⟨⟨ha,hp,hq⟩,pass⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using check
    refine ⟨a*f.base,pass,?_⟩
    intro x hx
    have nonneg : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hx' : 0 ≤ f.realValue x := (mem_domain rows x).mp hx f hf
    rw [← hp, ← hq]
    simpa only [Form.realValue, Rat.cast_mul, mul_assoc, mul_add] using mul_nonneg nonneg hx'
  · let weights := pairWeights p q f g
    let a := weights.1
    let b := weights.2
    change (decide (0 ≤ a ∧ 0 ≤ b ∧ a*f.first+b*g.first = p ∧ a*f.second+b*g.second = q) &&
      accept (a*f.base+b*g.base)) = true at check
    obtain ⟨⟨ha,hb,hp,hq⟩,pass⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using check
    refine ⟨a*f.base+b*g.base,pass,?_⟩
    intro x hx
    have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hf' : 0 ≤ f.realValue x := (mem_domain rows x).mp hx f hf
    have hg' : 0 ≤ g.realValue x := (mem_domain rows x).mp hx g hg
    have nonneg := add_nonneg (mul_nonneg ha' hf') (mul_nonneg hb' hg')
    rw [← hp, ← hq]
    convert nonneg using 1
    simp [Form.realValue, Rat.cast_add, Rat.cast_mul]
    <;> ring

def implies (rows : List Form) (f : Form) : Bool :=
  combination rows f.first f.second (fun c => decide (c ≤ f.base))

theorem implies_sound {rows : List Form} {f : Form} (h : implies rows f = true)
    {x : Coordinates 2} (hx : x ∈ domain rows) : 0 ≤ f.realValue x := by
  obtain ⟨c,hc,nonneg⟩ := combination_sound rows f.first f.second _ h
  have lower : (c : ℝ) ≤ (f.base : ℝ) := by exact_mod_cast of_decide_eq_true hc
  exact (nonneg x hx).trans (by
    simpa only [Form.realValue] using add_le_add_right
      (add_le_add_right lower ((f.first : ℝ)*x 0)) ((f.second : ℝ)*x 1))

def bounds (rows : List Form) (f : Form) (band : Band) : Bool :=
  implies rows (f.shift (-band.1)) && implies rows (f.reverse.shift band.2)

theorem bounds_sound {rows : List Form} {f : Form} {band : Band} (pass : bounds rows f band = true)
    {x : Coordinates 2} (member : x ∈ domain rows) :
    (band.1 : ℝ) ≤ f.realValue x ∧ f.realValue x ≤ (band.2 : ℝ) := by
  obtain ⟨lower,upper⟩ := Bool.and_eq_true_iff.mp pass
  have lo := implies_sound lower member
  have hi := implies_sound upper member
  simp only [shift_value,reverse_value,Rat.cast_neg] at lo hi
  exact ⟨by linarith,by linarith⟩

def infeasible (rows : List Form) : Bool :=
  rows.any fun f => combination rows (-f.first) (-f.second) (fun c => decide (f.base+c < 0))

theorem infeasible_sound {rows : List Form} (h : infeasible rows = true) : domain rows = ∅ := by
  obtain ⟨f,member,pass⟩ := List.any_eq_true.mp h
  obtain ⟨c,hc,nonneg⟩ := combination_sound rows (-f.first) (-f.second) _ pass
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  have strictly : (f.base : ℝ) + (c : ℝ) < 0 := by
    exact_mod_cast of_decide_eq_true hc
  have hf : 0 ≤ f.realValue x := (mem_domain rows x).mp hx f member
  have hc' := nonneg x hx
  simp only [Form.realValue,Rat.cast_neg,neg_mul] at hf hc'
  linarith

noncomputable def line (f : Form) : Set (Coordinates 2) := {x | f.realValue x = 0}

theorem line_null {f : Form} (h : nonconstant f = true) : (volume : Measure (Coordinates 2)) (line f) = 0 := by
  let normal := covector ![(f.first : ℝ),(f.second : ℝ)]
  have eval (x : Coordinates 2) : normal x = (f.first : ℝ)*x 0 + (f.second : ℝ)*x 1 := by
    simp [normal, covector_apply, Fin.sum_univ_two]
  have nonzero : normal ≠ 0 := by
    intro zero
    have h₀ := eval (![1,0] : Coordinates 2)
    have h₁ := eval (![0,1] : Coordinates 2)
    rw [zero] at h₀ h₁
    have hf : f.first = 0 := by
      have cast : (f.first : ℝ) = 0 := by simpa using h₀.symm
      exact_mod_cast cast
    have hg : f.second = 0 := by
      have cast : (f.second : ℝ) = 0 := by simpa using h₁.symm
      exact_mod_cast cast
    simp [nonconstant,hf,hg] at h
  have same : line f = {x | normal x = -(f.base : ℝ)} := by
    ext x
    change f.realValue x = 0 ↔ normal x = -(f.base : ℝ)
    rw [eval, Form.realValue]
    constructor <;> intro hx <;> linarith
  rw [same]
  exact covector_level_null normal nonzero _

theorem avoids_level (f : Form) (v : ℚ) (vary : nonconstant f = true) :
    ∀ᵐ x ∂(volume : Measure (Coordinates 2)), f.realValue x ≠ (v : ℝ) := by
  let shifted := f.shift (-v)
  have still : nonconstant shifted = true := by simpa [shifted,nonconstant,Form.shift] using vary
  have excluded := measure_eq_zero_iff_ae_notMem.mp (line_null still)
  filter_upwards [excluded] with x outside
  intro equal
  apply outside
  change shifted.realValue x = 0
  simp [shifted,shift_value,equal,Rat.cast_neg]

def nullDomain (rows : List Form) : Bool :=
  infeasible rows || rows.any (fun f => nonconstant f && implies rows f.reverse)

theorem nullDomain_sound {rows : List Form} (h : nullDomain rows = true) :
    (volume : Measure (Coordinates 2)) (domain rows) = 0 := by
  simp only [nullDomain, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with empty | ⟨f,member,nonconst,reverse⟩
  · rw [infeasible_sound empty, measure_empty]
  · refine measure_mono_null ?_ (line_null nonconst)
    intro x hx
    have high := implies_sound reverse hx
    rw [reverse_value] at high
    exact le_antisymm (neg_nonneg.mp high) ((mem_domain rows x).mp hx f member)

#print axioms implies_sound
#print axioms bounds_sound
#print axioms infeasible_sound
#print axioms line_null
#print axioms avoids_level
#print axioms nullDomain_sound
end SciCert.UQ.AffineRegionBounds
