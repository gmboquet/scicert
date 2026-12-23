import Mathlib.Tactic

namespace SciCert.CoupledJoint

-- A uniform byte selects gradual in 198 cases and pulsed in 58.
set_option maxRecDepth 4096 in
theorem byte_counts :
    ((List.range 256).filter (fun i => i % 128 < 99)).length = 198 ∧
    ((List.range 256).filter (fun i => 99 ≤ i % 128)).length = 58 := by decide

-- Product expectation on independent rows, after marginalizing the two
-- independent physical parameter words. g and p are the two history counts.
def expect (f : ℕ → ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, g, p => f g p
  | n+1, g, p => (99 * expect f n (g+1) p + 29 * expect f n g (p+1)) / 128

private theorem splitByte (l : List ℕ) (u v : ℚ) :
    (l.map (fun i => if i%128 < 99 then u else v)).sum =
      ((l.filter (fun i => i%128 < 99)).length : ℚ)*u +
      ((l.filter (fun i => 99 ≤ i%128)).length : ℚ)*v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i%128 < 99
    · simp [h, Nat.not_le.mpr h, ih]; ring
    · simp [h, Nat.le_of_not_gt h, ih]; ring

-- This equality unrolls each independent row as a uniform product of bytes.
theorem byte_expect (f : ℕ → ℕ → ℚ) (n g p : ℕ) :
    expect f (n+1) g p =
      ((List.range 256).map (fun i => if i%128 < 99
        then expect f n (g+1) p else expect f n g (p+1))).sum / 256 := by
  rw [splitByte, byte_counts.1, byte_counts.2]
  simp only [expect]
  push_cast
  ring

private theorem monoTerminal (f h : ℕ → ℕ → ℚ) (n g p : ℕ)
    (bound : ∀ x y, x+y = g+p+n → f x y ≤ h x y) :
    expect f n g p ≤ expect h n g p := by
  induction n generalizing g p with
  | zero => exact bound g p (by omega)
  | succ n ih =>
    have a := ih (g+1) p (fun x y eq => bound x y (by omega))
    have b := ih g (p+1) (fun x y eq => bound x y (by omega))
    simp only [expect]
    linarith

private theorem tilt (n g p : ℕ) (a b A B : ℚ) :
    expect (fun x y => A*a^x + B*b^y) n g p =
      A*a^g*((99*a+29)/128)^n + B*b^p*((99+29*b)/128)^n := by
  induction n generalizing g p with
  | zero => simp [expect]
  | succ n ih => simp only [expect, ih, pow_succ]; ring

def mix (weight gradual pulsed : ℝ) := weight*gradual + (1-weight)*pulsed

def covers (center truth : ℝ) : Prop :=
  max 0 (center-1/10) ≤ truth ∧ truth ≤ min 1 (center+1/10)

-- The two physical discretization errors and the history threshold bias
-- are deterministic. Each is included before clipping the interval.
private theorem coversOn (g p : ℕ) (total : g+p=256) (hg : g<222) (hp : p<82)
    (θ a b u v : ℝ) (posterior : |θ-99/128| ≤ 1/200)
    (span : |a-b| ≤ 1) (errA : |a-u| ≤ 1/400) (errB : |b-v| ≤ 1/400)
    (unit : 0 ≤ mix θ u v ∧ mix θ u v ≤ 1) :
    covers (mix (g/256) a b) (mix θ u v) := by
  have lower : 175 ≤ g := by omega
  have upper : g ≤ 221 := by omega
  have gl : (175:ℝ) ≤ g := by exact_mod_cast lower
  have gu : (g:ℝ) ≤ 221 := by exact_mod_cast upper
  obtain ⟨θl, θu⟩ := abs_le.mp posterior
  have w : |(g:ℝ)/256-θ| ≤ 23/256+1/200 := abs_le.mpr ⟨by linarith, by linarith⟩
  have za : 0 ≤ θ := by linarith
  have zb : 0 ≤ 1-θ := by linarith
  have e₁ := mul_le_mul w span (abs_nonneg (a-b)) (by norm_num)
  have e₂ := mul_le_mul_of_nonneg_left errA za
  have e₃ := mul_le_mul_of_nonneg_left errB zb
  have eq : mix (g/256) a b - mix θ u v =
      ((g:ℝ)/256-θ)*(a-b) + θ*(a-u) + (1-θ)*(b-v) := by unfold mix; ring
  have error : |mix (g/256) a b - mix θ u v| ≤ 1/10 := by
    rw [eq]
    calc
      _ ≤ (|((g:ℝ)/256-θ)*(a-b)| + |θ*(a-u)|) + |(1-θ)*(b-v)| :=
        (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
      _ ≤ _ := by simp only [abs_mul, abs_of_nonneg za, abs_of_nonneg zb]; linarith
  obtain ⟨el, eu⟩ := abs_le.mp error
  exact ⟨max_le unit.1 (by linarith), le_min unit.2 (by linarith)⟩

noncomputable def miss (success : ℕ → Prop) (g _p : ℕ) : ℚ := by
  classical exact if success g then 0 else 1

-- One terminal failure, including failure of any number of dependent outputs,
-- is dominated by the two explicit exponential moments.
theorem shared_failure (success : ℕ → Prop)
    (good : ∀ g p : ℕ, g+p=256 → g<222 → p<82 → success g) :
    expect (miss success) 256 0 0 ≤ 1/80 := by
  classical
  let a : ℚ := 2
  let b : ℚ := 8/5
  let A := 1/a^222
  let B := 1/b^82
  have ha : 1 ≤ a := by norm_num [a]
  have hb : 1 ≤ b := by norm_num [b]
  have posA : 0 < A := by dsimp [A,a]; positivity
  have posB : 0 < B := by dsimp [B,b]; positivity
  have dom : expect (miss success) 256 0 0 ≤ expect (fun x y => A*a^x+B*b^y) 256 0 0 := by
    apply monoTerminal
    intro x y total
    have pa : 0 ≤ A*a^x := mul_nonneg posA.le (pow_nonneg (by linarith) _)
    have pb : 0 ≤ B*b^y := mul_nonneg posB.le (pow_nonneg (by linarith) _)
    by_cases ok : success x
    · simp [miss, ok]; linarith
    · simp only [miss, if_neg ok]
      by_cases hx : 222 ≤ x
      · have h := pow_le_pow_right₀ ha hx
        have one : A*a^222=1 := by dsimp [A]; field_simp [show a ≠ 0 by linarith]
        linarith [mul_le_mul_of_nonneg_left h posA.le]
      · have hy : 82 ≤ y := by by_contra! h; exact ok (good x y (by omega) (by omega) h)
        have h := pow_le_pow_right₀ hb hy
        have one : B*b^82=1 := by dsimp [B]; field_simp [show b ≠ 0 by linarith]
        linarith [mul_le_mul_of_nonneg_left h posB.le]
  apply dom.trans
  rw [tilt]
  norm_num [a,b,A,B]

-- The reported event is membership of every ideal mean in its reported band.
theorem simultaneous (θ : ℝ) (a b u v : Fin 4 → ℝ)
    (posterior : |θ-99/128| ≤ 1/200)
    (span : ∀ i, |a i-b i| ≤ 1)
    (errA : ∀ i, |a i-u i| ≤ 1/400) (errB : ∀ i, |b i-v i| ≤ 1/400)
    (unit : ∀ i, 0 ≤ mix θ (u i) (v i) ∧ mix θ (u i) (v i) ≤ 1) :
    1 - expect (miss (fun g => ∀ i, covers (mix (g/256) (a i) (b i))
        (mix θ (u i) (v i)))) 256 0 0 ≥ 19/20 := by
  have h := shared_failure _ (fun g p total hg hp i =>
    coversOn g p total hg hp θ _ _ _ _ posterior (span i) (errA i) (errB i) (unit i))
  linarith

-- Instantiate the method with outward reference intervals for the two histories.
theorem fromBounds (θ lo hi : ℝ) (a b ul uh vl vh u v : Fin 4 → ℝ)
    (post : lo ≤ θ ∧ θ ≤ hi) (refA : ∀ i, ul i ≤ u i ∧ u i ≤ uh i)
    (refB : ∀ i, vl i ≤ v i ∧ v i ≤ vh i)
    (bias : 99/128-1/200 ≤ lo ∧ hi ≤ 99/128+1/200)
    (checked : ∀ i, |a i-b i| ≤ 1 ∧
      0 ≤ ul i ∧ uh i ≤ 1 ∧ a i-1/400 ≤ ul i ∧ uh i ≤ a i+1/400 ∧
      0 ≤ vl i ∧ vh i ≤ 1 ∧ b i-1/400 ≤ vl i ∧ vh i ≤ b i+1/400) :
    1 - expect (miss (fun g => ∀ i, covers (mix (g/256) (a i) (b i))
        (mix θ (u i) (v i)))) 256 0 0 ≥ 19/20 := by
  obtain ⟨pl, ph⟩ := post
  obtain ⟨bl, bh⟩ := bias
  have z : 0 ≤ θ := by linarith
  have o : 0 ≤ 1-θ := by linarith
  apply simultaneous
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact fun i => (checked i).1
  · intro i; rcases checked i with ⟨_, _, _, h₁, h₂, _⟩
    obtain ⟨l,r⟩ := refA i; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i; rcases checked i with ⟨_, _, _, _, _, _, _, h₁, h₂⟩
    obtain ⟨l,r⟩ := refB i; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i; rcases checked i with ⟨_, l, r, _, _, s, t, _, _⟩
    have u₀ := l.trans (refA i).1
    have u₁ := (refA i).2.trans r
    have v₀ := s.trans (refB i).1
    have v₁ := (refB i).2.trans t
    unfold mix
    constructor
    · exact add_nonneg (mul_nonneg z u₀) (mul_nonneg o v₀)
    · linarith [mul_le_mul_of_nonneg_left u₁ z, mul_le_mul_of_nonneg_left v₁ o]

end SciCert.CoupledJoint

#print axioms SciCert.CoupledJoint.byte_counts
#print axioms SciCert.CoupledJoint.byte_expect
#print axioms SciCert.CoupledJoint.shared_failure
#print axioms SciCert.CoupledJoint.simultaneous
#print axioms SciCert.CoupledJoint.fromBounds
