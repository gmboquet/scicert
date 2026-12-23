import SciCert.UQ.CoupledHistoryFlow

/-! First weak-threshold hits of closed affine segments. Adjacent segments may
have different error bounds even at the same mesh node. Both closed endpoints
therefore participate in the earliest hit. -/
namespace SciCert.UQ.FirstHitEnvelope

open Set

def blend (s u v : ℝ) : ℝ := (1-s)*u + s*v

noncomputable def fraction (a b : ℚ) (t : ℝ) : ℝ := (t-(a:ℝ))/((b:ℝ)-(a:ℝ))

noncomputable def line (a b p q : ℚ) (t : ℝ) : ℝ := blend (fraction a b t) p q

theorem fraction_mem {a b : ℚ} (ordered : a < b) {t : ℝ} (ht : t ∈ Icc (a:ℝ) (b:ℝ)) :
    fraction a b t ∈ Icc (0:ℝ) 1 := by
  have h : (a:ℝ) < b := by exact_mod_cast ordered
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h.le),
    (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith [ht.2])⟩

theorem blend_mono {s u v x y : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ux : u ≤ x) (vy : v ≤ y) :
    blend s u v ≤ blend s x y :=
  add_le_add (mul_le_mul_of_nonneg_left ux (sub_nonneg.mpr hs.2)) (mul_le_mul_of_nonneg_left vy hs.1)

def root (a b p q : ℚ) : Option ℚ :=
  if 0 ≤ p then some a else if 0 ≤ q then some (a+(b-a)*(-p)/(q-p)) else none

theorem root_none {a b p q : ℚ} (ordered : a < b) (missing : root a b p q = none)
    {t : ℝ} (ht : t ∈ Icc (a:ℝ) (b:ℝ)) : line a b p q t < 0 := by
  by_cases hp : 0 ≤ p
  · simp [root,hp] at missing
  by_cases hq : 0 ≤ q
  · simp [root,hp,hq] at missing
  have upper : ((max p q : ℚ) : ℝ) < 0 := by
    exact_mod_cast max_lt (lt_of_not_ge hp) (lt_of_not_ge hq)
  have ub := blend_mono (fraction_mem ordered ht)
    (show (p:ℝ) ≤ (max p q : ℚ) by exact_mod_cast le_max_left p q)
    (show (q:ℝ) ≤ (max p q : ℚ) by exact_mod_cast le_max_right p q)
  have collapse (s x : ℝ) : blend s x x = x := by unfold blend; ring
  rw [collapse] at ub
  exact ub.trans_lt upper

theorem root_spec {a b p q k : ℚ} (ordered : a < b) (found : root a b p q = some k) :
    (k:ℝ) ∈ Icc (a:ℝ) (b:ℝ) ∧ 0 ≤ line a b p q k ∧
    ∀ t ∈ Icc (a:ℝ) (b:ℝ), 0 ≤ line a b p q t → (k:ℝ) ≤ t := by
  unfold root at found
  by_cases hp : 0 ≤ p
  · rw [if_pos hp] at found
    cases Option.some.inj found
    exact ⟨⟨le_rfl,by exact_mod_cast ordered.le⟩,
      by simpa [line,fraction,blend] using (show (0:ℝ) ≤ p by exact_mod_cast hp),fun _ ht _ => ht.1⟩
  rw [if_neg hp] at found
  by_cases hq : 0 ≤ q
  · rw [if_pos hq] at found
    cases Option.some.inj found
    let k := a+(b-a)*(-p)/(q-p)
    have pos : 0 < q-p := sub_pos.mpr ((lt_of_not_ge hp).trans_le hq)
    have width := sub_pos.mpr ordered
    have lower : a ≤ k := le_add_of_nonneg_right (div_nonneg
      (mul_nonneg width.le (neg_nonneg.mpr (le_of_not_ge hp))) pos.le)
    have upper : k ≤ b := by
      have h : (b-a)*(-p)/(q-p) ≤ b-a := (div_le_iff₀ pos).mpr
        (mul_le_mul_of_nonneg_left (by linarith) width.le)
      dsimp [k]
      linarith
    have pos' : 0 < (q:ℝ)-p := by exact_mod_cast pos
    have wid' : 0 < (b:ℝ)-a := by exact_mod_cast width
    have lin (t : ℝ) : line a b p q t = (((q:ℝ)-p)/((b:ℝ)-a))*(t-(k:ℝ)) := by
      dsimp [line,blend,fraction,k]
      push_cast
      field_simp [ne_of_gt pos',ne_of_gt wid'] <;> ring
    refine ⟨⟨by exact_mod_cast lower,by exact_mod_cast upper⟩,?_,?_⟩
    · change 0 ≤ line a b p q k
      rw [lin,sub_self,mul_zero]
    · intro t _ reached
      rw [lin] at reached
      by_contra! tooEarly
      exact (not_lt_of_ge reached) (mul_neg_of_pos_of_neg (div_pos pos' wid') (sub_neg.mpr tooEarly))
  · simp [hq] at found

/-- A minimum over all pieces, including both sides of a shared endpoint. -/
def earliest : List ℚ → Option ℚ
  | [] => none
  | q::qs => some (match earliest qs with | none => q | some r => min q r)

theorem earliest_none {xs : List ℚ} (h : earliest xs = none) : xs = [] := by
  cases xs <;> simp_all [earliest]

theorem earliest_spec {xs : List ℚ} {k : ℚ} (found : earliest xs = some k) :
    k ∈ xs ∧ ∀ q ∈ xs, k ≤ q := by
  induction xs generalizing k with
  | nil => simp [earliest] at found
  | cons q qs ih =>
    cases sub : earliest qs with
    | none =>
      have empty := earliest_none sub
      subst qs
      simp [earliest] at found
      subst k
      simp
    | some r =>
      have below := ih sub
      simp only [earliest,sub,Option.some.injEq] at found
      subst k
      refine ⟨?_,?_⟩
      · by_cases qr : q ≤ r
        · simp [min_eq_left qr]
        · simp [min_eq_right (le_of_not_ge qr),below.1]
      · intro p hp
        rcases List.mem_cons.mp hp with h|h
        · subst p; exact min_le_left _ _
        · exact (min_le_right _ _).trans (below.2 p h)

#print axioms root_spec
#print axioms root_none
end SciCert.UQ.FirstHitEnvelope
