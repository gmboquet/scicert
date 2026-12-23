import SciCert.UQ.CoupledFirstHit

/-! A fitted physical trajectory is monitored on a registered closed time window.
At its first hit a scalar display-coordinate reset is followed by a constant
rate until the end of the window. Without a hit the original state persists. -/
namespace SciCert.UQ.CoupledGuardedResponse

open Set MeasureTheory
open SciCert.Statistics
open CoupledHistoryOriginals (World)
open DissipativeWindowOriginals (Window)
open CoupledFirstHit (Row Band Paths Hit FirstHit margin value first rowsOK NominalBounds)
open ProxyCalibration (inside)

structure Law where
  gain : ℚ
  bias : ℚ
  rate : ℚ
  deriving DecidableEq

noncomputable def display (scale offset : ℚ) (v : ℝ) : ℝ := (v-(offset:ℝ))/(scale:ℝ)

def post (law : Law) (hit state t : ℝ) : ℝ := law.gain*state+law.bias+law.rate*(t-hit)

theorem post_derivative (law : Law) (hit state t : ℝ) :
    HasDerivAt (post law hit state) (law.rate:ℝ) t := by
  simpa only [mul_one] using ((((hasDerivAt_id t).sub_const hit).const_mul (law.rate:ℝ)).const_add
    ((law.gain:ℝ)*state+law.bias))

/-- The integral equation with the adopted reset value and rate uniquely
specifies the post-hit response on its whole registered interval. -/
theorem post_equation (law : Law) (hit state stop : ℝ) (X : ℝ → ℝ) :
    (∀ t ∈ Icc hit stop, X t = law.gain*state+law.bias+(∫ _s in hit..t, (law.rate:ℝ))) ↔
    EqOn X (post law hit state) (Icc hit stop) := by
  simp only [EqOn,post,intervalIntegral.integral_const,smul_eq_mul,mul_comm _ (law.rate:ℝ)]

inductive Branch where
  | immediate | delayed | noHit
  deriving DecidableEq

structure Branches where
  immediate : Option Band
  delayed : Option Band
  noHit : Option Band
  deriving DecidableEq

def Branches.get (b : Branches) : Branch → Option Band
  | .immediate => b.immediate
  | .delayed => b.delayed
  | .noHit => b.noHit

def present (b : Option Band) (y : ℝ) : Prop := ∃ i, b = some i ∧ inside i y

def covered (b : Branches) (y : ℝ) : Prop := ∃ k, present (b.get k) y

def BranchTerminal {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (Y : ℝ → Fin w.states.length → ℝ) (y : ℝ) : Branch → Prop
  | .immediate => FirstHit w win above (scale*level+offset) Y win.lower ∧
      y = post law win.lower (display scale offset (value w Y win.lower)) win.upper
  | .delayed => ∃ t, FirstHit w win above (scale*level+offset) Y t ∧ (win.lower:ℝ) < t ∧
      y = post law t (display scale offset (value w Y t)) win.upper
  | .noHit => (∀ t, ¬ Hit w win above (scale*level+offset) Y t) ∧
      y = display scale offset (value w Y win.upper)

def Terminal {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (Y : ℝ → Fin w.states.length → ℝ) (y : ℝ) : Prop :=
  ∃ k, BranchTerminal w win above level scale offset law Y y k

/-- A delayed first hit equals the threshold by continuity. The initial
state may already lie strictly beyond the threshold. -/
theorem delayed_margin {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (adopted : CoupledSubwindowMean.admitted w win = true) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ)
    (path : Paths w true z Y) (t : ℝ) (hit : FirstHit w win above threshold Y t) (later : (win.lower:ℝ) < t) :
    margin above threshold (value w Y win.lower) < 0 ∧ margin above threshold (value w Y t) = 0 := by
  have initial : margin above threshold (value w Y win.lower) < 0 := by
    apply lt_of_not_ge
    intro h
    exact later.not_ge (hit.2 ⟨⟨le_rfl,later.le.trans hit.1.1.2⟩,h⟩)
  have cont := CoupledFirstHit.margin_continuous w win above threshold true adopted z Y path
  obtain ⟨u,hu,zero⟩ := intermediate_value_Icc later.le
    (cont.mono (Icc_subset_Icc le_rfl hit.1.1.2)) (show 0 ∈ Icc _ _ from ⟨initial.le,hit.1.2⟩)
  have reached : Hit w win above threshold Y u := ⟨⟨hu.1,hu.2.trans hit.1.1.2⟩,zero.ge⟩
  have eq := le_antisymm hu.2 (hit.2 reached)
  exact ⟨initial,eq ▸ zero⟩

private def affine (gain bias : ℚ) (b : Band) : Band :=
  let l := gain*b.1+bias
  let h := gain*b.2+bias
  (min l h,max l h)

private def multiplier (above : Bool) (scale : ℚ) : ℚ := if above then 1/scale else -(1/scale)

private def fromSigned (above : Bool) (level scale : ℚ) (b : Band) : Band :=
  affine (multiplier above scale) level b

private theorem affine_mem (g b : ℚ) (i : Band) (v : ℝ) (h : inside i v) :
    inside (affine g b i) ((g:ℝ)*v+b) := by
  simp only [inside,affine,Rat.cast_min,Rat.cast_max,Rat.cast_add,Rat.cast_mul]
  by_cases pos : 0 ≤ (g:ℝ)
  · exact ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left h.1 pos) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left h.2 pos) _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left h.2 (le_of_not_ge pos)) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left h.1 (le_of_not_ge pos)) _).trans (le_max_left _ _)⟩

private theorem fromSigned_eq (above : Bool) (level scale offset : ℚ) (positive : 0 < scale) (v : ℝ) :
    (multiplier above scale:ℝ)*margin above (scale*level+offset) v+level = display scale offset v := by
  have nz : (scale:ℝ) ≠ 0 := (by exact_mod_cast positive : 0 < (scale:ℝ)).ne'
  cases above <;> simp [multiplier,margin,display] <;> field_simp [nz] <;> ring

private theorem fromSigned_mem (above : Bool) (level scale offset : ℚ) (positive : 0 < scale)
    (i : Band) (v : ℝ) (h : inside i (margin above (scale*level+offset) v)) :
    inside (fromSigned above level scale i) (display scale offset v) := by
  rw [← fromSigned_eq above level scale offset positive v]
  exact affine_mem _ _ _ _ h

def evaluate (win : Window) (above : Bool) (level scale : ℚ) (law : Law) (initial terminal : Band)
    (early certain : Option ℚ) : Branches :=
  let initialBand := fromSigned above level scale (max 0 initial.1,initial.2)
  let stop := certain.getD win.upper
  let delayed := do
    let e ← early
    if initial.1 < 0 ∧ win.lower < stop then
      some (affine (-law.rate) (law.gain*level+law.bias+law.rate*win.upper) (e,stop))
    else none
  ⟨if 0 ≤ initial.2 then some (affine law.gain (law.bias+law.rate*(win.upper-win.lower)) initialBand) else none,
    delayed, if certain.isNone then some (fromSigned above level scale (terminal.1,min 0 terminal.2)) else none⟩

def compute (win : Window) (above : Bool) (level scale : ℚ) (law : Law) (rows : List Row) : Branches :=
  match rows.head?, rows.getLast? with
  | some f,some l => evaluate win above level scale law f.signedStart l.signedEnd (first rows true) (first rows false)
  | _,_ => ⟨none,none,none⟩

structure Sound {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ) (law : Law)
    (b : Branches) : Prop where
  existsTerminal : ∀ z Y, Paths w true z Y → ∃ y, Terminal w win above level scale offset law Y y
  byBranch : ∀ z Y, Paths w true z Y → ∀ y k, BranchTerminal w win above level scale offset law Y y k →
    present (b.get k) y
  enclosed : ∀ z Y, Paths w true z Y → ∀ y, Terminal w win above level scale offset law Y y → covered b y

theorem terminal_exists {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (adopted : CoupledSubwindowMean.admitted w win = true)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w true z Y) :
    ∃ y, Terminal w win above level scale offset law Y y := by
  classical
  by_cases existsHit : ∃ t, Hit w win above (scale*level+offset) Y t
  · obtain ⟨u,hu⟩ := existsHit
    obtain ⟨t,firstHit,_⟩ := CoupledFirstHit.least_of_hit w win above _ true adopted z Y path u hu
    by_cases init : t = (win.lower:ℝ)
    · subst t
      exact ⟨_,.immediate,firstHit,rfl⟩
    · exact ⟨_,.delayed,t,firstHit,lt_of_le_of_ne firstHit.1.1.1 (Ne.symm init),rfl⟩
  · exact ⟨_,.noHit,fun t h => existsHit ⟨t,h⟩,rfl⟩

/-- The response has only one terminal value for a fixed original trajectory,
even when different histories have different first hit times. -/
theorem terminal_unique {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (Y : ℝ → Fin w.states.length → ℝ) {a b : ℝ}
    (one : Terminal w win above level scale offset law Y a) (two : Terminal w win above level scale offset law Y b) :
    a = b := by
  let terminalTime := fun t : ℝ => post law t (display scale offset (value w Y t)) win.upper
  let hitTime := fun t : ℝ => FirstHit w win above (scale*level+offset) Y t
  have forms (y : ℝ) (hy : Terminal w win above level scale offset law Y y) :
      (∃ t, hitTime t ∧ y = terminalTime t) ∨
      ((∀ t, ¬ Hit w win above (scale*level+offset) Y t) ∧ y = display scale offset (value w Y win.upper)) := by
    obtain ⟨k,hk⟩ := hy
    cases k with
    | immediate => exact Or.inl ⟨win.lower,hk.1,hk.2⟩
    | delayed => obtain ⟨t,ht,_,eq⟩ := hk; exact Or.inl ⟨t,ht,eq⟩
    | noHit => exact Or.inr hk
  rcases forms a one with ⟨s,hs,as'⟩|⟨miss,eq⟩
  · rcases forms b two with ⟨t,ht,bt⟩|⟨miss,_⟩
    · have same : s = t := le_antisymm (hs.2 ht.1) (ht.2 hs.1)
      exact as'.trans ((congrArg terminalTime same).trans bt.symm)
    · exact False.elim (miss s hs.1)
  · rcases forms b two with ⟨t,ht,_⟩|⟨_,eb⟩
    · exact False.elim (miss t ht.1)
    · exact eq.trans eb.symm

def components (b : Branches) : List Band := [b.immediate,b.delayed,b.noHit].filterMap id

theorem covered_iff (b : Branches) (y : ℝ) : covered b y ↔ AffineProjection.covers y (components b) := by
  have disj : covered b y ↔ present b.immediate y ∨ present b.delayed y ∨ present b.noHit y := by
    constructor
    · rintro ⟨k,h⟩
      cases k with
      | immediate => exact Or.inl h
      | delayed => exact Or.inr (Or.inl h)
      | noHit => exact Or.inr (Or.inr h)
    · rintro (hi|hd|hn)
      · exact ⟨.immediate,hi⟩
      · exact ⟨.delayed,hd⟩
      · exact ⟨.noHit,hn⟩
  rw [disj]
  cases h : b.immediate <;> cases d : b.delayed <;> cases e : b.noHit <;>
    simp [present,components,h,d,e,AffineProjection.covers,AffineProjection.inside,ProxyCalibration.inside]

theorem world_sound {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (rows : List Row) (positive : 0 < scale) (adopted : CoupledSubwindowMean.admitted w win = true)
    (checked : rowsOK w win above (scale*level+offset) rows = true) (bounds : NominalBounds w true rows) :
    Sound w win above level scale offset law (compute win above level scale law rows) := by
  let gate := scale*level+offset
  obtain ⟨f,l,head,last,endpoints⟩ := CoupledFirstHit.endpoint_margins w win above gate true rows checked bounds
  have proof := CoupledFirstHit.world_sound w win above gate true rows adopted checked bounds
  have atBranch (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w true z Y)
      (y : ℝ) (k : Branch) (actual : BranchTerminal w win above level scale offset law Y y k) :
      present ((compute win above level scale law rows).get k) y := by
    have ends := endpoints z Y path
    let m := fun t : ℝ => margin above gate (value w Y t)
    have start : inside f.signedStart (m win.lower) := ends.1
    have stop : inside l.signedEnd (m win.upper) := ends.2
    simp only [compute,head,last]
    cases k with
    | immediate =>
      obtain ⟨atStart,eq⟩ := actual
      have hit : 0 ≤ m win.lower := atStart.1.2
      have active : 0 ≤ f.signedStart.2 := by exact_mod_cast hit.trans start.2
      have clipped : inside (max 0 f.signedStart.1,f.signedStart.2) (m win.lower) :=
        ⟨by simpa only [Rat.cast_max,Rat.cast_zero] using max_le hit start.1,start.2⟩
      have input := fromSigned_mem above level scale offset positive _ _ clipped
      have image := affine_mem law.gain (law.bias+law.rate*(win.upper-win.lower)) _ _ input
      refine ⟨affine law.gain (law.bias+law.rate*(win.upper-win.lower))
        (fromSigned above level scale (max 0 f.signedStart.1,f.signedStart.2)),?_,?_⟩
      · simp only [Branches.get,evaluate,if_pos active]
      · rw [eq]
        convert image using 1 <;> simp only [post,Rat.cast_add,Rat.cast_mul,Rat.cast_sub] <;> ring
    | delayed =>
      obtain ⟨t,ht,later,eq⟩ := actual
      have crossing := delayed_margin w win above gate adopted z Y path t ht later
      have before : f.signedStart.1 < 0 := by exact_mod_cast start.1.trans_lt crossing.1
      have atLevel : display scale offset (value w Y t) = (level:ℝ) := by
        rw [← fromSigned_eq above level scale offset positive]
        simp only [show margin above (scale*level+offset) (value w Y t) = 0 from crossing.2,mul_zero,zero_add]
      cases he : first rows true with
      | none => exact False.elim (proof.noHit he z Y path t ht.1)
      | some early =>
        have earliest := proof.noEarlier early he z Y path t ht.1
        let hi := (first rows false).getD win.upper
        have latest : t ≤ (hi:ℝ) := by
          cases hc : first rows false with
          | none => simpa only [hi,hc,Option.getD_none] using ht.1.1.2
          | some limit =>
            obtain ⟨s,hs,le⟩ := proof.hitBy limit hc z Y path
            simpa only [hi,hc,Option.getD_some] using (ht.2 hs.1).trans le
        have after : win.lower < hi := by exact_mod_cast later.trans_le latest
        have keep : f.signedStart.1 < 0 ∧ win.lower < hi := ⟨before,after⟩
        have image := affine_mem (-law.rate) (law.gain*level+law.bias+law.rate*win.upper) (early,hi) t
          ⟨earliest,latest⟩
        refine ⟨affine (-law.rate) (law.gain*level+law.bias+law.rate*win.upper) (early,hi),?_,?_⟩
        · simp only [Branches.get, evaluate]
          exact if_pos keep
        · rw [eq,atLevel]
          convert image using 1 <;> simp only [post,Rat.cast_add,Rat.cast_mul,Rat.cast_neg] <;> ring
    | noHit =>
      obtain ⟨miss,eq⟩ := actual
      have none : first rows false = Option.none := by
        cases hc : first rows false with
        | none => rfl
        | some hi =>
          obtain ⟨t,ht,_⟩ := proof.hitBy hi hc z Y path
          exact False.elim (miss t ht.1)
      have neg : m win.upper < 0 := by
        apply lt_of_not_ge
        intro hit
        have dates := CoupledFirstHit.window_ordered w win adopted
        exact miss win.upper ⟨⟨by exact_mod_cast dates.le,le_rfl⟩,hit⟩
      have clipped : inside (l.signedEnd.1,min 0 l.signedEnd.2) (m win.upper) :=
        ⟨stop.1,by simpa only [Rat.cast_min,Rat.cast_zero] using le_min neg.le stop.2⟩
      refine ⟨fromSigned above level scale (l.signedEnd.1,min 0 l.signedEnd.2),?_,?_⟩
      · simp [Branches.get,evaluate,none]
      · rw [eq]
        exact fromSigned_mem above level scale offset positive _ _ clipped
  refine ⟨terminal_exists w win above level scale offset law adopted,atBranch,?_⟩
  rintro z Y path y ⟨k,hk⟩
  exact ⟨k,atBranch z Y path y k hk⟩

theorem Sound.normalized_enclosed {n : Nat} {w : World n} {win : Window} {above : Bool} {level scale offset : ℚ}
    {law : Law} {b : Branches} (sound : Sound w win above level scale offset law b)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w true z Y) (y : ℝ)
    (hy : Terminal w win above level scale offset law Y y) :
    AffineProjection.covers y (AffineProjection.normalize (components b)) :=
  (AffineProjection.covers_normalize y (components b)).mpr ((covered_iff b y).mp (sound.enclosed z Y path y hy))

#print axioms post_derivative
#print axioms post_equation
#print axioms delayed_margin
#print axioms terminal_exists
#print axioms terminal_unique
#print axioms covered_iff
#print axioms Sound.normalized_enclosed
#print axioms world_sound
end SciCert.UQ.CoupledGuardedResponse
