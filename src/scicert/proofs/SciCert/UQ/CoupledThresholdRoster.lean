import SciCert.UQ.CoupledThresholdOriginals

/-! Named-world classification preserves the distinction between an empty fit,
a possible hit time and a fit that actually reaches the guard. -/
namespace SciCert.UQ.CoupledThresholdRoster

open SciCert.Statistics CoupledFirstHit
open CoupledHistoryOriginals (World)
open DissipativeWindowOriginals (Window)

structure Entry where
  fit : String
  early : Option ℚ
  certain : Option ℚ

structure Report where
  fit : String
  status : String
  interval : Option (ℚ × ℚ)
  early : Option ℚ
  deriving DecidableEq

def summarize (worlds : List Entry) : Report := Id.run do
  let active := worlds.filter (fun r => r.fit != "excluded")
  let live := active.filter (fun r => r.fit == "inhabited")
  let fit := if !live.isEmpty then "inhabited" else if active.isEmpty then "excluded" else "unresolved"
  let early := FirstHitEnvelope.earliest (active.filterMap Entry.early)
  if fit != "inhabited" then return ⟨fit,fit,none,early⟩
  let some lo := early | return ⟨fit,"no-attainment",none,none⟩
  if active.all (fun r => r.certain.isSome) then
    let bounds := match active.filterMap Entry.certain with
      | [] => none
      | hi :: rest => some (lo,rest.foldl max hi)
    return ⟨fit,"attainment-enclosed",bounds,early⟩
  if live.any (fun r => r.certain.isSome) && live.any (fun r => r.early.isNone) then
    return ⟨fit,"mixed-attainment",none,early⟩
  return ⟨fit,"unresolved",none,early⟩

def kind (r : Report) : String :=
  if r.status = "excluded" then "empty-world-class"
  else if r.status = "unresolved" then "unresolved" else "model-conditional-passage"

private def precedes : Option ℚ → Option ℚ → Bool
  | some a, some b => decide (a ≤ b)
  | _, _ => true

private def containsRoots : Option (ℚ × ℚ) → Option ℚ → Option ℚ → Bool
  | none, _, _ => true
  | some b, some l, some u => decide (b.1 ≤ l ∧ u ≤ b.2)
  | _, _, _ => false

def accepts (r : Report) (lo hi : Option ℚ) : Bool :=
  (precedes r.early lo && decide (r.status = "no-attainment" → lo = none)) &&
    containsRoots r.interval lo hi

def Scoped {n} (w : World n) (win : Window) (above : Bool) (level : ℚ) (r : Report) : Prop :=
  ∀ z Y, Paths w true z Y →
    (∀ lo, r.early = some lo → ∀ t, Hit w win above level Y t → (lo:ℝ) ≤ t) ∧
    (r.status = "no-attainment" → ∀ t, ¬ Hit w win above level Y t) ∧
    (∀ b, r.interval = some b → ∃ t, FirstHit w win above level Y t ∧
      (b.1:ℝ) ≤ t ∧ t ≤ (b.2:ℝ))

theorem scope_sound {n} {w : World n} {win : Window} {above : Bool} {level : ℚ} {rows : List Row}
    (h : WorldSound w win above level true rows) (r : Report)
    (ok : accepts r (first rows true) (first rows false) = true) : Scoped w win above level r := by
  obtain ⟨⟨early,nonePossible⟩,bounds⟩ := (show
    (precedes r.early (first rows true) = true ∧ (r.status = "no-attainment" → first rows true = none)) ∧
      containsRoots r.interval (first rows true) (first rows false) = true from by
        simpa only [accepts,Bool.and_eq_true,decide_eq_true_eq] using ok)
  intro z Y hz
  refine ⟨?_,fun no => h.noHit (nonePossible no) z Y hz,?_⟩
  · intro lo hlo t hit
    cases he : first rows true with
    | none => exact False.elim (h.noHit he z Y hz t hit)
    | some e =>
      have le : lo ≤ e := of_decide_eq_true (by simpa [precedes,hlo,he] using early)
      exact (by exact_mod_cast le : (lo:ℝ) ≤ (e:ℝ)).trans (h.noEarlier e he z Y hz t hit)
  · intro b hb
    cases he : first rows true with
    | none => simp [containsRoots,hb,he] at bounds
    | some e =>
      cases hl : first rows false with
      | none => simp [containsRoots,hb,he,hl] at bounds
      | some l =>
        have pair : b.1 ≤ e ∧ l ≤ b.2 := by simpa [containsRoots,hb,he,hl] using bounds
        obtain ⟨t,firstHit,late⟩ := h.hitBy l hl z Y hz
        refine ⟨t,firstHit,?_,late.trans (by exact_mod_cast pair.2)⟩
        exact (by exact_mod_cast pair.1 : (b.1:ℝ) ≤ (e:ℝ)).trans
          (h.noEarlier e he z Y hz t firstHit.1)

#print axioms scope_sound
end SciCert.UQ.CoupledThresholdRoster
