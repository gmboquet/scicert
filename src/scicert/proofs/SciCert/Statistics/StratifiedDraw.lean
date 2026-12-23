import Mathlib.Logic.Equiv.Fin.Basic
import SciCert.Statistics.UniformSubsetConfidence
import SciCert.Statistics.CombinationRank
import SciCert.Statistics.DecisionFrameEvidence

/-! The first registered stratum is the least significant mixed-radix digit.
The combinatorial results describe a uniform master rank conditional on its source. -/
namespace SciCert.Statistics.StratifiedDraw

open FiniteSamplingConfidence (fastChoose fastChoose_eq_choose)
open DecisionFrameEvidence (Block Cell)

structure Stratum where
  name : String
  blocks : List String
  sample : Nat
  deriving DecidableEq

structure Draw where
  name : String
  digit : Nat
  blocks : List String
  deriving DecidableEq

def radix (s : Stratum) := fastChoose s.blocks.length s.sample

def choices : List Stratum → Nat
  | [] => 1
  | s :: ss => choices ss * radix s

def decode : List Stratum → Nat → List Draw
  | [], _ => []
  | s :: ss, r =>
    let digit := r % radix s
    ⟨s.name, digit, CombinationRank.unrank s.blocks s.sample digit⟩ :: decode ss (r / radix s)

/-- The product retains named strata in signing order; each factor contains labelled subsets. -/
def SampleSpace : List Stratum → Type
  | [] => Unit
  | s :: ss => {w : Finset String // w ∈ s.blocks.toFinset.powersetCard s.sample} × SampleSpace ss

def labels : (ss : List Stratum) → SampleSpace ss → List (Finset String)
  | [], _ => []
  | _ :: ss, (head, tail) => head.val :: labels ss tail

def Distinct (ss : List Stratum) : Prop := ∀ s ∈ ss, s.blocks.Nodup

noncomputable def rankEquiv : (ss : List Stratum) → Distinct ss → Fin (choices ss) ≃ SampleSpace ss
  | [], _ => (Equiv.ofUnique (Fin 1) Unit)
  | s :: ss, nd =>
    let head := (finCongr (fastChoose_eq_choose s.blocks.length s.sample)).trans
      (CombinationRank.rankEquiv s.blocks s.sample (nd s (.head _)))
    let tail := rankEquiv ss (fun t ht => nd t (.tail _ ht))
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (head.prodCongr tail))

/-- The executable divisions and remainders realize the bijection on the same selected labels. -/
theorem rankEquiv_apply (ss : List Stratum) (nd : Distinct ss) (r : Fin (choices ss)) :
    labels ss (rankEquiv ss nd r) = (decode ss r.val).map (fun d => d.blocks.toFinset) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (CombinationRank.rankEquiv s.blocks s.sample (nd s (.head _)) ((finCongr _) r.modNat)).val ::
      labels ss (rankEquiv ss _ r.divNat) = _ :: _
    rw [CombinationRank.rankEquiv_apply, ih]
    rfl

/-- The position of a registered stratum in the sampler's ordering. -/
inductive Position (s : Stratum) : List Stratum → Type
  | here {tail} : Position s (s :: tail)
  | next {head tail} : Position s tail → Position s (head :: tail)

def component {s : Stratum} : {ss : List Stratum} → Position s ss → Nat → Draw
  | _ :: _, .here, r =>
    let d := r % radix s
    ⟨s.name, d, CombinationRank.unrank s.blocks s.sample d⟩
  | h :: _, .next pos, r => component pos (r / radix h)

theorem component_mem {s ss} (pos : Position s ss) (r : Nat) : component pos r ∈ decode ss r := by
  induction pos generalizing r with
  | here => exact .head _
  | next _ ih => exact .tail _ (ih _)

private theorem product_event {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    (e : X ≃ A × B) (event : A → Bool) :
    (Finset.univ.filter (fun x => event (e x).1)).card =
      (Finset.univ.filter (fun a => event a)).card * Fintype.card B := by
  classical
  calc
    _ = ((Finset.univ.filter (fun a => event a)) ×ˢ (Finset.univ : Finset B)).card := by
      apply Finset.card_bij' (fun x _ => e x) (fun p _ => e.symm p)
      · intro x hx
        simpa using hx
      · intro p hp
        simpa using hp
      · intro x _; exact e.symm_apply_apply x
      · intro p _; exact e.apply_symm_apply p
    _ = _ := by simp

/-- Counting actual master ranks gives the same event fraction as counting size-n labelled
subsets in the selected cell. The equality is cross-multiplied to cover empty spaces as well. -/
theorem marginal_event_count {s ss} (pos : Position s ss) (nd : Distinct ss) (event : Finset String → Bool) :
    (Finset.univ.filter (fun r : Fin (choices ss) => event (component pos r.val).blocks.toFinset)).card * radix s =
      ((s.blocks.toFinset.powersetCard s.sample).filter (fun b => event b)).card * choices ss := by
  induction pos with
  | @here tail =>
    let pred := fun d : Fin (radix s) => event (CombinationRank.unrank s.blocks s.sample d.val).toFinset
    have grouped := product_event
      (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin (choices tail)) (Fin (radix s)))) pred
    have single : (Finset.univ.filter (fun i => pred i)).card =
        ((s.blocks.toFinset.powersetCard s.sample).filter (fun b => event b)).card := by
      let count := fun m => (Finset.univ.filter (fun i : Fin m =>
        event (CombinationRank.unrank s.blocks s.sample i.val).toFinset)).card
      change count (radix s) = _
      rw [radix, fastChoose_eq_choose]
      exact CombinationRank.event_count _ _ (nd s (.head _)) event
    change (Finset.univ.filter (fun r : Fin (choices tail * radix s) => pred r.modNat)).card * _ = _
    change (Finset.univ.filter (fun r : Fin (choices tail * radix s) => pred r.modNat)).card =
      _ * _ at grouped
    rw [grouped, single, Fintype.card_fin]
    simp [choices, Nat.mul_assoc]
  | @next head tail pos ih =>
    let pred := fun r : Fin (choices tail) => event (component pos r.val).blocks.toFinset
    have grouped := product_event
      (finProdFinEquiv.symm : Fin (choices tail * radix head) ≃ Fin (choices tail) × Fin (radix head)) pred
    change (Finset.univ.filter (fun r : Fin (choices tail * radix head) => pred r.divNat)).card * _ = _
    change (Finset.univ.filter (fun r : Fin (choices tail * radix head) => pred r.divNat)).card =
      _ * _ at grouped
    have localCount := ih (fun a ha => nd a (.tail _ ha))
    rw [grouped, Fintype.card_fin, Nat.mul_right_comm]
    dsimp only [pred]
    rw [localCount, choices, Nat.mul_assoc]

theorem position_mem {s ss} (pos : Position s ss) : s ∈ ss := by
  induction pos with
  | here => exact .head _
  | next _ ih => exact .tail _ ih

/-- Probability under a uniformly chosen master rank, for events on the actual decoded block set. -/
def rankFraction {s ss} (pos : Position s ss) (event : Finset String → Bool) : Rat :=
  ((Finset.univ.filter (fun r : Fin (choices ss) => event (component pos r.val).blocks.toFinset)).card : Rat)
    / choices ss

theorem marginal_fraction {s ss} (pos : Position s ss) (nd : Distinct ss)
    (valid : 0 < choices ss) (sample : s.sample ≤ s.blocks.length) (event : Finset String → Bool) :
    rankFraction pos event =
      (((s.blocks.toFinset.powersetCard s.sample).filter (fun b => event b)).card : Rat) /
        (s.blocks.toFinset.powersetCard s.sample).card := by
  have count := marginal_event_count pos nd event
  have den : (s.blocks.toFinset.powersetCard s.sample).card = radix s := by
    rw [Finset.card_powersetCard, List.toFinset_card_of_nodup (nd s (position_mem pos)), radix, fastChoose_eq_choose]
  have positive : 0 < radix s := by rw [radix, fastChoose_eq_choose]; exact Nat.choose_pos sample
  rw [rankFraction, den, div_eq_div_iff (by exact_mod_cast valid.ne') (by exact_mod_cast positive.ne')]
  exact_mod_cast count

/-- The count of bad *master ranks* for a fixed labelled winner population satisfies the
registered local risk bound. This includes all draws in the other strata. -/
theorem master_rank_coverage {s ss} (pos : Position s ss) (nd : Distinct ss)
    (valid : 0 < choices ss) (sample : s.sample ≤ s.blocks.length)
    (winners : Finset String) (inside : winners ⊆ s.blocks.toFinset) (alpha : Rat) (risk : 0 ≤ alpha) :
    rankFraction pos (fun draw => decide (winners.card <
      FiniteSamplingConfidence.lowerCount s.blocks.length s.sample (draw ∩ winners).card alpha)) ≤ alpha := by
  rw [marginal_fraction pos nd valid sample]
  have size := List.toFinset_card_of_nodup (nd s (position_mem pos))
  have coverage := UniformSubsetConfidence.uniform_subset_coverage s.blocks.toFinset winners
    s.sample alpha inside (size ▸ sample) risk
  simpa only [UniformSubsetConfidence.failureFraction, size] using coverage

/-- Match the sampler and scoring cells by their signed names. The sampler owns the block order. -/
def sameCell (s : Stratum) (c : Cell) : Bool :=
  s.name == c.name && s.sample == c.drawCount && s.blocks.toFinset == (c.blocks.map Block.name).toFinset

def inventory (cells : List Cell) (ss : List Stratum) : Bool :=
  decide ((ss.map Stratum.name).Nodup ∧ (cells.map Cell.name).Nodup ∧
    (ss.flatMap Stratum.blocks).Nodup ∧ (cells.flatMap (fun c => c.blocks.map Block.name)).Nodup ∧ cells.length = ss.length) &&
  ss.all (fun s => decide (s.blocks.Nodup ∧ 0 < s.sample ∧ s.sample ≤ s.blocks.length) && cells.any (sameCell s))

def check (cells : List Cell) (ss : List Stratum) (rank : Nat) (draws : List Draw) (selected : List String) : Bool :=
  inventory cells ss && decide (rank < choices ss ∧ draws = decode ss rank ∧ selected = draws.flatMap Draw.blocks)

def MarginalCoverage (ss : List Stratum) : Prop :=
  ∀ {s} (pos : Position s ss) (event : Finset String → Bool),
    rankFraction pos event = (((s.blocks.toFinset.powersetCard s.sample).filter (fun b => event b)).card : Rat)
      / (s.blocks.toFinset.powersetCard s.sample).card

def CountCoverage (ss : List Stratum) : Prop :=
  ∀ {s} (pos : Position s ss) (winners : Finset String), winners ⊆ s.blocks.toFinset →
    ∀ alpha : Rat, 0 ≤ alpha →
      rankFraction pos (fun draw => decide (winners.card <
        FiniteSamplingConfidence.lowerCount s.blocks.length s.sample (draw ∩ winners).card alpha)) ≤ alpha

/-- The exact recorded draw comes from a bijection over the full joint sample space. -/
def Guarantees (cells : List Cell) (ss : List Stratum) (rank : Nat) (draws : List Draw)
    (selected : List String) : Prop :=
  inventory cells ss = true ∧ MarginalCoverage ss ∧ CountCoverage ss ∧ selected = draws.flatMap Draw.blocks ∧ draws = decode ss rank ∧
    ∃ (hr : rank < choices ss) (e : Fin (choices ss) ≃ SampleSpace ss),
      (∀ r, labels ss (e r) = (decode ss r.val).map (fun d => d.blocks.toFinset)) ∧
      labels ss (e ⟨rank,hr⟩) = draws.map (fun d => d.blocks.toFinset)

theorem sound {cells ss rank draws selected} (h : check cells ss rank draws selected = true) :
    Guarantees cells ss rank draws selected := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi,hr,rfl,rfl⟩ := h
  have condition := hi
  simp only [inventory, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at condition
  have nd : Distinct ss := fun s hs => (condition.2 s hs).1.1
  have sample {s} (pos : Position s ss) := (condition.2 s (position_mem pos)).1.2.2
  exact ⟨hi, fun pos e => marginal_fraction pos nd (by omega) (sample pos) e,
    fun pos w inside a ha => master_rank_coverage pos nd (by omega) (sample pos) w inside a ha,
    rfl,rfl,hr,rankEquiv ss nd,rankEquiv_apply ss nd,rankEquiv_apply ss nd _⟩

end SciCert.Statistics.StratifiedDraw

#print axioms SciCert.Statistics.StratifiedDraw.master_rank_coverage
#print axioms SciCert.Statistics.StratifiedDraw.marginal_event_count
#print axioms SciCert.Statistics.StratifiedDraw.rankEquiv_apply
#print axioms SciCert.Statistics.StratifiedDraw.sound
