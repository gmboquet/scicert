import SciCert.UQ.CalibratedHistoryOriginals
import SciCert.UQ.CalibratedWorldUnion

namespace SciCert.UQ.CalibratedReductionInvariant

open SciCert.Statistics
open CalibratedHistoryOriginals
open ContinuousForwardOriginals (Profile)
open AffineFeasibility (Row Fits)
open ProxyCalibration (Band Segment inside)

deriving instance DecidableEq for ContinuousForwardOriginals.Profile

/-- The measured channel in physical coordinates, before either affine reduction. -/
structure MeasuredChannel where
  name : String
  profile : Profile
  ageBand : Band
  readingBand : Band
  discrepancy : ℚ
  segments : List Segment
  deriving DecidableEq

def measuredChannel {n box centered} (c : @Channel n box centered) : MeasuredChannel :=
  ⟨c.name, c.probe.profile, c.calibration.ageBand, c.calibration.readingBand,
    c.calibration.discrepancy, c.calibration.segments⟩

def MeasuredChannel.compatible {n} (c : MeasuredChannel) (x : Fin n → ℝ) : Prop :=
  inside c.ageBand (c.profile.age.value x) ∧
  ∃ d : ℝ, |d| ≤ (c.profile.structural : ℝ) ∧
    ∃ s ∈ c.segments, inside (s.x0, s.x1) (c.profile.reference x d) ∧
      ∃ v : ℝ, inside c.readingBand v ∧ |v - s.value (c.profile.reference x d)| ≤ (c.discrepancy : ℝ)

/-- The channel existence conditions are a conjunction. Their search order can depend
on the numerical reduction without changing the original histories. -/
structure Signature where
  prior : List Row
  target : Profile
  channels : Finset MeasuredChannel
  deriving DecidableEq

def signature {n} (w : World n) : Signature :=
  ⟨w.prior, w.targetProbe.profile, (w.channels.map measuredChannel).toFinset⟩

def Signature.realizable {n : Nat} (s : Signature) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, Fits n s.prior x ∧
    (conditioned = true → ∀ c ∈ s.channels, c.compatible x) ∧
    ∃ d : ℝ, |d| ≤ (s.target.structural : ℝ) ∧ y = s.target.reference x d

theorem realizable_iff {n} (w : World n) (conditioned : Bool) (y : ℝ) :
    w.realizable conditioned y ↔ (signature w).realizable (n := n) conditioned y := by
  constructor
  · rintro ⟨x, hx, measured, target⟩
    refine ⟨x, hx, ?_, target⟩
    intro fit c hc
    change c ∈ (w.channels.map measuredChannel).toFinset at hc
    obtain ⟨original, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact measured fit original hm
  · rintro ⟨x, hx, measured, target⟩
    refine ⟨x, hx, ?_, target⟩
    intro fit c hc
    exact measured fit (measuredChannel c) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))

private theorem recovered_signature {n} (a : Option (World n)) (conditioned : Bool) (y : ℝ) :
    (∃ w, a = some w ∧ w.realizable conditioned y) ↔
    (∃ s, a.map signature = some s ∧ s.realizable (n := n) conditioned y) := by
  cases a with
  | none => simp
  | some w =>
    constructor
    · rintro ⟨v, h, hv⟩
      have eq : w = v := Option.some.inj h
      subst v
      exact ⟨signature w, rfl, (realizable_iff w conditioned y).mp hv⟩
    · rintro ⟨s, h, hs⟩
      have eq : signature w = s := Option.some.inj h
      subst s
      exact ⟨w, rfl, (realizable_iff w conditioned y).mpr hs⟩

theorem reconstructed_iff {n} (a b : Option (World n))
    (h : a.map signature = b.map signature) (conditioned : Bool) (y : ℝ) :
    (∃ w, a = some w ∧ w.realizable conditioned y) ↔
    (∃ w, b = some w ∧ w.realizable conditioned y) := by
  rw [recovered_signature a, recovered_signature b, h]

private theorem possible_cons (w : CalibratedWorldUnion.World) (ws : List CalibratedWorldUnion.World) (y : ℝ) :
    CalibratedWorldUnion.possible (w :: ws) y ↔ w.possible y ∨ CalibratedWorldUnion.possible ws y := by
  constructor
  · rintro ⟨v, hv, hy⟩
    rcases List.mem_cons.mp hv with rfl | hm
    · exact Or.inl hy
    · exact Or.inr ⟨v, hm, hy⟩
  · rintro (h | ⟨v, hm, hv⟩)
    · exact ⟨w, List.mem_cons.mpr (Or.inl rfl), h⟩
    · exact ⟨v, List.mem_cons_of_mem _ hm, hv⟩

theorem world_union_equivalent {a b : List CalibratedWorldUnion.World}
    (h : List.Forall₂ (fun l r : CalibratedWorldUnion.World => ∀ v, l.possible v ↔ r.possible v) a b) (y : ℝ) :
    CalibratedWorldUnion.possible a y ↔ CalibratedWorldUnion.possible b y := by
  induction h with
  | nil => exact Iff.rfl
  | cons head _ ih =>
    exact (possible_cons _ _ y).trans ((or_congr (head y) ih).trans (possible_cons _ _ y).symm)

#print axioms realizable_iff
#print axioms reconstructed_iff
#print axioms world_union_equivalent
end SciCert.UQ.CalibratedReductionInvariant
