import SciCert.Nonlinear.RationalGronwall

/-! Exact rational arithmetic for the bounded independent-producer witness slice.
The producer recurrence is split explicit Euler.  The reference recurrence is an
augmented affine Taylor sum with the same geometric-tail formula as the retained
host reference.  The fast affine offset is parametric; all other model and step
constants remain in this bounded profile.  These are supplied-evidence checks,
not a general solver proof. -/
namespace SciCert.Dynamics.ProducerWitness

open SciCert.Nonlinear

/-- One fast explicit-Euler microstep with the slow value frozen at macro start. -/
def fastEuler (fastSelf fastOther fastOffset slowStart fastLeft microStep : ℚ) : ℚ :=
  fastLeft + microStep * (fastSelf * fastLeft + fastOther * slowStart + fastOffset)

/-- One slow explicit-Euler macro-step using the final fast microstate. -/
def slowEuler (slowSelf slowOther slowOffset slowStart fastFinal step : ℚ) : ℚ :=
  slowStart + step * (slowSelf * slowStart + slowOther * fastFinal + slowOffset)

/-- Fast-component residual of the linearly interpolated producer witness. -/
def fastDefect (fastSelf fastOther fastOffset slowStart slowNext fastLeft fastRight
    microStep tau : ℚ) : ℚ :=
  (fastRight - fastLeft) / microStep -
    (fastSelf * (fastLeft + (fastRight - fastLeft) * tau) +
      fastOther * (slowStart + (slowNext - slowStart) * tau) + fastOffset)

/-- Slow-component residual on the same normalized microstep. -/
def slowDefect (slowSelf slowOther slowOffset slowStart slowNext fastLeft fastRight
    step tau : ℚ) : ℚ :=
  (slowNext - slowStart) / step -
    (slowSelf * (slowStart + (slowNext - slowStart) * tau) +
      slowOther * (fastLeft + (fastRight - fastLeft) * tau) + slowOffset)

/-- An affine residual is majorized by its two absolute endpoint values. -/
def segmentBound (residual : ℚ → ℚ) : ℚ := max |residual 0| |residual 1|

/-- Recompute the stage's exact declared defect for any admitted fast offset. -/
def affineProducerDefect (fastOffset slowNext fastMid fastFinal : ℚ) : ℚ :=
  max
    (max
      (segmentBound (fastDefect (-2) (-1 / 4) fastOffset 0 slowNext 0 fastMid (1 / 16)))
      (segmentBound (fastDefect (-2) (-1 / 4) fastOffset 0 slowNext fastMid fastFinal (1 / 16))))
    (max
      (segmentBound (slowDefect (-1) (1 / 2) 1 0 slowNext 0 fastMid (1 / 8)))
      (segmentBound (slowDefect (-1) (1 / 2) 1 0 slowNext fastMid fastFinal (1 / 8))))

/-- Baseline specialization retained as a regression-checkable definition. -/
def retainedProducerDefect (slowNext fastMid fastFinal : ℚ) : ℚ :=
  affineProducerDefect (1 / 2) slowNext fastMid fastFinal

/-- Exact rational exponential enclosure for the retained one-stage interval. -/
def retainedProducerGrowth : ℚ := rationalExpUpper 64 (9 / 32)

/-- The declared defect enters the exact one-stage Grönwall recurrence. -/
def retainedProducerTrajectoryError (defect : ℚ) : ℚ :=
  defect * ((retainedProducerGrowth - 1) / (9 / 4))

/-- A three-vector ``(slow, fast, 1)`` for the augmented affine system. -/
abbrev Vec3 := ℚ × ℚ × ℚ

def nextTerm (fastOffset dt : ℚ) (order : ℕ) (term : Vec3) : Vec3 :=
  (dt * ((-1) * term.1 + (1 / 2) * term.2.1 + 1 * term.2.2) / order,
   dt * ((-1 / 4) * term.1 + (-2) * term.2.1 + fastOffset * term.2.2) / order,
   0)

def addVec (left right : Vec3) : Vec3 :=
  (left.1 + right.1, left.2.1 + right.2.1, left.2.2 + right.2.2)

/-- Recur through orders one through ``degree`` without using producer code. -/
def taylorLoop (fastOffset dt : ℚ) (order : ℕ) : ℕ → Vec3 → Vec3 → Vec3
  | 0, _, total => total
  | fuel + 1, term, total =>
      let next := nextTerm fastOffset dt order term
      taylorLoop fastOffset dt (order + 1) fuel next (addVec total next)

/-- The exact rational augmented-matrix Taylor partial sum. -/
def referenceState (fastOffset : ℚ) (degree : ℕ) (dt slow0 fast0 : ℚ) : ℚ × ℚ :=
  let initial : Vec3 := (slow0, fast0, 1)
  let total := taylorLoop fastOffset dt 1 degree initial initial
  (total.1, total.2.1)

/-- Maximum augmented row norm for the parametric affine matrix. -/
def affineAugmentedNorm (fastOffset : ℚ) : ℚ :=
  max (5 / 2) (9 / 4 + |fastOffset|)

/-- Baseline augmented norm retained as a regression-checkable definition. -/
def retainedAugmentedNorm : ℚ := affineAugmentedNorm (1 / 2)

/-- Ratio used by the declared geometric truncation enclosure. -/
def referenceRatio (fastOffset : ℚ) (degree : ℕ) (dt : ℚ) : ℚ :=
  dt * affineAugmentedNorm fastOffset / (degree + 2)

/-- The reference witness's exact rational next-term/geometric-tail formula. -/
def referenceTail (fastOffset : ℚ) (degree : ℕ) (dt slow0 fast0 : ℚ) : ℚ :=
  let z := dt * affineAugmentedNorm fastOffset
  let initialNorm := max (max |slow0| |fast0|) 1
  let next := initialNorm * z ^ (degree + 1) / ((degree + 1).factorial : ℚ)
  next / (1 - referenceRatio fastOffset degree dt)

/-- The two source-declared affine observation readouts. -/
def observeSlow (slow fast : ℚ) : ℚ := 1 / 10 + slow + (1 / 2) * fast
def observeFast (slow fast : ℚ) : ℚ := -1 / 5 + (-1 / 4) * slow + fast

/-- Decisive independent-producer/reference componentwise agreement control. -/
def maxDifference (producerSlow producerFast referenceSlow referenceFast : ℚ) : ℚ :=
  max |producerSlow - referenceSlow| |producerFast - referenceFast|

/-- The numerical content retained by each original producer output. -/
structure ProducerData where
  fastMid : ℚ
  fastFinal : ℚ
  slowNext : ℚ
  defect : ℚ
  trajectoryError : ℚ
  deriving DecidableEq

/-- The numerical content retained by each original reference output. -/
structure ReferenceData where
  slow : ℚ
  fast : ℚ
  tail : ℚ
  deriving DecidableEq

structure Claim where
  producer : ProducerData
  reference : ReferenceData
  deriving DecidableEq

/-- Native validity recomputes all equations for the decoded fast affine offset. -/
def Valid (fastOffset : ℚ) (c : Claim) : Prop :=
  c.producer.fastMid = fastEuler (-2) (-1 / 4) fastOffset 0 0 (1 / 16) ∧
  c.producer.fastFinal = fastEuler (-2) (-1 / 4) fastOffset 0 c.producer.fastMid (1 / 16) ∧
  c.producer.slowNext = slowEuler (-1) (1 / 2) 1 0 c.producer.fastFinal (1 / 8) ∧
  c.producer.defect = affineProducerDefect fastOffset c.producer.slowNext
    c.producer.fastMid c.producer.fastFinal ∧
  c.producer.trajectoryError = retainedProducerTrajectoryError c.producer.defect ∧
  -2 ≤ c.producer.slowNext ∧ c.producer.slowNext ≤ 2 ∧
  -2 ≤ c.producer.fastMid ∧ c.producer.fastMid ≤ 2 ∧
  -2 ≤ c.producer.fastFinal ∧ c.producer.fastFinal ≤ 2 ∧
  retainedProducerGrowth ≤ 100 ∧ c.producer.trajectoryError ≤ 100 ∧
  (c.reference.slow, c.reference.fast) = referenceState fastOffset 8 (1 / 8) 0 0 ∧
  c.reference.tail = referenceTail fastOffset 8 (1 / 8) 0 0 ∧
  referenceRatio fastOffset 8 (1 / 8) < 1 ∧
  maxDifference c.producer.slowNext c.producer.fastFinal
    c.reference.slow c.reference.fast < 1 / 50

def Claim.correct (c : Claim) (fastOffset : ℚ) : Prop := Valid fastOffset c

instance (fastOffset : ℚ) (c : Claim) : Decidable (Valid fastOffset c) := by
  unfold Valid
  infer_instance

/-- Reusable equations for every rational fast offset in the bounded source family. -/
theorem parametric_producer_equations (fastOffset : ℚ) :
    fastEuler (-2) (-1 / 4) fastOffset 0 0 (1 / 16) = fastOffset / 16 ∧
    fastEuler (-2) (-1 / 4) fastOffset 0 (fastOffset / 16) (1 / 16) =
      15 * fastOffset / 128 ∧
    slowEuler (-1) (1 / 2) 1 0 (15 * fastOffset / 128) (1 / 8) =
      1 / 8 + 15 * fastOffset / 2048 := by
  unfold fastEuler slowEuler
  refine ⟨by ring, by ring, by ring⟩

/-- Independently exposed baseline producer equations and a changed-state negative. -/
theorem retained_producer_equations :
    fastEuler (-2) (-1 / 4) (1 / 2) 0 0 (1 / 16) = 1 / 32 ∧
    fastEuler (-2) (-1 / 4) (1 / 2) 0 (1 / 32) (1 / 16) = 15 / 256 ∧
    slowEuler (-1) (1 / 2) 1 0 (15 / 256) (1 / 8) = 527 / 4096 := by
  decide +kernel

theorem changed_producer_witness_rejected :
    fastEuler (-2) (-1 / 4) (1 / 2) 0 0 (1 / 16) ≠ 1 / 7 := by
  decide +kernel

theorem retained_reference_series :
    referenceState (1 / 2) 8 (1 / 8) 0 0 =
      (165127823457703 / 1385384650997760, 74196750133111 / 1385384650997760) := by
  decide +kernel

theorem retained_reference_tail :
    referenceTail (1 / 2) 8 (1 / 8) 0 0 = 2357947691 / 12328815086159265792 := by
  decide +kernel

theorem retained_producer_defect :
    retainedProducerDefect (527 / 4096) (1 / 32) (15 / 256) = 583 / 4096 := by
  decide +kernel

theorem retained_component_difference :
    maxDifference (527 / 4096) (15 / 256)
      (165127823457703 / 1385384650997760) (74196750133111 / 1385384650997760) =
      13118688035417 / 1385384650997760 ∧
    maxDifference (527 / 4096) (15 / 256)
      (165127823457703 / 1385384650997760) (74196750133111 / 1385384650997760) < 1 / 50 := by
  decide +kernel

#print axioms parametric_producer_equations
#print axioms retained_producer_equations
#print axioms changed_producer_witness_rejected
#print axioms retained_reference_series
#print axioms retained_reference_tail
#print axioms retained_producer_defect
#print axioms retained_component_difference

end SciCert.Dynamics.ProducerWitness
