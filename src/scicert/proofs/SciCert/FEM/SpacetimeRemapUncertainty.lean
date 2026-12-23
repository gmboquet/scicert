import SciCert.FEM.SpacetimeOverlaySource
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! Shared donor-mean and subcell error for exact space-time remaps. Coefficients
are signed and share the same donor partition across receiving functionals. -/
namespace SciCert.FEM.SpacetimeRemapUncertainty

open SciCert.FEM.SpacetimeOverlaySource

abbrev Band := Rat × Rat
abbrev Coefficients := List (String × Rat)

structure DonorValue where
  name : String
  center : Rat
  deviation : Rat

structure ErrorChannel where
  name : String
  kind : String
  amplitudes : Coefficients

structure Response where
  kind : String
  signed : Rat
  deriving DecidableEq

structure DonorResponse where
  name : String
  mean : Rat
  subcell : Rat
  deriving DecidableEq

private def measure (intensive : Bool) (cell : Support) : Rat :=
  if intensive then cell.volume else cell.time.2 - cell.time.1

private def median? (volume accumulated : Rat) : List (Rat × Rat) → Option Rat
  | [] => none
  | (coefficient, amount) :: rest =>
    let total := accumulated + amount
    if volume ≤ 2 * total then some coefficient else median? volume total rest

def admissiblePieceVolumes (volume : Rat) (pieces : List (Rat × Rat)) : Prop :=
  0 < volume ∧ pieces.all (fun p => decide (0 < p.2)) ∧ (pieces.map Prod.snd).sum = volume

instance (volume : Rat) (pieces : List (Rat × Rat)) : Decidable (admissiblePieceVolumes volume pieces) := by
  unfold admissiblePieceVolumes
  infer_instance

def supportCenter? (volume : Rat) (pieces : List (Rat × Rat)) : Option Rat :=
  if admissiblePieceVolumes volume pieces then
    let ordered := pieces.stableSort (fun a b => decide (a.1 ≤ b.1))
    median? volume 0 ordered
  else none

def supportAt (center : Rat) (pieces : List (Rat × Rat)) : Rat :=
  (pieces.map fun (q, w) => w * abs (q - center)).sum

/-- Center one donor's coefficient by its volume-weighted median. A constant
offset pairs to zero against a perturbation with zero donor integral. -/
def zeroIntegralSupport (volume : Rat) (pieces : List (Rat × Rat)) : Option Rat :=
  (supportCenter? volume pieces).map fun center => supportAt center pieces

structure SubcellPiece where
  receiverCoefficient : Rat
  volume : Rat
  deviation : Rat

def donorIntegral (pieces : List SubcellPiece) : Rat :=
  (pieces.map fun p => p.volume * p.deviation).sum

def weightedIntegral (pieces : List SubcellPiece) : Rat :=
  (pieces.map fun p => p.receiverCoefficient * p.volume * p.deviation).sum

private def centeredIntegral (center : Rat) (pieces : List SubcellPiece) : Rat :=
  (pieces.map fun p => (p.receiverCoefficient - center) * p.volume * p.deviation).sum

private def pieceVolumes (pieces : List SubcellPiece) : List (Rat × Rat) :=
  pieces.map fun p => (p.receiverCoefficient, p.volume)

private theorem subtractCenter (center : Rat) (pieces : List SubcellPiece) :
    weightedIntegral pieces = centeredIntegral center pieces + center * donorIntegral pieces := by
  induction pieces with
  | nil => simp [weightedIntegral, centeredIntegral, donorIntegral]
  | cons piece rest ih =>
    simp only [weightedIntegral, centeredIntegral, donorIntegral, List.map_cons, List.sum_cons] at *
    rw [ih]
    ring

private theorem centeredIntegralBound (center : Rat) (pieces : List SubcellPiece)
    (admissible : ∀ p ∈ pieces, 0 ≤ p.volume ∧ abs p.deviation ≤ 1) :
    abs (centeredIntegral center pieces) ≤ supportAt center (pieceVolumes pieces) := by
  induction pieces with
  | nil => simp [centeredIntegral, supportAt, pieceVolumes]
  | cons piece rest ih =>
    have hp := admissible piece (by simp)
    have tail := ih (fun p hm => admissible p (by simp [hm]))
    have head : abs ((piece.receiverCoefficient - center) * piece.volume * piece.deviation) ≤
        piece.volume * abs (piece.receiverCoefficient - center) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp.1, mul_comm (abs (piece.receiverCoefficient - center)) piece.volume]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2
        (mul_nonneg hp.1 (abs_nonneg (piece.receiverCoefficient - center)))
    simpa only [centeredIntegral, supportAt, pieceVolumes, List.map_cons, List.sum_cons] using
      (abs_add_le _ _).trans (add_le_add head tail)

/-- The returned support bounds every admissible variation with zero total
donor integral. Each deviation is the average on a receiver-overlap piece. -/
theorem zeroIntegralSupport_sound (volume bound : Rat) (pieces : List SubcellPiece)
    (admissible : ∀ p ∈ pieces, 0 ≤ p.volume ∧ abs p.deviation ≤ 1)
    (conserved : donorIntegral pieces = 0)
    (computed : zeroIntegralSupport volume (pieceVolumes pieces) = some bound) :
    abs (weightedIntegral pieces) ≤ bound := by
  cases chosen : supportCenter? volume (pieceVolumes pieces) with
  | none => simp [zeroIntegralSupport, chosen] at computed
  | some center =>
    have evidence : supportAt center (pieceVolumes pieces) = bound := by
      simpa [zeroIntegralSupport, chosen] using computed
    rw [subtractCenter center pieces, conserved, mul_zero, add_zero, ← evidence]
    exact centeredIntegralBound center pieces admissible


def receiverCoefficients (geometry : Projection) (intensive : Bool) (weights : Coefficients) : Coefficients :=
  geometry.receivers.map fun cell =>
    (cell.name, (weights.lookup cell.name).getD 0 / measure intensive cell)

def donorOverlapRows (geometry : Projection) (name : String) : List Weight :=
  geometry.weights.filter (fun row => row.source == name)

def overlapPiece? (normalized : Coefficients) (row : Weight) : Option (Rat × Rat) := do
  let coefficient ← normalized.lookup row.destination
  return (coefficient, row.volume)

def donorPieces? (geometry : Projection) (normalized : Coefficients) (name : String) :
    Option (List (Rat × Rat)) :=
  (donorOverlapRows geometry name).mapM (overlapPiece? normalized)

def donorResponse? (geometry : Projection) (normalized : Coefficients) (intensive : Bool)
    (donor : Support) : Option DonorResponse := do
  let pieces ← donorPieces? geometry normalized donor.name
  let weighted := (pieces.map fun (q, w) => q * w).sum
  let subcell ← zeroIntegralSupport donor.volume pieces
  return ⟨donor.name, weighted * measure intensive donor / donor.volume, subcell⟩

def donorResponses? (geometry : Projection) (intensive : Bool) (weights : Coefficients) :
    Option (List DonorResponse) :=
  geometry.donors.mapM (donorResponse? geometry (receiverCoefficients geometry intensive weights) intensive)

def projectChannel? (donors : List DonorResponse) (channel : ErrorChannel) : Option Response := do
  let contributions ← channel.amplitudes.mapM fun (name, amplitude) => do
    let donor ← donors.find? (fun row => row.name == name)
    return donor.mean * amplitude
  return ⟨channel.kind, contributions.sum⟩

structure ModeArithmetic where
  mapped : Rat
  subcell : Rat
  deriving DecidableEq

def modeContribution? (donors : List DonorResponse) (value : DonorValue) : Option (Rat × Rat) := do
  let donor ← donors.find? (fun row => row.name == value.name)
  return (donor.mean * value.center, donor.subcell * value.deviation)

def projectMode? (donors : List DonorResponse) (values : List DonorValue) :
    Option ModeArithmetic := do
  let contributions ← values.mapM (modeContribution? donors)
  return ⟨(contributions.map Prod.fst).sum, (contributions.map Prod.snd).sum⟩

def mappedBand (mode : ModeArithmetic) (meanRadius : Rat) : Band :=
  let radius := meanRadius + mode.subcell
  (mode.mapped - radius, mode.mapped + radius)

def errorBand (candidate : Rat) (band : Band) : Band :=
  (max 0 (max (band.1 - candidate) (candidate - band.2)),
    max (abs (band.1 - candidate)) (abs (band.2 - candidate)))

def decision (tolerance : Rat) (error : Band) : String :=
  if error.2 ≤ tolerance then "WITHIN_TOLERANCE"
  else if tolerance < error.1 then "OUTSIDE_TOLERANCE"
  else "OPEN"

def bandLowerLE (a b : Band) : Bool :=
  decide (a.1 ≤ b.1)

def insertBand (prior : List Band) (next : Band) : List Band :=
  match prior with
  | [] => [next]
  | current :: earlier =>
    if next.1 ≤ current.2 then (current.1, max current.2 next.2) :: earlier
    else next :: prior

def unionBands (bands : List Band) : List Band :=
  ((bands.stableSort bandLowerLE).foldl insertBand []).reverse

/-- A signed bias shared by two donors cancels whenever the donor sensitivities
are opposite. Keep the signed response before taking an absolute radius. -/
theorem oppositeDonorResponses (s a : Rat) : s * a + (-s) * a = 0 := by
  rw [neg_mul, add_neg_cancel]

#print axioms oppositeDonorResponses
#print axioms zeroIntegralSupport_sound
end SciCert.FEM.SpacetimeRemapUncertainty
