import SciCert.UQ.CoupledStratigraphicAttainment

/-! Model-conditional attribution to an additional dated control. A unique
survivor in the selected pair requires two witnessed original fits, a witnessed
follow-up fit for the survivor and exclusion of its rival on every dated cell. -/
namespace SciCert.UQ.CoupledStratigraphicDiscrimination

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (label?)
open StratigraphicOriginals (Phase)
open CoupledStratigraphicOriginals (Reconstruction CellWorld)
open CoupledStratigraphicAttainment (FitReport FitInterpretation namedCase)

structure Alternative where
  archive : String
  world : String
  deriving DecidableEq

structure Pair where
  first : Alternative
  second : Alternative
  deriving DecidableEq

def Alternative.read (v : Value) : Option Alternative := do
  let fields ← object? ["archive","world"] v
  let archive ← label? (← field? fields "archive")
  let world ← label? (← field? fields "world")
  return ⟨archive,world⟩

def Pair.read (request : Value) : Option Pair := do
  let .object fields := request | none
  literal? "scicert-stratigraphic-history-set-request/5" (← field? fields "format")
  let [a,b] ← array? Alternative.read (← field? fields "heldout_discrimination") | none
  guard (a ≠ b)
  return ⟨a,b⟩

def Alternative.registered (a : Alternative) (s : Reconstruction) : Bool :=
  s.archives.any fun mode => mode.name == a.archive && mode.worlds.any (fun w => w.1 == a.world)

def Pair.registered (p : Pair) (study : Option Reconstruction) : Bool :=
  (study.map (fun s => p.first.registered s && p.second.registered s)).getD false

/-- A common assignment and one trajectory fit the original dated support
and every original reading in the named world. -/
def Possible (a : Alternative) (phase : Phase) (xs : List CellWorld) : Prop :=
  ∃ e ∈ xs, namedCase a.archive a.world e ∧ ∃ y, e.realizable phase y

inductive State where
  | attained | excluded | unresolved
  deriving DecidableEq

def fromFit (r : FitReport) : State :=
  if r.attained = [] then
    if r.possible = [] then .excluded else .unresolved
  else .attained

def State.Sound (s : State) (a : Alternative) (phase : Phase) (xs : List CellWorld) : Prop :=
  match s with
  | .attained => Possible a phase xs
  | .excluded => ¬ Possible a phase xs
  | .unresolved => True

theorem fromFit_sound {a : Alternative} {phase xs r}
    (h : FitInterpretation phase xs a.archive a.world r) :
    (fromFit r).Sound a phase xs := by
  cases seen : r.attained with
  | nil =>
    by_cases empty : r.possible = []
    · have excluded : ¬ Possible a phase xs := by
        rintro ⟨e,member,named,y,possible⟩
        exact h.excluded empty e member named y possible
      simpa [fromFit,seen,empty,State.Sound] using excluded
    · simp [fromFit,seen,empty,State.Sound]
  | cons cell rest =>
    have member : cell ∈ r.attained := by simp [seen]
    obtain ⟨e,used,named,_,realizes⟩ := h.attained cell member
    simpa [fromFit,seen,State.Sound] using
      (show Possible a phase xs from ⟨e,used,named,realizes⟩)

def Pair.Evidence (p : Pair) (phase : Phase) (cases : List CellWorld) (states : State × State) : Prop :=
  states.1.Sound p.first phase cases ∧ states.2.Sound p.second phase cases

theorem Pair.evidence {p : Pair} {phase xs left right}
    (a : FitInterpretation phase xs p.first.archive p.first.world left)
    (b : FitInterpretation phase xs p.second.archive p.second.world right) :
    p.Evidence phase xs (fromFit left,fromFit right) :=
  ⟨fromFit_sound a,fromFit_sound b⟩

inductive Verdict where
  | firstRetained | secondRetained | bothRetained | bothExcluded | baselineExcluded | unresolved
  deriving DecidableEq

def verdict : State × State → State × State → Verdict
  | (.excluded,_), _ => .baselineExcluded
  | (_,.excluded), _ => .baselineExcluded
  | (.attained,.attained), (.attained,.excluded) => .firstRetained
  | (.attained,.attained), (.excluded,.attained) => .secondRetained
  | (.attained,.attained), (.attained,.attained) => .bothRetained
  | (.attained,.attained), (.excluded,.excluded) => .bothExcluded
  | _, _ => .unresolved

def Verdict.Sound (v : Verdict) (p : Pair) (fitted heldout : List CellWorld) : Prop :=
  let fit := p.Evidence .conditioned fitted (.attained,.attained)
  match v with
  | .firstRetained => fit ∧ p.Evidence .withheld heldout (.attained,.excluded)
  | .secondRetained => fit ∧ p.Evidence .withheld heldout (.excluded,.attained)
  | .bothRetained => fit ∧ p.Evidence .withheld heldout (.attained,.attained)
  | .bothExcluded => fit ∧ p.Evidence .withheld heldout (.excluded,.excluded)
  | .baselineExcluded => ¬ Possible p.first .conditioned fitted ∨ ¬ Possible p.second .conditioned fitted
  | .unresolved => True

theorem verdict_sound {p : Pair} {fitted heldout : List CellWorld} {before after : State × State}
    (fit : p.Evidence .conditioned fitted before) (update : p.Evidence .withheld heldout after) :
    (verdict before after).Sound p fitted heldout := by
  rcases before with ⟨left,right⟩
  rcases after with ⟨left',right'⟩
  rcases fit with ⟨fitLeft,fitRight⟩
  rcases update with ⟨updateLeft,updateRight⟩
  cases left <;> cases right <;> cases left' <;> cases right' <;>
    simp_all [verdict, Verdict.Sound, Pair.Evidence, State.Sound]

#print axioms fromFit_sound
#print axioms Pair.evidence
#print axioms verdict_sound
end SciCert.UQ.CoupledStratigraphicDiscrimination
