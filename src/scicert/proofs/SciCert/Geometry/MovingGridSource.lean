import SciCert.Geometry.MovingGrid

namespace SciCert.Geometry.MovingGrid.Source
open SciCert.Wire SciCert.Wire.Fields

abbrev Arguments := List (String × Bytes)
def ascii (s : String) : Bytes := s.toUTF8.data.toList

def letter (b : UInt8) := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95
def digit (b : UInt8) := 48 ≤ b && b ≤ 57
def identifier (s : String) := match ascii s with
  | [] => false
  | b::rest => letter b && rest.all (fun x => letter x || digit x)
def moduleParts (first : Bool) : Bytes → Bool
  | [] => !first
  | b::bs =>
    if first then letter b && moduleParts false bs
    else if b == 46 then moduleParts true bs
    else (letter b || digit b) && moduleParts false bs
def validNames (name version binding : String) :=
  moduleParts true (ascii name) && identifier binding && !(ascii version).isEmpty &&
  (ascii version).all (fun x => letter x || digit x || x == 45 || x == 46)

def formalNames := ["source_grid_digest", "destination_grid_digest", "source_field_digest", "candidate_digest",
  "quantity", "representation", "target", "unit", "window", "maximum_absolute_error"]

def decodeArg {α : Type} (parser : Value → Option α) (raw : Bytes) := decodeBytes parser raw wireLimits

def argumentMatches (q : Request) (arg : String × Bytes) : Bool :=
  match arg.1 with
  | "source_grid_digest" => decodeArg txt arg.2 == some q.src
  | "destination_grid_digest" => decodeArg txt arg.2 == some q.dst
  | "source_field_digest" => decodeArg txt arg.2 == some q.field
  | "candidate_digest" => decodeArg txt arg.2 == some q.cand
  | "quantity" => decodeArg txt arg.2 == some q.basis.quantity
  | "representation" => decodeArg txt arg.2 == some q.basis.rep
  | "target" => decodeArg txt arg.2 == some q.target
  | "unit" => decodeArg dim arg.2 == some q.basis.axes
  | "window" => decodeArg qs arg.2 == some q.basis.window
  | "maximum_absolute_error" => decodeArg rq arg.2 == some q.tolerance
  | _ => false

def encodeArgs : Arguments → Bytes
  | [] => []
  | (n,b)::rest => ascii n ++ [61] ++ b ++ (if rest.isEmpty then [] else [44,32]) ++ encodeArgs rest

def encode (name version binding : String) (hasResult : Bool) (args : Arguments) : Bytes :=
  ascii "language \"1.0\"; module " ++ ascii name ++ ascii " version \"" ++ ascii version ++ ascii "\";\n" ++
  (if hasResult then ascii "let result = 0;\n" else []) ++ ascii "inference " ++ ascii binding ++
  ascii " { definition = moving_grid_transfer(" ++ encodeArgs args ++ ascii "); }"

structure Originals where
  declaration : Bytes
  request : Bytes
  donor : Bytes
  recipient : Bytes
  field : Bytes
  candidate : Bytes

/-- SHA-256 computation is a host obligation. Both grids, values, candidate
    and request are independently decoded from their original wire bytes here. -/
def evaluate (name version binding : String) (hasResult : Bool) (args : Arguments)
    (o : Originals) : Option Results := do
  let q ← decodeBytes request? o.request wireLimits
  guard (validNames name version binding && o.declaration == encode name version binding hasResult args &&
         decide (List.Perm (args.map Prod.fst) formalNames) && args.all (argumentMatches q))
  let s ← decodeBytes grid? o.donor wireLimits
  let d ← decodeBytes grid? o.recipient wireLimits
  let f ← decodeBytes (field?ₘ q) o.field wireLimits
  let c ← decodeBytes (candidate? q) o.candidate wireLimits
  remap q s d f c

def originalGeometry (o : Originals) : Option Geometry := do
  geometry? (← decodeBytes grid? o.donor wireLimits) (← decodeBytes grid? o.recipient wireLimits)

theorem original_integrals {o : Originals} {weights : List ℚ}
    (observed : (originalGeometry o).map Geometry.areas = some weights) :
    (originalGeometry o).map Geometry.integrals = some (weights.map (fun (q : ℚ) => (q:ℝ))) := by
  cases h : originalGeometry o with
  | none => simp [h] at observed
  | some g =>
    have same : g.areas = weights := by simpa [h] using observed
    simp [Geometry.integrals_eq_areas,same]

#print axioms original_integrals
end SciCert.Geometry.MovingGrid.Source
