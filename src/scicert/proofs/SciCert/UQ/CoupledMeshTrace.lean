import SciCert.UQ.CoupledHistoryOriginals

/-! Reconstruct each Euler row from the preceding state and error. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open SciCert.Statistics.ContinuousForwardOriginals (Form)
open CoupledHistoryFlow (Law Box addScaled maximum formBound linear inflate)

private abbrev MeshRow := ℚ × ℚ × ℚ × ℚ × ℚ

private def slopes {n d : Nat} (law : Law n d) (node : Vector Form d) : Vector Form d :=
  Vector.ofFn (law.rhs (fun i => node[i.val]))

private def advanceNode {n d : Nat} (h : ℚ) (node velocity : Vector Form d) : Vector Form d :=
  Vector.ofFn fun i : Fin d => addScaled n node[i.val] h velocity[i.val]

private def stageDefect {n d : Nat} (law : Law n d) (box : Box n) (velocity : Vector Form d) : ℚ :=
  maximum (List.ofFn fun i : Fin d =>
    formBound box (linear n (law.matrix i) (fun j => velocity[j.val])) / law.scale i)

/-- Hoist the generator's margin or growth bound out of the time loop. -/
private def errorStep {n d : Nat} (law : Law n d) (h : ℚ) : ℚ → ℚ → ℚ :=
  if law.dissipative then
    let margin := law.margin
    if margin = 0 then fun error defect => error + h^2*defect/2
    else fun error defect => max error (h * defect / margin)
  else
    let growth := law.growth
    fun error defect => inflate error defect growth h

private theorem errorStep_eq {n d : Nat} (law : Law n d) (h error defect : ℚ) :
    errorStep law h error defect = law.advanceError error defect h := by
  cases mode : law.dissipative <;> by_cases zero : law.margin = 0 <;>
    simp [errorStep, Law.advanceError, mode, zero]

private theorem advanceNode_eq {n d : Nat} (law : Law n d) (h : ℚ) (k : Nat) :
    advanceNode (n := n) h (law.nodeVector h k) (slopes law (law.nodeVector h k)) =
      law.nodeVector h (k + 1) := by
  simp [advanceNode, slopes, Law.nodeVector]

private theorem stageDefect_eq {n d : Nat} (law : Law n d) (box : Box n) (h : ℚ) (k : Nat) :
    stageDefect law box (slopes law (law.nodeVector h k)) = law.defect box h k := by
  simp [stageDefect, slopes, Law.defect, Law.derivative, Law.nodes]

private def walk {n d : Nat} (law : Law n d) (box : Box n) (h : ℚ) (nextError : ℚ → ℚ → ℚ) :
    Nat → Vector Form d → ℚ → ℚ → List MeshRow → List MeshRow
  | 0, _, _, _, rows => rows.reverse
  | remaining + 1, node, time, error, rows =>
    let velocity := slopes law node
    let defect := stageDefect law box velocity
    let finish := time + h
    let updated := nextError error defect
    walk law box h nextError remaining (advanceNode (n := n) h node velocity) finish updated
      ((time, finish, defect, error, updated) :: rows)

private def originalRow {n d : Nat} (law : Law n d) (box : Box n) (start h : ℚ) (k : Nat) : MeshRow :=
  (start + (k : ℚ) * h, start + ((k : ℚ) + 1) * h, law.defect box h k,
   law.errors box h k, law.errors box h (k + 1))

/-- At an arbitrary node the rest of the scan appends exactly the corresponding
rows of the original indexed mesh to the already completed prefix. -/
private theorem walk_eq {n d : Nat} (law : Law n d) (box : Box n) (start h : ℚ) (remaining : Nat) :
    ∀ (k : Nat) (rows : List MeshRow),
      walk law box h (errorStep law h) remaining (law.nodeVector h k)
          (start + (k : ℚ) * h) (law.errors box h k) rows =
        rows.reverse ++ (List.range' k remaining).map (originalRow law box start h) := by
  induction remaining with
  | zero => intro k rows; simp [walk]
  | succ remaining ih =>
    intro k rows
    have finish : start + (k : ℚ) * h + h = start + ((k + 1 : Nat) : ℚ) * h := by
      push_cast
      ring
    have updated : errorStep law h (law.errors box h k) (law.defect box h k) =
        law.errors box h (k + 1) := by
      simp only [errorStep_eq, Law.errors]
    have row : (start + (k : ℚ) * h, start + ((k + 1 : Nat) : ℚ) * h, law.defect box h k,
        law.errors box h k, law.errors box h (k + 1)) = originalRow law box start h k := by
      simp only [originalRow, Nat.cast_succ]
    simp only [walk, advanceNode_eq, stageDefect_eq, finish, updated, row, List.range'_succ, List.map_cons]
    rw [ih]
    simp [List.append_assoc]

def World.meshTrace {n : Nat} (w : World n) : List (ℚ × ℚ × ℚ × ℚ × ℚ) :=
  walk w.law w.box w.h (errorStep w.law w.h) w.steps (Vector.ofFn w.law.initial) w.start 0 []

theorem World.meshTrace_eq {n : Nat} (w : World n) : w.meshTrace = w.mesh := by
  simpa only [World.meshTrace, World.mesh, Law.nodeVector, Law.errors, Nat.cast_zero, zero_mul,
    add_zero, List.reverse_nil, List.nil_append, List.range_eq_range', originalRow] using
    walk_eq w.law w.box w.start w.h w.steps 0 []

#print axioms World.meshTrace_eq
end SciCert.UQ.CoupledHistoryOriginals
