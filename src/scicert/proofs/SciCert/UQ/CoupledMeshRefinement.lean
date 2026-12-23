import SciCert.UQ.CoupledCalibrationSensitivity
import SciCert.UQ.ProxyDiscrimination

/-! Two registered meshes constrain the same original continuum solution.
Intersect the outer target sets within each named world before taking their
union across worlds. Either mesh can supply a physical attainment witness. -/
namespace SciCert.UQ.CoupledMeshRefinement

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineProjection (Interval covers normalize)
open CoupledHistoryOriginals (World)

private def childRequest (pin target : String) (steps : Nat) : Value :=
  .object [("format",.string "scicert-coupled-history-set-request/2"),("model_digest",.string pin),
    ("steps",.integer (Int.ofNat steps)),("target_id",.string target)]

/-- Canonical child requests for the same original calibrated wrapper and target.
The fine mesh subdivides every coarse step into equally many fine steps. -/
def requests (req : Value) (pin target : String) : Option (Value × Value) := do
  let fields ← object? ["format","model_digest","target_id","coarse_steps","fine_steps"] req
  literal? "scicert-refined-coupled-history-set-request/1" (← field? fields "format")
  literal? pin (← field? fields "model_digest")
  literal? target (← field? fields "target_id")
  guard (Measures.digestSyntax pin && AffineMeasurementOriginals.named target)
  let coarse ← natural? 4096 (← field? fields "coarse_steps")
  let fine ← natural? 4096 (← field? fields "fine_steps")
  guard (0 < coarse ∧ coarse < fine ∧ fine % coarse = 0)
  return (childRequest pin target coarse,childRequest pin target fine)

structure Bounds where
  lower : List Interval
  upper : List Interval
  deriving DecidableEq

def combine (coarse fine : Bounds) : Bounds :=
  ⟨normalize (coarse.lower ++ fine.lower),CalibratedSensitivity.meet coarse.upper fine.upper⟩

def physical {n : Nat} (world : Option (World n)) (fit : Bool) (y : ℝ) : Prop :=
  ∃ w, world = some w ∧ w.realizable fit y

def Brackets (p : ℝ → Prop) (b : Bounds) : Prop :=
  (∀ y, covers y b.lower → p y) ∧ (∀ y, p y → covers y b.upper)

/-- A strict change has a rational witness even when the two hulls share endpoints. -/
def checkChange (included excluded : List Interval) : Option ℚ → Bool
  | none => decide (included = excluded)
  | some q => decide (ProxyDiscrimination.contains q included = true ∧
                      ProxyDiscrimination.contains q excluded = false)

def changeMeaning (original : ℝ → Prop) (included excluded : List Interval) : Option ℚ → Prop
  | none => included = excluded
  | some q => original (q : ℝ) ∧ covers (q : ℝ) included ∧ ¬ covers (q : ℝ) excluded

theorem change_sound (original : ℝ → Prop) (included excluded : List Interval) (witness : Option ℚ)
    (certify : ∀ y, covers y included → ¬ covers y excluded → original y)
    (checked : checkChange included excluded witness = true) :
    changeMeaning original included excluded witness := by
  cases witness with
  | none => exact (show included = excluded from of_decide_eq_true checked)
  | some q =>
    obtain ⟨hit,miss⟩ : ProxyDiscrimination.contains q included = true ∧
        ProxyDiscrimination.contains q excluded = false := of_decide_eq_true checked
    have yes := ProxyDiscrimination.contains_sound hit
    have no : ¬ covers (q : ℝ) excluded := by
      intro h
      have member := (ProxyDiscrimination.contains_iff q excluded).mpr h
      simp [miss] at member
    exact ⟨certify q yes no,yes,no⟩

private theorem covers_append (y : ℝ) (a b : List Interval) :
    covers y (a ++ b) ↔ covers y a ∨ covers y b := by
  induction a with
  | nil => simp [covers]
  | cons x xs ih => simp only [List.cons_append,covers,ih,or_assoc]

theorem paired {n : Nat} {a b : Option (World n)} (same : CoupledCalibrationSensitivity.aligned a b = true)
    (fit : Bool) (coarse fine : Bounds)
    (hc : Brackets (physical a fit) coarse) (hf : Brackets (physical b fit) fine) :
    Brackets (physical a fit) (combine coarse fine) := by
  constructor
  · intro y belongs
    have inner : covers y (normalize (coarse.lower ++ fine.lower)) := belongs
    rcases (covers_append y _ _).mp ((AffineProjection.covers_normalize y _).mp inner) with left | right
    · exact hc.1 y left
    · exact (CoupledCalibrationSensitivity.aligned_realizable same fit y).mpr (hf.1 y right)
  · intro y existsOriginal
    exact (CalibratedSensitivity.covers_meet y coarse.upper fine.upper).mpr
      ⟨hc.2 y existsOriginal,hf.2 y ((CoupledCalibrationSensitivity.aligned_realizable same fit y).mp existsOriginal)⟩

/-- A physical fit from a mesh is an existence witness even if the numerical
inner interval construction could certify no nonempty target interval. -/
theorem paired_inhabited {n : Nat} {a b : Option (World n)} (same : CoupledCalibrationSensitivity.aligned a b = true)
    (fit : Bool) (either : (∃ y, physical a fit y) ∨ (∃ y, physical b fit y)) :
    ∃ y, physical a fit y := by
  rcases either with already | ⟨y,witness⟩
  · exact already
  · exact ⟨y,(CoupledCalibrationSensitivity.aligned_realizable same fit y).mpr witness⟩

structure Named where
  name : String
  physical : ℝ → Prop
  bounds : Bounds

def possible (rows : List Named) (y : ℝ) : Prop := ∃ r ∈ rows, r.physical y

private def side (rows : List Named) (pick : Bounds → List Interval) : List CalibratedWorldUnion.World :=
  rows.map fun r => ⟨r.name,r.physical,pick r.bounds⟩

def aggregate (rows : List Named) : Bounds :=
  ⟨CalibratedWorldUnion.intervals (side rows Bounds.lower),CalibratedWorldUnion.intervals (side rows Bounds.upper)⟩

private theorem side_covers (rows : List Named) (pick : Bounds → List Interval) (y : ℝ) :
    covers y (CalibratedWorldUnion.intervals (side rows pick)) ↔ ∃ r ∈ rows, covers y (pick r.bounds) := by
  rw [CalibratedWorldUnion.covers_intervals]
  constructor
  · rintro ⟨w,hw,hy⟩
    unfold side at hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact ⟨r,hr,hy⟩
  · rintro ⟨r,hr,hy⟩
    exact ⟨⟨r.name,r.physical,pick r.bounds⟩,List.mem_map.mpr ⟨r,hr,rfl⟩,hy⟩

theorem aggregate_sound (rows : List Named) (each : ∀ r ∈ rows, Brackets r.physical r.bounds) :
    Brackets (possible rows) (aggregate rows) := by
  constructor
  · intro y hy
    obtain ⟨r,hr,inside⟩ := (side_covers rows Bounds.lower y).mp hy
    exact ⟨r,hr,(each r hr).1 y inside⟩
  · rintro y ⟨r,hr,witness⟩
    exact (side_covers rows Bounds.upper y).mpr ⟨r,hr,(each r hr).2 y witness⟩

def Every (q : Named → Prop) : List Named → Prop
  | [] => True
  | r :: rows => q r ∧ Every q rows

private theorem Every.member {q rows} (allRows : Every q rows) {r : Named} (member : r ∈ rows) : q r := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact allRows.1
    · exact ih allRows.2 later

theorem aggregate_checked (rows : List Named) (allRows : Every (fun r => Brackets r.physical r.bounds) rows) :
    Brackets (possible rows) (aggregate rows) :=
  aggregate_sound rows (fun _ member => Every.member allRows member)

theorem empty_range {p : ℝ → Prop} {b : Bounds} (h : Brackets p b) (empty : b.upper = []) :
    ¬ ∃ y, p y := by
  rintro ⟨y,hy⟩
  simpa only [empty,covers] using h.2 y hy

theorem exact_range {p : ℝ → Prop} {b : Bounds} (h : Brackets p b) (same : b.lower = b.upper) (y : ℝ) :
    p y ↔ covers y b.upper := by
  refine ⟨h.2 y,?_⟩
  intro inUpper
  exact h.1 y (by simpa only [same] using inUpper)

theorem named_inhabited (rows : List Named) (r : Named) (member : r ∈ rows) (witness : ∃ y, r.physical y) :
    ∃ y, possible rows y := by
  obtain ⟨y,hy⟩ := witness
  exact ⟨y,r,member,hy⟩

/-- A witness flag comes from physical attainment, independently of whether
the sufficient inner interval construction returns a nonempty bracket. -/
def fitStatus (witness : Bool) (b : Bounds) : String :=
  if witness then "inhabited" else if b.upper = [] then "excluded" else "unresolved"

def kind (b : Bounds) : String :=
  if b.upper = [] then "empty-world-class"
  else if b.lower = b.upper then "exact-attainable-set" else "outer-enclosure"

theorem kind_exact_iff (b : Bounds) :
    kind b = "exact-attainable-set" ↔ b.upper ≠ [] ∧ b.lower = b.upper := by
  by_cases empty : b.upper = []
  · simp [kind,empty]
  · by_cases equal : b.lower = b.upper <;> simp [kind,empty,equal]

theorem kind_exact_sound {p : ℝ → Prop} {b : Bounds} (h : Brackets p b)
    (reported : kind b = "exact-attainable-set") (y : ℝ) : p y ↔ covers y b.upper :=
  exact_range h ((kind_exact_iff b).mp reported).2 y

theorem fit_status_sound {p : ℝ → Prop} {b : Bounds} (h : Brackets p b) (witness : Bool)
    (hw : witness = true → ∃ y, p y) :
    (fitStatus witness b = "inhabited" → ∃ y, p y) ∧
    (fitStatus witness b = "excluded" → ¬ ∃ y, p y) := by
  cases witness with
  | true => simp [fitStatus,hw rfl]
  | false =>
    by_cases empty : b.upper = []
    · simp [fitStatus,empty,empty_range h empty]
    · simp [fitStatus,empty]

#print axioms paired
#print axioms change_sound
#print axioms paired_inhabited
#print axioms aggregate_sound
#print axioms aggregate_checked
#print axioms empty_range
#print axioms exact_range
#print axioms kind_exact_sound
#print axioms named_inhabited
#print axioms fit_status_sound
end SciCert.UQ.CoupledMeshRefinement
