import SciCert.Wire.Fields
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace SciCert.Geometry.MovingGrid
open SciCert.Wire SciCert.Wire.Fields

abbrev Bytes := List UInt8
abbrev Fields := List (String × Value)
-- Match the shared moving-grid wire policy in evidence/vector_observations.py.
def wireLimits : Limits := ⟨250000,20,20000,512⟩
def txt : Value → Option String | .string s => some s | _ => none
def dim : Value → Option (List Int) := fun v => do
  let xs ← array? (fun z => match z with | .integer i => if -127 ≤ i && i ≤ 127 then some i else none | _ => none) v
  guard (xs.length == 7)
  return xs
def rq := rational? 64
def qs := array? rq

structure Common where
  quantity : String
  rep : String
  axes : List Int
  window : List ℚ
  deriving DecidableEq, Repr

def intensive := "space-time-mean-intensity"
def extensive := "time-mean-extensive-amount"
def common (f : Fields) : Option Common := do
  literal? "eulerian-common-time-window" (← field? f "time_meaning")
  let r ← txt (← field? f "representation")
  guard (r == intensive || r == extensive)
  let w ← qs (← field? f "window")
  let [a,b] := w | none
  guard (a < b)
  return ⟨← txt (← field? f "quantity"),r,← dim (← field? f "unit"),w⟩

structure Request where
  basis : Common
  src : String
  dst : String
  field : String
  cand : String
  target : String
  tolerance : ℚ
  deriving DecidableEq, Repr

def request? (v : Value) : Option Request := do
  let f ← object? ["format","source_grid","destination_grid","field","candidate","quantity","target","unit",
                    "maximum_absolute_error","representation","time_meaning","window"] v
  literal? "scicert-moving-grid-transfer-request/1" (← field? f "format")
  let tolerance ← rq (← field? f "maximum_absolute_error")
  guard (0 ≤ tolerance)
  return ⟨← common f,← txt (← field? f "source_grid"),← txt (← field? f "destination_grid"),
    ← txt (← field? f "field"),← txt (← field? f "candidate"),← txt (← field? f "target"),tolerance⟩

structure Grid where
  frame : String
  datum : String
  axes : List String
  times : List ℚ
  x : List (List ℚ)
  y : List (List ℚ)
  cells : List (List String)
  deriving DecidableEq, Repr

def grid? (v : Value) : Option Grid := do
  let f ← object? ["format","frame","axes","time_datum","space_unit","time_unit","motion","times","x_edges","y_edges","cells"] v
  literal? "scicert-moving-cartesian-grid/1" (← field? f "format")
  literal? "m" (← field? f "space_unit")
  literal? "s" (← field? f "time_unit")
  literal? "piecewise-affine-cartesian-edges" (← field? f "motion")
  let axes ← array? txt (← field? f "axes")
  guard (axes.length == 2 && axes.Nodup)
  return ⟨← txt (← field? f "frame"),← txt (← field? f "time_datum"),axes,← qs (← field? f "times"),
    ← array? qs (← field? f "x_edges"),← array? qs (← field? f "y_edges"),← array? (array? txt) (← field? f "cells")⟩

def field?ₘ (q : Request) (v : Value) : Option (List (String × ℚ)) := do
  let f ← object? ["format","source_grid","reconstruction","density_unit","rows","quantity","representation","time_meaning","window","unit"] v
  literal? "scicert-moving-grid-field/1" (← field? f "format")
  literal? "piecewise-constant-on-moving-cells" (← field? f "reconstruction")
  literal? q.src (← field? f "source_grid")
  guard ((← common f) == q.basis)
  let density ← dim (← field? f "density_unit")
  let a::rest := q.basis.axes | none
  guard (density == (if q.basis.rep == intensive then a else a-2)::rest)
  array? (fun row => do
    let r ← object? ["cell","value","density_deviation"] row
    guard ((← rq (← field? r "density_deviation")) == 0)
    return (← txt (← field? r "cell"),← rq (← field? r "value"))) (← field? f "rows")

def candidate? (q : Request) (v : Value) : Option (List (String × ℚ)) := do
  let f ← object? ["format","destination_grid","source_field","rows","quantity","representation","time_meaning","window","unit"] v
  literal? "scicert-moving-grid-transfer-output/1" (← field? f "format")
  literal? q.dst (← field? f "destination_grid")
  literal? q.field (← field? f "source_field")
  guard ((← common f) == q.basis)
  array? (fun row => do
    let r ← object? ["cell","value"] row
    return (← txt (← field? r "cell"),← rq (← field? r "value"))) (← field? f "rows")

structure Rect where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ
  deriving DecidableEq, Repr

def area (r : Rect) := (r.x1-r.x0)*(r.y1-r.y0)
def width (a b c d : ℚ) := max 0 (min b d - max a c)
def overlap (r s : Rect) := width r.x0 r.x1 s.x0 s.x1 * width r.y0 r.y1 s.y0 s.y1
def strips (edges : List ℚ) := edges.zip edges.tail

structure Axis where
  initial : List ℚ
  lower : ℚ
  upper : ℚ
  scale : ℚ
  shift : ℚ
  deriving DecidableEq, Repr

def axis? (rows : List (List ℚ)) : Option Axis := do
  let [a,b] := rows | none
  guard (2 ≤ a.length && a.length ≤ 17 && a.length == b.length && a.Pairwise (· < ·) && b.Pairwise (· < ·))
  let lo ← a.head?; let hi ← a.getLast?
  let u ← b.head?; let v ← b.getLast?
  let scale := (v-u)/(hi-lo)
  let shift := u-scale*lo
  guard (0 < scale && b == a.map (fun x => scale*x+shift))
  return ⟨a,lo,hi,scale,shift⟩

def compatible (a b : Axis) := a.lower == b.lower && a.upper == b.upper &&
  a.scale == b.scale && a.shift == b.shift

def rects? (x y : Axis) (g : Grid) : Option (List (String × Rect)) := do
  let ys := strips y.initial
  let xs := strips x.initial
  guard (g.cells.length == ys.length && g.cells.all (fun row => row.length == xs.length) &&
    g.cells.flatten.Nodup && g.cells.flatten.length ≤ 64)
  return (g.cells.zip ys).flatMap (fun (row,(lo,hi)) =>
    (row.zip xs).map (fun (name,(a,b)) => (name,⟨a,b,lo,hi⟩)))

/-- Moving-face widths transform at every instant by the common positive scale. -/
theorem width_affine (a b c d s h : ℚ) (hs : 0 < s) :
    width (s*a+h) (s*b+h) (s*c+h) (s*d+h) = s * width a b c d := by
  unfold width
  rw [min_add_add_right, max_add_add_right, ←mul_min_of_nonneg _ _ hs.le, ←mul_max_of_nonneg _ _ hs.le]
  have eqn : s * min b d + h - (s * max a c + h) = s * (min b d - max a c) := by ring
  rw [eqn,mul_max_of_nonneg _ _ hs.le,mul_zero]


def meanJac (x y : ℚ) := (2+x+y+2*x*y)/6

/-- Exact time mean of the area factor for the original piecewise-affine motion,
    with normalized time u in [0,1]. The arbitrary translation drops out. -/
theorem meanJac_integral (x y : ℚ) :
    (∫ u in (0:ℝ)..1, (1 + u*((x:ℝ)-1))*(1 + u*((y:ℝ)-1))) = (meanJac x y : ℝ) := by
  have h : (fun u : ℝ => (1+u*((x:ℝ)-1))*(1+u*((y:ℝ)-1))) =
      fun u : ℝ => (1 + u*((x:ℝ)+(y:ℝ)-2)) + u^2*(((x:ℝ)-1)*((y:ℝ)-1)) := by funext u; ring
  rw [h, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num [meanJac, smul_eq_mul]
  ring

def widthReal (a b c d : ℝ) := max 0 (min b d - max a c)

theorem width_real_affine (a b c d s h : ℝ) (hs : 0 ≤ s) :
    widthReal (s*a+h) (s*b+h) (s*c+h) (s*d+h) = s * widthReal a b c d := by
  unfold widthReal
  rw [min_add_add_right, max_add_add_right, ←mul_min_of_nonneg _ _ hs, ←mul_max_of_nonneg _ _ hs]
  have eqn : s * min b d + h - (s * max a c + h) = s * (min b d - max a c) := by ring
  rw [eqn,mul_max_of_nonneg _ _ hs,mul_zero]

def edgeAt (s h : ℚ) (u : ℝ) (x : ℚ) : ℝ := (1+u*((s:ℝ)-1))*(x:ℝ)+u*(h:ℝ)

def areaAt (a b : Rect) (sx sy hx hy : ℚ) (u : ℝ) : ℝ :=
  widthReal (edgeAt sx hx u a.x0) (edgeAt sx hx u a.x1) (edgeAt sx hx u b.x0) (edgeAt sx hx u b.x1) *
  widthReal (edgeAt sy hy u a.y0) (edgeAt sy hy u a.y1) (edgeAt sy hy u b.y0) (edgeAt sy hy u b.y1)

theorem swept_overlap (a b : Rect) (sx sy hx hy : ℚ) (px : 0 < sx) (py : 0 < sy) :
    (∫ u in (0:ℝ)..1, areaAt a b sx sy hx hy u) = (meanJac sx sy * overlap a b : ℚ) := by
  have eqn (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) 1) :
      areaAt a b sx sy hx hy u =
      ((1+u*((sx:ℝ)-1))*(1+u*((sy:ℝ)-1)))*(overlap a b : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hs (s : ℚ) (p : 0 < s) : 0 ≤ 1 + u*((s:ℝ)-1) := by
      have h₀ := hu.1
      have h₁ := hu.2
      have h₂ := mul_nonneg h₀ (show 0 ≤ (s:ℝ) by exact_mod_cast p.le)
      linarith
    unfold areaAt edgeAt
    rw [width_real_affine _ _ _ _ _ _ (hs _ px),width_real_affine _ _ _ _ _ _ (hs _ py)]
    push_cast [overlap,width,widthReal]
    ring
  calc
    _ = ∫ u in (0:ℝ)..1, ((1+u*((sx:ℝ)-1))*(1+u*((sy:ℝ)-1)))*(overlap a b : ℝ) :=
      intervalIntegral.integral_congr eqn
    _ = _ := by rw [intervalIntegral.integral_mul_const,meanJac_integral]; norm_cast

structure Geometry where
  donors : List (String × Rect)
  recipients : List (String × Rect)
  sx : ℚ
  sy : ℚ
  hx : ℚ
  hy : ℚ
  px : 0 < sx
  py : 0 < sy

def geometry? (s d : Grid) : Option Geometry := do
  let sx ← axis? s.x; let sy ← axis? s.y; let dx ← axis? d.x; let dy ← axis? d.y
  guard (compatible sx dx && compatible sy dy)
  let src ← rects? sx sy s; let dst ← rects? dx dy d
  if hx : 0 < sx.scale then
    if hy : 0 < sy.scale then return ⟨src,dst,sx.scale,sy.scale,sx.shift,sy.shift,hx,hy⟩ else none
  else none

def Geometry.pairs (g : Geometry) :=
  g.donors.flatMap (fun (_,a) => g.recipients.map (fun (_,b) => (a,b)))

def Geometry.areas (g : Geometry) : List ℚ :=
  g.pairs.map (fun (a,b) => meanJac g.sx g.sy * overlap a b)

noncomputable def Geometry.integrals (g : Geometry) : List ℝ :=
  g.pairs.map (fun (a,b) => ∫ u in (0:ℝ)..1, areaAt a b g.sx g.sy g.hx g.hy u)

theorem Geometry.integrals_eq_areas (g : Geometry) : g.integrals = g.areas.map (fun (q : ℚ) => (q:ℝ)) := by
  unfold Geometry.integrals Geometry.areas
  rw [List.map_map]
  apply List.map_congr_left
  intro pair _
  exact swept_overlap pair.1 pair.2 g.sx g.sy g.hx g.hy g.px g.py

structure Results where
  mapped : List (String × ℚ)
  inventory : ℚ
  overlaps : List ℚ
  deriving DecidableEq, Repr

def remap (q : Request) (s d : Grid) (f c : List (String × ℚ)) : Option Results := do
  guard (s.times == q.basis.window && d.times == s.times && s.frame == d.frame && s.datum == d.datum && s.axes == d.axes)
  let g ← geometry? s d
  let src := g.donors; let dst := g.recipients
  guard (f.map Prod.fst == src.map Prod.fst && c.map Prod.fst == dst.map Prod.fst &&
    (c.map Prod.fst).contains q.target)
  let jac := meanJac g.sx g.sy
  let meanArea := fun (r : Rect) => jac*area r
  let w := fun (a b : Rect) => jac*overlap a b
  guard (0 < jac && src.all (fun (_,a) => 0 < meanArea a && (dst.map (fun (_,b) => w a b)).sum == meanArea a)
    && dst.all (fun (_,b) => 0 < meanArea b && (src.map (fun (_,a) => w a b)).sum == meanArea b))
  let isMean := q.basis.rep == intensive
  let inventory := ((src.zip f).map (fun ((_,a),(_,x)) => if isMean then x * meanArea a else x)).sum
  let received := dst.map (fun (name,b) =>
    let amount := ((src.zip f).map (fun ((_,a),(_,x)) => if isMean then x*w a b else x*w a b/meanArea a)).sum
    (name,if isMean then amount/meanArea b else amount))
  let submitted := ((dst.zip c).map (fun ((_,b),(_,x)) => if isMean then x*meanArea b else x)).sum
  guard (received == c && submitted == inventory)
  return ⟨received,inventory,g.areas⟩

/-- Finite conservation law over arbitrary positive donor cell areas and
    row-covering overlaps; it needs no independence or probabilistic model. -/
theorem intensive_conservation {S D : Type*} [Fintype S] [Fintype D]
    (density A : S → ℚ) (w : S → D → ℚ) (cover : ∀ s, ∑ d, w s d = A s) :
    (∑ d, ∑ s, density s * w s d) = ∑ s, density s * A s := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,cover]

theorem extensive_conservation {S D : Type*} [Fintype S] [Fintype D]
    (amount A : S → ℚ) (w : S → D → ℚ) (pos : ∀ s, 0 < A s) (cover : ∀ s, ∑ d, w s d = A s) :
    (∑ d, ∑ s, (amount s / A s) * w s d) = ∑ s, amount s := by
  rw [intensive_conservation _ _ _ cover]
  exact Finset.sum_congr rfl (fun s _ => div_mul_cancel₀ _ (ne_of_gt (pos s)))

#print axioms Geometry.integrals_eq_areas
#print axioms swept_overlap
#print axioms width_affine
#print axioms meanJac_integral
#print axioms intensive_conservation
#print axioms extensive_conservation
end SciCert.Geometry.MovingGrid
