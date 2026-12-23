import SciCert.Wire.Fields
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace SciCert.Language.V1.PhysicalField
open SciCert.Wire SciCert.Wire.Fields Set

/-- Source-bound specialization. This literal fixes the SI origins, heat equation,
initial condition, derivative boundary and upper Dirichlet face. -/
def originalSource : String := "language \"1.0\";\nmodule verification.cartesian version \"1\";\nlet result = \"exact polynomial heat field\";\nmodel thermal {\n    domain = {y: {start: 0 [m], end: 1 [m]}, t: {start: 5 [s], end: 7 [s]},\n              x: {start: 100 [cm], end: 300 [cm]}};\n    state u: Quantity<\"m^2\">;\n    parameter D: Quantity<\"m^2/s\"> = 1 [m^2/s];\n    equation diffusion = dt(u) == D * (partial(u, x, 2) + partial(u, y, 2));\n    initial = {u: x^2 + y^2};\n    boundaries = {\n        left: {at: {x: 1 [m]}, residual: partial(u, x) - 2 [m]},\n        upper: {at: {y: 1 [m]}, residual: u - x^2 - 1 [m^2] - 4 * D * (t - 5 [s])}\n    };\n}\n"
def sourceId : String := "sha256:2e10bc1fbd16e77265e918f50192ad08ca4bd3248c168e0920783f16b934ee4e"

structure Term where
  x : Nat
  y : Nat
  t : Nat
  q : ℚ
  deriving DecidableEq, Repr

def atPair (lo hi : String) : Value → Option Unit
  | .array [a,b] => do literal? lo a; literal? hi b
  | _ => none

def common (f : List (String × Value)) : Option Unit := do
  literal? "thermal" (← field? f "model")
  literal? sourceId (← field? f "model_source_sha256")
  let .array [ax, ay, atime] ← field? f "axes" | none
  literal? "x" ax; literal? "y" ay; literal? "t" atime
  let box ← object? ["x","y","t"] (← field? f "closed_box_si")
  atPair "1/1" "3/1" (← field? box "x")
  atPair "0/1" "1/1" (← field? box "y")
  atPair "5/1" "7/1" (← field? box "t")

def decodeRequest (v : Value) : Option Unit := do
  let f ← object? ["format","model","model_source_sha256","axes","closed_box_si"] v
  literal? "scicert-physical-polynomial-field-request/1" (← field? f "format")
  common f

/-- Admitted unit spellings, their length/time exponents and exact reference scale. -/
def unit? : String → Option (ℤ × ℤ × ℚ)
  | "m^2" => some (2,0,1)
  | "m" => some (1,0,1)
  | "cm" => some (1,0,1/100)
  | "1" => some (0,0,1)
  | "m^2/s" => some (2,-1,1)
  | "1/m" => some (-1,0,1)
  | "1/m^2" => some (-2,0,1)
  | _ => none

def term? (v : Value) : Option Term := do
  let f ← object? ["powers","coefficient"] v
  let .array [x,y,t] ← field? f "powers" | none
  let i ← natural? 8 x; let j ← natural? 8 y; let k ← natural? 8 t
  guard (i+j+k ≤ 8)
  let c ← object? ["unit","value"] (← field? f "coefficient")
  let .string unit ← field? c "unit" | none
  let (length,time,scale) ← unit? unit
  guard (length == 2-(i:ℤ)-(j:ℤ) && time == -(k:ℤ))
  let q ← rational? 128 (← field? c "value")
  return ⟨i,j,k,q*scale⟩

def decodeField (v : Value) : Option (List Term) := do
  let f ← object? ["format","model","model_source_sha256","axes","closed_box_si","states","candidate_id"] v
  literal? "scicert-physical-polynomial-field/1" (← field? f "format")
  common f
  let .string name ← field? f "candidate_id" | none
  guard (!name.isEmpty)
  let s ← object? ["u"] (← field? f "states")
  let p ← array? term? (← field? s "u")
  guard (p.length ≤ 32 && (p.map (fun a => (a.x,a.y,a.t))).Nodup)
  return p

noncomputable def mon (a : Term) (x y t : ℝ) : ℝ :=
  a.q * (x-1)^a.x * y^a.y * (t-5)^a.t

noncomputable def eval : List Term → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | a::p, x, y, t => mon a x y t + eval p x y t

def dx (a : Term) : Term := {a with x := a.x-1, q := a.q*a.x}
def dy (a : Term) : Term := {a with y := a.y-1, q := a.q*a.y}
def dt (a : Term) : Term := {a with t := a.t-1, q := a.q*a.t}

theorem mon_dx (a : Term) (x y t : ℝ) :
    HasDerivAt (fun z => mon a z y t) (mon (dx a) x y t) x := by
  convert (((((hasDerivAt_id x).sub_const (1:ℝ)).pow a.x).const_mul (a.q:ℝ)).mul_const (y^a.y)).mul_const ((t-5)^a.t) using 1 <;>
    simp [mon,dx] <;> ring_nf <;> simp

theorem mon_dy (a : Term) (x y t : ℝ) :
    HasDerivAt (fun z => mon a x z t) (mon (dy a) x y t) y := by
  convert ((((hasDerivAt_id y).pow a.y).const_mul ((a.q:ℝ)*(x-1)^a.x)).mul_const ((t-5)^a.t)) using 1 <;>
    simp [mon,dy] <;> ring_nf <;> simp

theorem mon_dt (a : Term) (x y t : ℝ) :
    HasDerivAt (fun z => mon a x y z) (mon (dt a) x y t) t := by
  convert ((((hasDerivAt_id t).sub_const (5:ℝ)).pow a.t).const_mul ((a.q:ℝ)*(x-1)^a.x*y^a.y)) using 1 <;>
    simp [mon,dt] <;> ring

theorem eval_dx (p : List Term) (x y t : ℝ) :
    HasDerivAt (fun z => eval p z y t) (eval (p.map dx) x y t) x := by
  induction p with
  | nil => simpa [eval] using hasDerivAt_const x (0:ℝ)
  | cons a p ih => simpa [eval] using (mon_dx a x y t).add ih

theorem eval_dy (p : List Term) (x y t : ℝ) :
    HasDerivAt (fun z => eval p x z t) (eval (p.map dy) x y t) y := by
  induction p with
  | nil => simpa [eval] using hasDerivAt_const y (0:ℝ)
  | cons a p ih => simpa [eval] using (mon_dy a x y t).add ih

theorem eval_dt (p : List Term) (x y t : ℝ) :
    HasDerivAt (fun z => eval p x y z) (eval (p.map dt) x y t) t := by
  induction p with
  | nil => simpa [eval] using hasDerivAt_const t (0:ℝ)
  | cons a p ih => simpa [eval] using (mon_dt a x y t).add ih

noncomputable def heatResidual (p : List Term) (x y t : ℝ) :=
  eval (p.map dt) x y t - eval ((p.map dx).map dx) x y t - eval ((p.map dy).map dy) x y t

def Correct (p : List Term) : Prop :=
  (∀ x ∈ Icc (1:ℝ) 3, ∀ y ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (5:ℝ) 7,
    deriv (fun z => eval p x y z) t =
      deriv (fun z => deriv (fun w => eval p w y t) z) x +
      deriv (fun z => deriv (fun w => eval p x w t) z) y) ∧
  (∀ x ∈ Icc (1:ℝ) 3, ∀ y ∈ Icc (0:ℝ) 1, eval p x y 5 = x^2 + y^2) ∧
  (∀ y ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (5:ℝ) 7, deriv (fun x => eval p x y t) 1 = 2) ∧
  (∀ x ∈ Icc (1:ℝ) 3, ∀ t ∈ Icc (5:ℝ) 7, eval p x 1 t = x^2 + 1 + 4*(t-5))

noncomputable def differentialResidual (p : List Term) (x y t : ℝ) : ℝ :=
  deriv (fun z => eval p x y z) t -
    deriv (fun z => deriv (fun w => eval p w y t) z) x -
    deriv (fun z => deriv (fun w => eval p x w t) z) y

theorem residual_semantics (p : List Term) (x y t : ℝ) :
    differentialResidual p x y t = heatResidual p x y t := by
  simp only [differentialResidual, heatResidual, (eval_dt _ _ _ _).deriv,
    (eval_dx _ _ _ _).deriv, (eval_dy _ _ _ _).deriv]

theorem sound (p : List Term)
    (h : ∀ x y t, heatResidual p x y t = 0)
    (i : ∀ x y, eval p x y 5 = x^2+y^2)
    (n : ∀ y t, eval (p.map dx) 1 y t = 2)
    (b : ∀ x t, eval p x 1 t = x^2+1+4*(t-5)) : Correct p := by
  refine ⟨?_, fun x _ y _ => i x y, ?_, fun x _ t _ => b x t⟩
  · intro x _ y _ t _
    simp only [(eval_dt _ _ _ _).deriv, (eval_dx _ _ _ _).deriv, (eval_dy _ _ _ _).deriv]
    have := h x y t
    unfold heatResidual at this
    linarith
  · intro y _ t _
    rw [(eval_dx _ _ _ _).deriv, n]

#print axioms eval_dx
#print axioms eval_dy
#print axioms eval_dt
#print axioms residual_semantics
#print axioms sound

end SciCert.Language.V1.PhysicalField
