import Std

namespace SciCert

/-- SI base-dimension exponents. Dimension equality is checked by Lean's types. -/
structure Dimension where
  length : Int := 0
  mass : Int := 0
  time : Int := 0
  current : Int := 0
  temperature : Int := 0
  amount : Int := 0
  luminousIntensity : Int := 0
  deriving DecidableEq, Repr

def Dimension.product (a b : Dimension) : Dimension :=
  ⟨a.length + b.length, a.mass + b.mass, a.time + b.time,
   a.current + b.current, a.temperature + b.temperature,
   a.amount + b.amount, a.luminousIntensity + b.luminousIntensity⟩

def Dimension.addLength (unit : Dimension) (exponent : Int) : Dimension :=
  { unit with length := unit.length + exponent }

def length : Dimension := { length := 1 }
def time : Dimension := { time := 1 }
def velocity : Dimension := { length := 1, time := -1 }

/-- Scalar arithmetic is supplied by the chosen mathematical representation. -/
structure Quantity (dimension : Dimension) (Scalar : Type) where
  value : Scalar

def Quantity.add {dimension : Dimension} {Scalar : Type} [Add Scalar]
    (x y : Quantity dimension Scalar) : Quantity dimension Scalar := ⟨x.value + y.value⟩

def Quantity.multiply {a b : Dimension} {Scalar : Type} [Mul Scalar]
    (x : Quantity a Scalar) (y : Quantity b Scalar) :
    Quantity (a.product b) Scalar := ⟨x.value * y.value⟩

end SciCert
