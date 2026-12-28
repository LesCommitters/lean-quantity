module

public import Quantity.Quantity

@[expose] public section
/-!
# Columnar Bulk Series (`QuantitySeries` and `CompactSeries`)

Struct-of-Arrays (SoA) containers for homogeneous quantities sharing a unit and decimal scale.
- `QuantitySeries`: contiguous `Array Int64` mantissas (exact overflow-safe `sum`, `min?`, `max?`).
- `CompactSeries`: contiguous `Array Int32` mantissas (widening `Int32 → Int64` `sum` with zero overflow up to 4.29B elements).
-/

namespace Quantity

/-- Columnar container for homogeneous quantities of dimension `k` sharing a unit and decimal scale (`m * 10^scale`). -/
structure QuantitySeries (k : Dimension) (κ : Option String := none) where
  unit : QUnit k
  scale : Int
  mantissas : Array Int64 := #[]

namespace QuantitySeries

variable {k : Dimension} {κ : Option String}

def empty (u : QUnit k) (scale : Int) : QuantitySeries k κ := ⟨u, scale, #[]⟩

def withCapacity (u : QUnit k) (scale : Int) (cap : Nat) : QuantitySeries k κ :=
  ⟨u, scale, Array.mkEmpty cap⟩

def size (s : QuantitySeries k κ) : Nat := s.mantissas.size

def pushMantissa (s : QuantitySeries k κ) (m : Int64) : QuantitySeries k κ :=
  { s with mantissas := s.mantissas.push m }

def get? (s : QuantitySeries k κ) (i : Nat) : Option (Quantity k κ) :=
  s.mantissas[i]?.map fun m => (Quantity.make (Decimal.make m.toInt s.scale) s.unit).adopt

/-- Exact sum of all elements in the series: accumulates in `Int64` registers and spills to arbitrary-precision `Int`
only when approaching overflow, so the result is always 100% exact. -/
def sum (s : QuantitySeries k κ) : Quantity k κ := Id.run do
  let n := s.mantissas.size
  if n == 0 then return (Quantity.make 0 s.unit).adopt
  let limit : Int64 := 4000000000000000000
  let negLimit : Int64 := -4000000000000000000
  let mut acc : Int64 := 0
  let mut big : Int := 0
  let mut spilled : Bool := false
  for h : i in [0:n] do
    let v := s.mantissas[i]
    if (acc > limit && v > 0) || (acc < negLimit && v < 0) || v > limit || v < negLimit then
      big := big + acc.toInt + v.toInt
      acc := 0
      spilled := true
    else
      acc := acc + v
  let total : Int := if spilled then big + acc.toInt else acc.toInt
  (Quantity.make (Decimal.make total s.scale) s.unit).adopt

def min? (s : QuantitySeries k κ) : Option (Quantity k κ) := Id.run do
  if h0 : s.mantissas.size == 0 then return none
  let mut best := s.mantissas[0]!
  for h : i in [1:s.mantissas.size] do
    let v := s.mantissas[i]
    if v < best then best := v
  some (Quantity.make (Decimal.make best.toInt s.scale) s.unit).adopt

def max? (s : QuantitySeries k κ) : Option (Quantity k κ) := Id.run do
  if h0 : s.mantissas.size == 0 then return none
  let mut best := s.mantissas[0]!
  for h : i in [1:s.mantissas.size] do
    let v := s.mantissas[i]
    if v > best then best := v
  some (Quantity.make (Decimal.make best.toInt s.scale) s.unit).adopt

end QuantitySeries

/-- Compact `Int32` columnar container for homogeneous quantities whose mantissas fit in 32 bits.
Exact `sum` widens directly into `Int64` with zero overflow up to 4.29 billion elements. -/
structure CompactSeries (k : Dimension) (κ : Option String := none) where
  unit : QUnit k
  scale : Int
  mantissas : Array Int32 := #[]

namespace CompactSeries

variable {k : Dimension} {κ : Option String}

def empty (u : QUnit k) (scale : Int) : CompactSeries k κ := ⟨u, scale, #[]⟩

def withCapacity (u : QUnit k) (scale : Int) (cap : Nat) : CompactSeries k κ :=
  ⟨u, scale, Array.mkEmpty cap⟩

def size (s : CompactSeries k κ) : Nat := s.mantissas.size

def pushMantissa (s : CompactSeries k κ) (m : Int32) : CompactSeries k κ :=
  { s with mantissas := s.mantissas.push m }

def get? (s : CompactSeries k κ) (i : Nat) : Option (Quantity k κ) :=
  s.mantissas[i]?.map fun m => (Quantity.make (Decimal.make m.toInt s.scale) s.unit).adopt

/-- 100% exact sum using 4-way unrolled widening `Int32 → Int64` accumulation (zero overflow up to 4.29B elements). -/
def sum (s : CompactSeries k κ) : Quantity k κ := Id.run do
  let n := s.mantissas.size
  if n == 0 then return (Quantity.make 0 s.unit).adopt
  let mut a0 : Int64 := 0
  let mut a1 : Int64 := 0
  let mut a2 : Int64 := 0
  let mut a3 : Int64 := 0
  let mut i : Nat := 0
  let limit := n - (n % 4)
  while i < limit do
    a0 := a0 + s.mantissas[i]!.toInt64
    a1 := a1 + s.mantissas[i + 1]!.toInt64
    a2 := a2 + s.mantissas[i + 2]!.toInt64
    a3 := a3 + s.mantissas[i + 3]!.toInt64
    i := i + 4
  let mut total : Int64 := (a0 + a1) + (a2 + a3)
  while i < n do
    total := total + s.mantissas[i]!.toInt64
    i := i + 1
  (Quantity.make (Decimal.make total.toInt s.scale) s.unit).adopt

end CompactSeries

end Quantity
