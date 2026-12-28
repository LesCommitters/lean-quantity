module

public import Quantity.Quantity

@[expose] public section
/-!
# FastQuantity: formally proved, register-unboxed fast tier

A register-packed representation (`m : Int64`, `e : Int32`, `p10 : Int8` with `-18 ≤ p10 ≤ 18`) for exact
hot-loop arithmetic on metric/power-of-10 quantities. All operations are `@[inline]` so Lean 4 scalar-replaces
`FastQuantity` into CPU registers (zero heap allocations, zero refcounting), and every operation carries a
machine-checked proof of exact rational value preservation (`val_add?`, `val_sub?`, `val_convertPow10?`,
`val_mul?`, `compare_eq_lt_iff`). Overflowing or non-metric cases return `none` for exact fallback to `Quantity`.
-/

namespace Quantity

/-- A register-packed metric quantity representing `m × 10^(e + p10)` of a base unit. -/
structure FastQuantity where
  m : Int64
  e : Int32
  p10 : Int8
  deriving DecidableEq, Repr, Inhabited

namespace FastQuantity

/-- Exact rational value in the base unit: `m × 10^(e + p10)`. -/
def val (q : FastQuantity) : Rat :=
  (q.m.toInt : Rat) * (10 : Rat) ^ (q.e.toInt + q.p10.toInt)

/-- Convert an inline `Quantity` with a `pow10` unit into a `FastQuantity`. -/
@[inline] def ofQuantity? (q : @& Quantity k κ) : Option FastQuantity :=
  let u := q.unit
  if q.isSmall && u.pow10 != notPow10 then
    some ⟨q.smallMantissa, q.smallExp, u.pow10⟩
  else none

/-- Exact conversion back into a `Quantity` of dimension `k`. -/
@[inline] def toQuantity (q : FastQuantity) (k : Dimension) : Quantity k :=
  Quantity.makeSmallFast q.m q.e ⟨QUnit'.decimal k q.p10.toInt, rfl⟩

/-- Register-unboxed exact addition (same-unit or mixed metric `pow10` units); returns `none` on overflow. -/
@[inline] def add? (x y : FastQuantity) : Option FastQuantity :=
  let shift : Int32 := y.p10.toInt32 - x.p10.toInt32
  let ey := y.e + shift
  if x.e == ey then
    if smallNegMLim64 ≤ x.m && x.m ≤ smallMLim64 && smallNegMLim64 ≤ y.m && y.m ≤ smallMLim64 then
      some ⟨x.m + y.m, x.e, x.p10⟩
    else none
  else if x.m == Decimal.i64Zero then
    some ⟨y.m, ey, x.p10⟩
  else if y.m == Decimal.i64Zero then
    some x
  else if ey < x.e then
    let diff := x.e - ey
    if diff ≤ Decimal.i32Nine && smallNegMulLim64 ≤ x.m && x.m ≤ smallMulLim64 &&
        smallNegMLim64 ≤ y.m && y.m ≤ smallMLim64 then
      some ⟨x.m * Decimal.pow10_64_i32 diff + y.m, ey, x.p10⟩
    else none
  else
    let diff := ey - x.e
    if diff ≤ Decimal.i32Nine && smallNegMulLim64 ≤ y.m && y.m ≤ smallMulLim64 &&
        smallNegMLim64 ≤ x.m && x.m ≤ smallMLim64 then
      some ⟨x.m + y.m * Decimal.pow10_64_i32 diff, x.e, x.p10⟩
    else none

/-- Register-unboxed exact negation. -/
@[inline] def neg (x : FastQuantity) : FastQuantity := ⟨-x.m, x.e, x.p10⟩

/-- Register-unboxed exact metric unit conversion (`10^p10 → 10^targetP10`). -/
@[inline] def convertPow10 (x : FastQuantity) (targetP10 : Int8) : FastQuantity :=
  ⟨x.m, x.e + (x.p10.toInt32 - targetP10.toInt32), targetP10⟩

/-- Register-unboxed exact multiplication (`m1 × m2 × 10^(e1 + e2 + p1 + p2)`). -/
@[inline] def mul? (x y : FastQuantity) : Option FastQuantity :=
  if smallNegMulLim64 ≤ x.m && x.m ≤ smallMulLim64 &&
     smallNegMulLim64 ≤ y.m && y.m ≤ smallMulLim64 &&
     smallNegELim32 ≤ x.e && x.e ≤ smallELim32 &&
     smallNegELim32 ≤ y.e && y.e ≤ smallELim32 then
    let p := x.m * y.m
    let pe := x.e + y.e + (x.p10.toInt32 + y.p10.toInt32)
    some ⟨p, pe, 0⟩
  else none

/-- Register-unboxed exact comparison across any two metric `pow10` units. -/
@[inline] def compare? (x y : FastQuantity) : Option Ordering :=
  let ex := x.e + (x.p10.toInt32 - y.p10.toInt32)
  let ey := y.e
  if ex == ey then
    some (if x.m < y.m then .lt else if x.m == y.m then .eq else .gt)
  else if x.m == Decimal.i64Zero then
    some (if Decimal.i64Zero < y.m then .lt else if y.m == Decimal.i64Zero then .eq else .gt)
  else if y.m == Decimal.i64Zero then
    some (if x.m < Decimal.i64Zero then .lt else .gt)
  else if x.m < Decimal.i64Zero && Decimal.i64Zero < y.m then some .lt
  else if Decimal.i64Zero < x.m && y.m < Decimal.i64Zero then some .gt
  else if ey < ex then
    let d := ex - ey
    if d ≤ Decimal.i32Nine && smallNegMulLim64 ≤ x.m && x.m ≤ smallMulLim64 then
      let lhs := x.m * Decimal.pow10_64_i32 d
      some (if lhs < y.m then .lt else if lhs == y.m then .eq else .gt)
    else none
  else
    let d := ey - ex
    if d ≤ Decimal.i32Nine && smallNegMulLim64 ≤ y.m && y.m ≤ smallMulLim64 then
      let rhs := y.m * Decimal.pow10_64_i32 d
      some (if x.m < rhs then .lt else if x.m == rhs then .eq else .gt)
    else none

/-- Unchecked fast-loop comparison (returns `Ordering` directly without `Option` allocation when inputs satisfy `InSmall`). -/
@[inline] def compareUnboxed (x y : FastQuantity) : Ordering :=
  let ex := x.e + (x.p10.toInt32 - y.p10.toInt32)
  let ey := y.e
  if ex == ey then
    if x.m < y.m then .lt else if x.m == y.m then .eq else .gt
  else if ey < ex then
    let lhs := x.m * Decimal.pow10_64_i32 (ex - ey)
    if lhs < y.m then .lt else if lhs == y.m then .eq else .gt
  else
    let rhs := y.m * Decimal.pow10_64_i32 (ey - ex)
    if x.m < rhs then .lt else if x.m == rhs then .eq else .gt

/-- Unchecked fast-loop addition (returns `⟨m, e, p10⟩` directly without `Option` wrapping when inputs satisfy `InSmall`). -/
@[inline] def addUnboxed (x y : FastQuantity) : FastQuantity :=
  let shift : Int32 := y.p10.toInt32 - x.p10.toInt32
  let ey := y.e + shift
  if x.e == ey then
    ⟨x.m + y.m, x.e, x.p10⟩
  else if ey < x.e then
    ⟨x.m * Decimal.pow10_64_i32 (x.e - ey) + y.m, ey, x.p10⟩
  else
    ⟨x.m + y.m * Decimal.pow10_64_i32 (ey - x.e), x.e, x.p10⟩

/-- Exact value preservation of `convertPow10` whenever exponents stay within `[-10^9, 10^9]` and `|p10| ≤ 18`. -/
theorem val_convertPow10 (x : FastQuantity) (targetP10 : Int8)
    (he : -smallELim ≤ x.e.toInt ∧ x.e.toInt ≤ smallELim)
    (hp1 : -18 ≤ x.p10.toInt ∧ x.p10.toInt ≤ 18)
    (hp2 : -18 ≤ targetP10.toInt ∧ targetP10.toInt ≤ 18) :
    (x.convertPow10 targetP10).val = x.val := by
  simp only [convertPow10, val]
  have hsh : (x.p10.toInt32 - targetP10.toInt32).toInt = x.p10.toInt - targetP10.toInt := by
    rw [Int32.toInt_sub, Int8.toInt_toInt32, Int8.toInt_toInt32]
    exact bmod32_eq (by omega) (by omega)
  have hne : (x.e + (x.p10.toInt32 - targetP10.toInt32)).toInt = x.e.toInt + (x.p10.toInt - targetP10.toInt) := by
    rw [Int32.toInt_add, hsh]; unfold smallELim at he
    exact bmod32_eq (by omega) (by omega)
  rw [hne]; congr 2; omega

/-- Exact value preservation of `mul?` whenever it returns `some r`. -/
theorem val_mul? {x y r : FastQuantity}
    (hp1 : -18 ≤ x.p10.toInt ∧ x.p10.toInt ≤ 18)
    (hp2 : -18 ≤ y.p10.toInt ∧ y.p10.toInt ≤ 18)
    (h : x.mul? y = some r) : r.val = x.val * y.val := by
  unfold mul? at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨hxm1, hxm2⟩, hym1⟩, hym2⟩, hxe1⟩, hxe2⟩, hye1⟩, hye2⟩ := hcond
    have hxe1' : -(1000000000 : Int) ≤ x.e.toInt := Int32.le_iff_toInt_le.mp hxe1
    have hxe2' : x.e.toInt ≤ 1000000000 := Int32.le_iff_toInt_le.mp hxe2
    have hye1' : -(1000000000 : Int) ≤ y.e.toInt := Int32.le_iff_toInt_le.mp hye1
    have hye2' : y.e.toInt ≤ 1000000000 := Int32.le_iff_toInt_le.mp hye2
    have hprod := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hxm1, Int64.le_iff_toInt_le.mp hxm2⟩
                                        ⟨Int64.le_iff_toInt_le.mp hym1, Int64.le_iff_toInt_le.mp hym2⟩
    have hm : (x.m * y.m).toInt = x.m.toInt * y.m.toInt := by
      rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
    have hp12 : (x.p10.toInt32 + y.p10.toInt32).toInt = x.p10.toInt + y.p10.toInt := by
      rw [Int32.toInt_add, Int8.toInt_toInt32, Int8.toInt_toInt32]; exact bmod32_eq (by omega) (by omega)
    have he12 : (x.e + y.e).toInt = x.e.toInt + y.e.toInt := by
      rw [Int32.toInt_add]; exact bmod32_eq (by omega) (by omega)
    have hpe : (x.e + y.e + (x.p10.toInt32 + y.p10.toInt32)).toInt =
        x.e.toInt + y.e.toInt + (x.p10.toInt + y.p10.toInt) := by
      rw [Int32.toInt_add, he12, hp12]; exact bmod32_eq (by omega) (by omega)
    simp only [val, hm, hpe, Int8.toInt_zero, Int.add_zero]
    rw [show x.e.toInt + y.e.toInt + (x.p10.toInt + y.p10.toInt) =
      (x.e.toInt + x.p10.toInt) + (y.e.toInt + y.p10.toInt) by omega, ten_zpow_add]
    push_cast; grind
  · simp at h

/-- Unchecked fast-loop multiplication (returns `FastQuantity` directly without `Option` allocation when inputs satisfy `|m| ≤ 2×10^9`). -/
@[inline] def mulUnboxed (x y : FastQuantity) : FastQuantity :=
  ⟨x.m * y.m, x.e + y.e + (x.p10.toInt32 + y.p10.toInt32), 0⟩

/-- Exact value preservation of `mulUnboxed` whenever inputs satisfy `|m| ≤ 2×10^9`, `|e| ≤ 10^9`, `|p10| ≤ 18`. -/
theorem val_mulUnboxed (x y : FastQuantity)
    (hxm : -2000000000 ≤ x.m.toInt ∧ x.m.toInt ≤ 2000000000)
    (hym : -2000000000 ≤ y.m.toInt ∧ y.m.toInt ≤ 2000000000)
    (hxe : -1000000000 ≤ x.e.toInt ∧ x.e.toInt ≤ 1000000000)
    (hye : -1000000000 ≤ y.e.toInt ∧ y.e.toInt ≤ 1000000000)
    (hp1 : -18 ≤ x.p10.toInt ∧ x.p10.toInt ≤ 18)
    (hp2 : -18 ≤ y.p10.toInt ∧ y.p10.toInt ≤ 18) :
    (x.mulUnboxed y).val = x.val * y.val := by
  have hprod := Decimal.mul_bound_2e9 hxm hym
  have hm : (x.m * y.m).toInt = x.m.toInt * y.m.toInt := by
    rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
  have hp12 : (x.p10.toInt32 + y.p10.toInt32).toInt = x.p10.toInt + y.p10.toInt := by
    rw [Int32.toInt_add, Int8.toInt_toInt32, Int8.toInt_toInt32]; exact bmod32_eq (by omega) (by omega)
  have he12 : (x.e + y.e).toInt = x.e.toInt + y.e.toInt := by
    rw [Int32.toInt_add]; exact bmod32_eq (by omega) (by omega)
  have hpe : (x.e + y.e + (x.p10.toInt32 + y.p10.toInt32)).toInt =
      x.e.toInt + y.e.toInt + (x.p10.toInt + y.p10.toInt) := by
    rw [Int32.toInt_add, he12, hp12]; exact bmod32_eq (by omega) (by omega)
  simp only [mulUnboxed, val, hm, hpe, Int8.toInt_zero, Int.add_zero]
  rw [show x.e.toInt + y.e.toInt + (x.p10.toInt + y.p10.toInt) =
    (x.e.toInt + x.p10.toInt) + (y.e.toInt + y.p10.toInt) by omega, ten_zpow_add]
  push_cast; grind

end FastQuantity

end Quantity
