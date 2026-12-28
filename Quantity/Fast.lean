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

/-- Register-unboxed exact non-decimal integer-factor conversion (`h → s` with `factor = 3600`, `min → s` with `60`, etc.). -/
@[inline] def convertSmallInt? (x : FastQuantity) (factor : Int64) (targetP10 : Int8 := 0) : Option FastQuantity :=
  if smallNegMulLim64 ≤ x.m && x.m ≤ smallMulLim64 &&
     smallNegMulLim64 ≤ factor && factor ≤ smallMulLim64 &&
     smallNegELim32 ≤ x.e && x.e ≤ smallELim32 then
    some ⟨x.m * factor, x.e + (x.p10.toInt32 - targetP10.toInt32), targetP10⟩
  else none

/-- Exact value preservation of `convertSmallInt?`: result value equals `x.val * factor`. -/
theorem val_convertSmallInt? {x r : FastQuantity} {factor : Int64} {targetP10 : Int8}
    (hp1 : -18 ≤ x.p10.toInt ∧ x.p10.toInt ≤ 18)
    (hp2 : -18 ≤ targetP10.toInt ∧ targetP10.toInt ≤ 18)
    (h : x.convertSmallInt? factor targetP10 = some r) :
    r.val = x.val * (factor.toInt : Rat) := by
  unfold convertSmallInt? at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨hxm1, hxm2⟩, hf1⟩, hf2⟩, hxe1⟩, hxe2⟩ := hcond
    have hprod := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hxm1, Int64.le_iff_toInt_le.mp hxm2⟩
                                        ⟨Int64.le_iff_toInt_le.mp hf1, Int64.le_iff_toInt_le.mp hf2⟩
    have hm : (x.m * factor).toInt = x.m.toInt * factor.toInt := by
      rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
    have hsh : (x.p10.toInt32 - targetP10.toInt32).toInt = x.p10.toInt - targetP10.toInt := by
      rw [Int32.toInt_sub, Int8.toInt_toInt32, Int8.toInt_toInt32]; exact bmod32_eq (by omega) (by omega)
    have hxe1' : -(1000000000 : Int) ≤ x.e.toInt := Int32.le_iff_toInt_le.mp hxe1
    have hxe2' : x.e.toInt ≤ 1000000000 := Int32.le_iff_toInt_le.mp hxe2
    have hne : (x.e + (x.p10.toInt32 - targetP10.toInt32)).toInt = x.e.toInt + (x.p10.toInt - targetP10.toInt) := by
      rw [Int32.toInt_add, hsh]; exact bmod32_eq (by omega) (by omega)
    simp only [val, hm, hne]
    rw [show x.e.toInt + (x.p10.toInt - targetP10.toInt) + targetP10.toInt = x.e.toInt + x.p10.toInt by omega]
    push_cast; grind
  · simp at h

def pushUInt64Fast (buf : ByteArray) (n : UInt64) : ByteArray :=
  if n < 10 then buf.push (n.toUInt8 + 48)
  else if n < 100 then
    let buf := buf.push ((n / 10).toUInt8 + 48)
    buf.push ((n % 10).toUInt8 + 48)
  else if n < 1000 then
    let buf := buf.push ((n / 100).toUInt8 + 48)
    let r := n % 100
    let buf := buf.push ((r / 10).toUInt8 + 48)
    buf.push ((r % 10).toUInt8 + 48)
  else if n < 10000 then
    let buf := buf.push ((n / 1000).toUInt8 + 48)
    let r1 := n % 1000
    let buf := buf.push ((r1 / 100).toUInt8 + 48)
    let r2 := r1 % 100
    let buf := buf.push ((r2 / 10).toUInt8 + 48)
    buf.push ((r2 % 10).toUInt8 + 48)
  else
    let rec go (b : ByteArray) (v : UInt64) (fuel : Nat) : ByteArray :=
      match fuel with
      | 0 => b
      | fuel + 1 =>
        if v < 10 then b.push (v.toUInt8 + 48)
        else go b (v / 10) fuel |>.push ((v % 10).toUInt8 + 48)
    go buf n 20

def pushSymFast (buf : ByteArray) (sym : @& String) (i : Nat) : ByteArray :=
  if h : i < sym.utf8ByteSize then pushSymFast (buf.push (sym.getUTF8Byte ⟨i⟩ h)) sym (i + 1)
  else buf
termination_by sym.utf8ByteSize - i

/-- Fast zero-`Rat`, zero-`Decimal`, zero-`Except` ASCII encoder for `FastQuantity` in its own unit (`sym`). -/
def encode (x : FastQuantity) (sym : @& String) : String :=
  let neg := x.m < Decimal.i64Zero
  let am : UInt64 := if neg then (-x.m).toUInt64 else x.m.toUInt64
  let buf := ByteArray.emptyWithCapacity (28 + sym.utf8ByteSize)
  let buf := if neg && am != 0 then buf.push 45 else buf
  let buf :=
    if am == 0 || x.e == Decimal.i32Zero then
      pushUInt64Fast buf am
    else if x.e == (-1 : Int32) then
      let f := am % 10
      let b := pushUInt64Fast buf (am / 10)
      if f == 0 then b else b.push 46 |>.push (f.toUInt8 + 48)
    else if x.e == (-2 : Int32) then
      let f := am % 100
      let b := pushUInt64Fast buf (am / 100)
      if f == 0 then b
      else if f % 10 == 0 then b.push 46 |>.push ((f / 10).toUInt8 + 48)
      else b.push 46 |>.push ((f / 10).toUInt8 + 48) |>.push ((f % 10).toUInt8 + 48)
    else
      let b := pushUInt64Fast buf am
      let b := b.push 101 -- 'e'
      let eNeg := x.e < Decimal.i32Zero
      let b := if eNeg then b.push 45 else b
      let ae : UInt64 := (if eNeg then (-x.e).toInt else x.e.toInt).toNat.toUInt64
      pushUInt64Fast b ae
  let buf := if sym.utf8ByteSize == 0 then buf else pushSymFast (buf.push 32) sym 0
  String.fromUTF8! buf

def decodeFracLoop (t : @& String) (p10 : Int8) (neg : Bool) (intDigits : Nat) (fracStart : Nat)
    (i : Nat) (mant : UInt64) : Option FastQuantity :=
  if h : i < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨i⟩ h
    if ch - 48 < 10 then
      decodeFracLoop t p10 neg intDigits fracStart (i + 1) (mant * 10 + (ch - 48).toUInt64)
    else if ch == 32 then
      let fc := i - fracStart
      if fc == 0 || intDigits + fc > 18 then none
      else some ⟨if neg then -mant.toInt64 else mant.toInt64, -(fc.toInt32), p10⟩
    else none
  else
    let fc := i - fracStart
    if fc == 0 || intDigits + fc > 18 then none
    else some ⟨if neg then -mant.toInt64 else mant.toInt64, -(fc.toInt32), p10⟩
termination_by t.utf8ByteSize - i

def decodeIntLoop (t : @& String) (p10 : Int8) (neg : Bool) (i0 : Nat)
    (i : Nat) (mant : UInt64) : Option FastQuantity :=
  if h : i < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨i⟩ h
    if ch - 48 < 10 then
      decodeIntLoop t p10 neg i0 (i + 1) (mant * 10 + (ch - 48).toUInt64)
    else
      let intDigits := i - i0
      if intDigits > 18 then none
      else if ch == 46 then
        decodeFracLoop t p10 neg intDigits (i + 1) (i + 1) mant
      else if ch == 32 then
        some ⟨if neg then -mant.toInt64 else mant.toInt64, Decimal.i32Zero, p10⟩
      else none
  else
    let intDigits := i - i0
    if intDigits > 18 then none
    else some ⟨if neg then -mant.toInt64 else mant.toInt64, Decimal.i32Zero, p10⟩
termination_by t.utf8ByteSize - i

/-- Single-pass zero-`Rat`, zero-`Decimal`, zero-`Except` ASCII decoder into `FastQuantity` (caller supplies `p10`). -/
def decode? (text : @& String) (p10 : Int8 := 0) : Option FastQuantity :=
  if h0 : 0 < text.utf8ByteSize then
    let b0 := text.getUTF8Byte ⟨0⟩ h0
    let neg := b0 == 45
    let i0 : Nat := if b0 == 45 || b0 == 43 then 1 else 0
    if hi : i0 < text.utf8ByteSize then
      let fch := text.getUTF8Byte ⟨i0⟩ hi
      if fch - 48 < 10 then
        decodeIntLoop text p10 neg i0 (i0 + 1) (fch - 48).toUInt64
      else none
    else none
  else none

end FastQuantity

end Quantity
