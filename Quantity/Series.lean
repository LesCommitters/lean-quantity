module

public import Quantity.Quantity

@[expose] public section
/-!
# Columnar Bulk Series (`QuantitySeries` and `CompactSeries`)

Struct-of-Arrays (SoA) containers for homogeneous quantities sharing a unit and decimal scale.
- `QuantitySeries`: contiguous `Array Int64` mantissas with kernel-proved exact overflow-safe `sum` (`sum_value`), `min?`, `max?`.
- `CompactSeries`: contiguous `Array Int32` mantissas with kernel-proved 4-way unrolled widening `Int32 → Int64` `sum` (`sum_value`).
-/

namespace Quantity

private theorem rat_foldl_add_shift (xs : List Rat) (init : Rat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + x), ih x]
    grind

private theorem int_foldl_add_shift (xs : List Int) (init : Int) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + x), ih x]
    omega

private theorem map_value_foldl_eq {k : Dimension} {κ : Option String} (u : QUnit k) (scale : Int) (ms : List Int) :
    ((ms.map fun m => ((Quantity.make (Decimal.make m scale) u).adopt : Quantity k κ)).map Quantity.value).foldl (· + ·) 0 =
      ((ms.foldl (· + ·) 0 : Int) : Rat) * (10 : Rat) ^ scale * u.1.factor := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.foldl_cons, Rat.zero_add, Int.zero_add]
    rw [rat_foldl_add_shift, ih, int_foldl_add_shift ms m]
    simp only [Quantity.value_adopt, Quantity.value_make, Decimal.val_make]
    push_cast
    grind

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

def toList (s : QuantitySeries k κ) : List (Quantity k κ) :=
  s.mantissas.toList.map fun m => (Quantity.make (Decimal.make m.toInt s.scale) s.unit).adopt

def sumLoop (m : Array Int64) (i : Nat) (acc : Int64) (big : Int) (spilled : Bool) : Int :=
  if h : i < m.size then
    let v := m[i]
    let limit : Int64 := 4000000000000000000
    let negLimit : Int64 := -4000000000000000000
    if (acc > limit && v > 0) || (acc < negLimit && v < 0) || v > limit || v < negLimit then
      sumLoop m (i + 1) 0 (big + acc.toInt + v.toInt) true
    else
      sumLoop m (i + 1) (acc + v) big spilled
  else
    if spilled then big + acc.toInt else acc.toInt
termination_by m.size - i

private theorem int64_add_toInt_of_bounds (a b : Int64)
    (hlo : -9223372036854775808 ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt ≤ 9223372036854775807) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem sumLoop_eq (m : Array Int64) (i : Nat) (acc : Int64) (big : Int) (spilled : Bool)
    (hsp : spilled = false → big = 0)
    (hacc : -8000000000000000000 ≤ acc.toInt ∧ acc.toInt ≤ 8000000000000000000) :
    sumLoop m i acc big spilled =
      big + acc.toInt + ((m.toList.drop i).map Int64.toInt).foldl (· + ·) 0 := by
  unfold sumLoop
  split
  · rename_i hi
    have hdrop : m.toList.drop i = m[i] :: m.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      simp
    rw [hdrop, List.map_cons, List.foldl_cons, Int.zero_add, int_foldl_add_shift]
    dsimp only
    split
    · rw [sumLoop_eq m (i + 1) 0 (big + acc.toInt + m[i].toInt) true (by intro h; cases h) (by decide)]
      simp; omega
    · rename_i hcond
      have hbounds : -8000000000000000000 ≤ acc.toInt + m[i].toInt ∧ acc.toInt + m[i].toInt ≤ 8000000000000000000 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hcond
        have hv1 : ¬ (4000000000000000000 < m[i].toInt) := by
          intro hgt; exact hcond.1.2 (Int64.lt_iff_toInt_lt.mpr hgt)
        have hv2 : ¬ (m[i].toInt < -4000000000000000000) := by
          intro hlt; exact hcond.2 (Int64.lt_iff_toInt_lt.mpr hlt)
        have hpos : 0 < m[i].toInt → ¬ (4000000000000000000 < acc.toInt) := fun h1 h2 =>
          hcond.1.1.1 (Int64.lt_iff_toInt_lt.mpr h2) (Int64.lt_iff_toInt_lt.mpr h1)
        have hneg : m[i].toInt < 0 → ¬ (acc.toInt < -4000000000000000000) := fun h1 h2 =>
          hcond.1.1.2 (Int64.lt_iff_toInt_lt.mpr h2) (Int64.lt_iff_toInt_lt.mpr h1)
        omega
      have hadd : (acc + m[i]).toInt = acc.toInt + m[i].toInt :=
        int64_add_toInt_of_bounds acc m[i] (by omega) (by omega)
      rw [sumLoop_eq m (i + 1) (acc + m[i]) big spilled hsp (by rw [hadd]; exact hbounds), hadd]
      omega
  · rename_i hge
    have hdrop : m.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    rw [hdrop]; cases spilled <;> simp [hsp]
termination_by m.size - i

/-- Exact sum of all elements in the series: accumulates in `Int64` registers and spills to arbitrary-precision `Int`
only when approaching overflow, so the result is always 100% exact. -/
def sum (s : QuantitySeries k κ) : Quantity k κ :=
  if s.mantissas.size == 0 then (Quantity.make 0 s.unit).adopt
  else
    let total := sumLoop s.mantissas 0 0 0 false
    (Quantity.make (Decimal.make total s.scale) s.unit).adopt

/-- **Exactness theorem**: `QuantitySeries.sum` agrees identically with summing every element's `Quantity.value`. -/
theorem sum_value (s : QuantitySeries k κ) :
    s.sum.value = (s.toList.map Quantity.value).foldl (· + ·) 0 := by
  unfold sum toList
  have hmap : (s.mantissas.toList.map fun m => ((Quantity.make (Decimal.make m.toInt s.scale) s.unit).adopt : Quantity k κ)) =
      (s.mantissas.toList.map Int64.toInt).map fun m => ((Quantity.make (Decimal.make m s.scale) s.unit).adopt : Quantity k κ) := by
    rw [List.map_map]; rfl
  rw [hmap, map_value_foldl_eq]
  split
  · rename_i h0
    have hnil : s.mantissas.toList = [] := by
      have : s.mantissas.size = 0 := by simpa using h0
      exact Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero this)
    simp [hnil, Quantity.value_adopt, Quantity.value_make]
  · rw [sumLoop_eq s.mantissas 0 0 0 false (fun _ => rfl) (by decide)]
    simp [Quantity.value_adopt, Quantity.value_make, Decimal.val_make]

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
Exact `sum` widens directly into `Int64` with zero overflow up to 2^31 elements (`sum_value`). -/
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

def toList (s : CompactSeries k κ) : List (Quantity k κ) :=
  s.mantissas.toList.map fun m => (Quantity.make (Decimal.make m.toInt s.scale) s.unit).adopt

def sumTail (m : Array Int32) (i : Nat) (acc : Int64) : Int64 :=
  if h : i < m.size then
    sumTail m (i + 1) (acc + m[i].toInt64)
  else
    acc
termination_by m.size - i

def sumLoop4 (m : Array Int32) (i : Nat) (a0 a1 a2 a3 : Int64) : Int64 :=
  if h : i + 3 < m.size then
    sumLoop4 m (i + 4)
      (a0 + m[i].toInt64)
      (a1 + m[i + 1].toInt64)
      (a2 + m[i + 2].toInt64)
      (a3 + m[i + 3].toInt64)
  else
    sumTail m i ((a0 + a1) + (a2 + a3))
termination_by m.size - i

private theorem int32_toInt64_toInt (x : Int32) : x.toInt64.toInt = x.toInt := by
  exact Int32.toInt_toInt64 x

private theorem int32_bounds (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  omega

private theorem sumTail_toInt (m : Array Int32) (i : Nat) (acc : Int64)
    (hbound : -(i : Int) * 2147483648 ≤ acc.toInt ∧ acc.toInt ≤ (i : Int) * 2147483648)
    (hsize : m.size < 2147483648) :
    (sumTail m i acc).toInt = acc.toInt + ((m.toList.drop i).map Int32.toInt).foldl (· + ·) 0 := by
  unfold sumTail
  split
  · rename_i hi
    have hdrop : m.toList.drop i = m[i] :: m.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    rw [hdrop, List.map_cons, List.foldl_cons, Int.zero_add, int_foldl_add_shift]
    have hb := int32_bounds m[i]
    have hcast := int32_toInt64_toInt m[i]
    have hadd : (acc + m[i].toInt64).toInt = acc.toInt + m[i].toInt := by
      rw [← hcast]
      exact QuantitySeries.int64_add_toInt_of_bounds acc m[i].toInt64 (by omega) (by omega)
    rw [sumTail_toInt m (i + 1) (acc + m[i].toInt64) (by rw [hadd]; omega) hsize, hadd]
    omega
  · rename_i hge
    have hdrop : m.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    simp [hdrop]
termination_by m.size - i

private theorem sumLoop4_toInt (m : Array Int32) (i : Nat) (a0 a1 a2 a3 : Int64)
    (h0 : -(i : Int) * 536870912 ≤ a0.toInt ∧ a0.toInt ≤ (i : Int) * 536870912)
    (h1 : -(i : Int) * 536870912 ≤ a1.toInt ∧ a1.toInt ≤ (i : Int) * 536870912)
    (h2 : -(i : Int) * 536870912 ≤ a2.toInt ∧ a2.toInt ≤ (i : Int) * 536870912)
    (h3 : -(i : Int) * 536870912 ≤ a3.toInt ∧ a3.toInt ≤ (i : Int) * 536870912)
    (hsize : m.size < 2147483648) (hi_le : i ≤ m.size) :
    (sumLoop4 m i a0 a1 a2 a3).toInt =
      a0.toInt + a1.toInt + a2.toInt + a3.toInt + ((m.toList.drop i).map Int32.toInt).foldl (· + ·) 0 := by
  unfold sumLoop4
  split
  · rename_i hi
    have hdrop0 : m.toList.drop i = m[i] :: m[i + 1] :: m[i + 2] :: m[i + 3] :: m.toList.drop (i + 4) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hdrop0, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, Int.zero_add, int_foldl_add_shift]
    have hb0 := int32_bounds m[i]
    have hb1 := int32_bounds m[i + 1]
    have hb2 := int32_bounds m[i + 2]
    have hb3 := int32_bounds m[i + 3]
    have hc0 := int32_toInt64_toInt m[i]
    have hc1 := int32_toInt64_toInt m[i + 1]
    have hc2 := int32_toInt64_toInt m[i + 2]
    have hc3 := int32_toInt64_toInt m[i + 3]
    have ha0 : (a0 + m[i].toInt64).toInt = a0.toInt + m[i].toInt := by
      rw [← hc0]; exact QuantitySeries.int64_add_toInt_of_bounds a0 _ (by omega) (by omega)
    have ha1 : (a1 + m[i + 1].toInt64).toInt = a1.toInt + m[i + 1].toInt := by
      rw [← hc1]; exact QuantitySeries.int64_add_toInt_of_bounds a1 _ (by omega) (by omega)
    have ha2 : (a2 + m[i + 2].toInt64).toInt = a2.toInt + m[i + 2].toInt := by
      rw [← hc2]; exact QuantitySeries.int64_add_toInt_of_bounds a2 _ (by omega) (by omega)
    have ha3 : (a3 + m[i + 3].toInt64).toInt = a3.toInt + m[i + 3].toInt := by
      rw [← hc3]; exact QuantitySeries.int64_add_toInt_of_bounds a3 _ (by omega) (by omega)
    rw [sumLoop4_toInt m (i + 4) _ _ _ _ (by rw [ha0]; omega) (by rw [ha1]; omega)
      (by rw [ha2]; omega) (by rw [ha3]; omega) hsize (by omega), ha0, ha1, ha2, ha3]
    omega
  · have h01 : (a0 + a1).toInt = a0.toInt + a1.toInt :=
      QuantitySeries.int64_add_toInt_of_bounds a0 a1 (by omega) (by omega)
    have h23 : (a2 + a3).toInt = a2.toInt + a3.toInt :=
      QuantitySeries.int64_add_toInt_of_bounds a2 a3 (by omega) (by omega)
    have h0123 : ((a0 + a1) + (a2 + a3)).toInt = a0.toInt + a1.toInt + a2.toInt + a3.toInt := by
      have := QuantitySeries.int64_add_toInt_of_bounds (a0 + a1) (a2 + a3) (by rw [h01, h23]; omega) (by rw [h01, h23]; omega)
      rw [this, h01, h23]; omega
    rw [sumTail_toInt m i ((a0 + a1) + (a2 + a3)) (by rw [h0123]; omega) hsize, h0123]
termination_by m.size - i

/-- 100% exact sum using 4-way unrolled bounds-proofed widening `Int32 → Int64` accumulation (zero overflow up to 2^31 elements). -/
def sum (s : CompactSeries k κ) : Quantity k κ :=
  if s.mantissas.size == 0 then (Quantity.make 0 s.unit).adopt
  else
    let total := sumLoop4 s.mantissas 0 0 0 0 0
    (Quantity.make (Decimal.make total.toInt s.scale) s.unit).adopt

/-- **Exactness theorem**: for any series with `< 2^31` elements, `CompactSeries.sum` agrees identically with summing every element's `Quantity.value`. -/
theorem sum_value (s : CompactSeries k κ) (h : s.mantissas.size < 2147483648) :
    s.sum.value = (s.toList.map Quantity.value).foldl (· + ·) 0 := by
  unfold sum toList
  have hmap : (s.mantissas.toList.map fun m => ((Quantity.make (Decimal.make m.toInt s.scale) s.unit).adopt : Quantity k κ)) =
      (s.mantissas.toList.map Int32.toInt).map fun m => ((Quantity.make (Decimal.make m s.scale) s.unit).adopt : Quantity k κ) := by
    rw [List.map_map]; rfl
  rw [hmap, map_value_foldl_eq]
  split
  · rename_i h0
    have hnil : s.mantissas.toList = [] := by
      have : s.mantissas.size = 0 := by simpa using h0
      exact Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero this)
    simp [hnil, Quantity.value_adopt, Quantity.value_make]
  · dsimp only
    rw [sumLoop4_toInt s.mantissas 0 0 0 0 0 (by decide) (by decide) (by decide) (by decide) h (Nat.zero_le _)]
    simp [Quantity.value_adopt, Quantity.value_make, Decimal.val_make]

def scaleLoop (src : @& Array Int32) (fk : Int64) (i : Nat) (acc : Array Int64) : Array Int64 :=
  if h : i < src.size then
    scaleLoop src fk (i + 1) (acc.push (src[i].toInt64 * fk))
  else
    acc
termination_by src.size - i

private theorem scaleLoop_size (src : Array Int32) (fk : Int64) (i : Nat) (acc : Array Int64) (hi : i ≤ src.size) :
    (scaleLoop src fk i acc).size = acc.size + (src.size - i) := by
  unfold scaleLoop
  split
  · rename_i hlt
    rw [scaleLoop_size src fk (i + 1) _ (by omega), Array.size_push]; omega
  · omega
termination_by src.size - i

private theorem scaleLoop_getElem (src : Array Int32) (fk : Int64) (i : Nat) (acc : Array Int64)
    (hacc : acc.size = i) (hi : i ≤ src.size)
    (hprev : ∀ j (hj : j < i), acc[j]'(by omega) = src[j].toInt64 * fk)
    (k : Nat) (hk : k < src.size) :
    (scaleLoop src fk i acc)[k]'(by rw [scaleLoop_size src fk i acc hi]; omega) = src[k].toInt64 * fk := by
  unfold scaleLoop
  split
  · rename_i hlt
    apply scaleLoop_getElem src fk (i + 1) (acc.push (src[i].toInt64 * fk))
      (by simp [hacc]) (by omega)
    · intro j hj
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by omega)]; exact hprev j hji
      · have hjeq : j = i := by omega
        subst hjeq; simp only [← hacc, Array.getElem_push_eq]
  · have : k < i := by omega
    exact hprev k this
termination_by src.size - i

/-- Columnar exact scaling of all `Int32` mantissas by `k : Int32` into `QuantitySeries` (`Int64`, zero overflow, zero closure). -/
def scaleInt32 (s : CompactSeries k κ) (factor : Int32) : QuantitySeries k κ :=
  let fk := factor.toInt64
  ⟨s.unit, s.scale, scaleLoop s.mantissas fk 0 (Array.mkEmpty s.mantissas.size)⟩

private theorem int32_mul_bounds {a b : Int}
    (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb : -2147483648 ≤ b ∧ b ≤ 2147483647) :
    -9223372036854775808 ≤ a * b ∧ a * b ≤ 9223372036854775807 := by
  have h1 : a.natAbs ≤ 2147483648 := by omega
  have h2 : b.natAbs ≤ 2147483648 := by omega
  have h3 : (a * b).natAbs ≤ 4611686018427387904 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul h1 h2) (by decide)
  omega

/-- **Exactness theorem**: every element of `scaleInt32` has exact value `m * factor` (zero overflow for all `Int32 × Int32`). -/
theorem scaleInt32_getElem (s : CompactSeries k κ) (factor : Int32) (i : Nat) (hi : i < s.mantissas.size) :
    ((s.scaleInt32 factor).mantissas[i]'(by
      simp only [scaleInt32]; rw [scaleLoop_size _ _ _ _ (Nat.zero_le _)]; simp; exact hi)).toInt =
      s.mantissas[i].toInt * factor.toInt := by
  have hget := scaleLoop_getElem s.mantissas factor.toInt64 0 (Array.mkEmpty s.mantissas.size)
    (by simp) (Nat.zero_le _) (fun j hj => by omega) i hi
  simp only [scaleInt32, hget]
  have hm := int32_bounds s.mantissas[i]
  have hf := int32_bounds factor
  have hmc := int32_toInt64_toInt s.mantissas[i]
  have hfc := int32_toInt64_toInt factor
  have hb := int32_mul_bounds hm hf
  rw [Int64.toInt_mul, hmc, hfc]
  exact Int.bmod_eq_of_le (by omega) (by omega)

def addLoop (a b : @& Array Int32) (hsz : a.size = b.size) (i : Nat) (acc : Array Int64) : Array Int64 :=
  if h : i < a.size then
    addLoop a b hsz (i + 1) (acc.push (a[i].toInt64 + (b[i]'(by omega)).toInt64))
  else
    acc
termination_by a.size - i

private theorem addLoop_size (a b : Array Int32) (hsz : a.size = b.size) (i : Nat) (acc : Array Int64) (hi : i ≤ a.size) :
    (addLoop a b hsz i acc).size = acc.size + (a.size - i) := by
  unfold addLoop
  split
  · rename_i hlt
    rw [addLoop_size a b hsz (i + 1) _ (by omega), Array.size_push]; omega
  · omega
termination_by a.size - i

private theorem addLoop_getElem (a b : Array Int32) (hsz : a.size = b.size) (i : Nat) (acc : Array Int64)
    (hacc : acc.size = i) (hi : i ≤ a.size)
    (hprev : ∀ j (hj : j < i), acc[j]'(by omega) = a[j].toInt64 + (b[j]'(by omega)).toInt64)
    (k : Nat) (hk : k < a.size) :
    (addLoop a b hsz i acc)[k]'(by rw [addLoop_size a b hsz i acc hi]; omega) =
      a[k].toInt64 + (b[k]'(by omega)).toInt64 := by
  unfold addLoop
  split
  · rename_i hlt
    apply addLoop_getElem a b hsz (i + 1) (acc.push (a[i].toInt64 + (b[i]'(by omega)).toInt64))
      (by simp [hacc]) (by omega)
    · intro j hj
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by omega)]; exact hprev j hji
      · have hjeq : j = i := by omega
        subst hjeq; simp only [← hacc, Array.getElem_push_eq]
  · have : k < i := by omega
    exact hprev k this
termination_by a.size - i

/-- Columnar exact elementwise addition of two same-unit, same-scale `CompactSeries` into `QuantitySeries` (`Int64`, zero overflow, zero closure). -/
def addSame? (a b : CompactSeries k κ) : Option (QuantitySeries k κ) :=
  if h : a.unit = b.unit ∧ a.scale = b.scale ∧ a.mantissas.size = b.mantissas.size then
    some ⟨a.unit, a.scale, addLoop a.mantissas b.mantissas h.2.2 0 (Array.mkEmpty a.mantissas.size)⟩
  else none

/-- **Exactness theorem**: every element of `addSame?` is exact `a[i] + b[i]` (zero overflow for all `Int32 + Int32`). -/
theorem addSame?_getElem {a b : CompactSeries k κ} {r : QuantitySeries k κ} (h : a.addSame? b = some r)
    (i : Nat) (hi : i < a.mantissas.size) :
    ∃ (hr : i < r.mantissas.size) (hb : i < b.mantissas.size),
      r.mantissas[i].toInt = a.mantissas[i].toInt + b.mantissas[i].toInt := by
  unfold addSame? at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq] at h; subst h
    have hsz : (addLoop a.mantissas b.mantissas hcond.2.2 0 (Array.mkEmpty a.mantissas.size)).size = a.mantissas.size := by
      rw [addLoop_size _ _ _ _ _ (Nat.zero_le _)]; simp
    refine ⟨by dsimp only; rw [hsz]; exact hi, by omega, ?_⟩
    have hget := addLoop_getElem a.mantissas b.mantissas hcond.2.2 0 (Array.mkEmpty a.mantissas.size)
      (by simp) (Nat.zero_le _) (fun j hj => by omega) i hi
    dsimp only; rw [hget]
    have ha := int32_bounds a.mantissas[i]
    have hb := int32_bounds (b.mantissas[i]'(by omega))
    have hac := int32_toInt64_toInt a.mantissas[i]
    have hbc := int32_toInt64_toInt (b.mantissas[i]'(by omega))
    rw [QuantitySeries.int64_add_toInt_of_bounds _ _ (by rw [hac, hbc]; omega) (by rw [hac, hbc]; omega), hac, hbc]
  · simp at h

end CompactSeries

end Quantity
