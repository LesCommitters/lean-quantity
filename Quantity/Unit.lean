module

public import Quantity.Text
public import Quantity.Decimal

@[expose] public section
/-!
# Units: a dimension and an exact positive factor, read from formal or jargon text

A unit is a dimension and an exact positive factor of the dimension's base unit: a power of ten (`k€` is `€` at 10³, `%` the
dimensionless dimension at 10⁻², `bp` at 10⁻⁴), a decimal (`ft` is `0.3048 m`), or any rational (the degree Fahrenheit is
`5/9 K`). Units multiply as their dimensions do, factors multiplying. Factors are rationals, so equal factors are equal
fields: two units are equal exactly when they are the same unit. Jargon is a declared table (no implicit SI prefixes): a token the table
names reads as its entry, any other as a base name. The text is `·`, `*` or `/` between factors, each `t`, `t^n` or
`t²`/`t³` (superscripts).
-/

namespace Quantity

/-- Sentinel value for `QUnit'.pow10` when `factor` is not `10^s` for `-18 ≤ s ≤ 18`. -/
def notPow10 : Int8 := 127

/-- Check whether `n = 10^k` with `k < fuel`. -/
def pow10Nat : Nat → Nat → Option Nat
  | _, 0 => none
  | n, f + 1 => if n = 1 then some 0 else if n % 10 = 0 then (pow10Nat (n / 10) f).map (· + 1) else none

theorem pow10Nat_some {n f k : Nat} (h : pow10Nat n f = some k) : n = 10 ^ k ∧ k < f := by
  induction f generalizing n k with
  | zero => simp [pow10Nat] at h
  | succ f ih =>
    unfold pow10Nat at h
    split at h
    · rename_i hn; simp at h; subst h hn; exact ⟨rfl, Nat.zero_lt_succ f⟩
    · split at h
      · rename_i _ hmod
        cases hm : pow10Nat (n / 10) f with
        | none => rw [hm] at h; simp at h
        | some j =>
          rw [hm] at h; simp at h; subst h
          obtain ⟨hj, hlt⟩ := ih hm
          exact ⟨by rw [Nat.pow_succ, ← hj]; omega, Nat.succ_lt_succ hlt⟩
      · simp at h

/-- Canonical unboxed `Int8` exponent `s` when `r = 10^s` for `-18 ≤ s ≤ 18`, else `notPow10` (`127`). -/
def factorPow10 (r : Rat) : Int8 :=
  if r.den = 1 then
    if r.num = 1 then 0
    else if 0 < r.num then
      match pow10Nat r.num.toNat 19 with
      | some k => Int8.ofInt (k : Int)
      | none => notPow10
    else notPow10
  else if r.num = 1 then
    match pow10Nat r.den 19 with
    | some k => Int8.ofInt (-(k : Int))
    | none => notPow10
  else notPow10

/-- Canonical unboxed `Int64` integer factor when `r.den = 1` and `1 ≤ r.num ≤ 2×10⁹`, else `0`. -/
def factorSmallInt (r : Rat) : Int64 :=
  if r.den = 1 ∧ 1 ≤ r.num ∧ r.num ≤ 2000000000 then Int64.ofInt r.num else 0

theorem bmod8_eq {x : Int} (hlo : -128 ≤ x) (hhi : x < 128) : x.bmod (2 ^ 8) = x :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem factorPow10_eq {r : Rat} (h : factorPow10 r ≠ notPow10) :
    r = (10 : Rat) ^ (factorPow10 r).toInt ∧ -18 ≤ (factorPow10 r).toInt ∧ (factorPow10 r).toInt ≤ 18 := by
  have hr : r = (r.num : Rat) / (r.den : Rat) := by
    conv => lhs; rw [← Rat.num_divInt_den r]
    rw [Rat.divInt_eq_div]; rfl
  unfold factorPow10 at h ⊢
  split at h
  · rename_i hden
    simp only [hden, ↓reduceIte]
    split at h
    · rename_i hnum
      simp only [hnum, ↓reduceIte]
      rw [hr, hden, hnum]; exact ⟨by simp [Rat.div_def]; grind, by decide, by decide⟩
    · rename_i hnum
      simp only [hnum, ↓reduceIte]
      split at h
      · rename_i hpos
        simp only [hpos, ↓reduceIte]
        cases hp : pow10Nat r.num.toNat 19 with
        | none => rw [hp] at h; exact absurd rfl h
        | some k =>
          obtain ⟨hk, hlt⟩ := pow10Nat_some hp
          have hk8 : (Int8.ofInt (k : Int)).toInt = (k : Int) := by
            rw [Int8.toInt_ofInt]; exact bmod8_eq (by omega) (by omega)
          simp only [hk8]
          refine ⟨?_, by omega, by omega⟩
          rw [hr, hden, Rat.zpow_natCast]
          have hnum_eq : r.num = ((10 ^ k : Nat) : Int) := by omega
          rw [hnum_eq]; push_cast; grind
      · exact absurd rfl h
  · rename_i hden
    simp only [hden, ↓reduceIte]
    split at h
    · rename_i hnum
      simp only [hnum, ↓reduceIte]
      cases hp : pow10Nat r.den 19 with
      | none => rw [hp] at h; exact absurd rfl h
      | some k =>
        obtain ⟨hk, hlt⟩ := pow10Nat_some hp
        have hk8 : (Int8.ofInt (-(k : Int))).toInt = -(k : Int) := by
          rw [Int8.toInt_ofInt]; exact bmod8_eq (by omega) (by omega)
        simp only [hk8]
        refine ⟨?_, by omega, by omega⟩
        rw [hr, hnum, hk, Rat.zpow_neg, Rat.zpow_natCast]; push_cast; grind
    · exact absurd rfl h

theorem factorSmallInt_eq {r : Rat} (h : factorSmallInt r ≠ 0) :
    r = ((factorSmallInt r).toInt : Rat) ∧ 1 ≤ (factorSmallInt r).toInt ∧ (factorSmallInt r).toInt ≤ 2000000000 := by
  have hr : r = (r.num : Rat) / (r.den : Rat) := by
    conv => lhs; rw [← Rat.num_divInt_den r]
    rw [Rat.divInt_eq_div]; rfl
  unfold factorSmallInt at h ⊢
  split at h
  · rename_i hcond
    simp only [hcond, and_self, ↓reduceIte]
    have h64 : (Int64.ofInt r.num).toInt = r.num := by
      rw [Int64.toInt_ofInt]; exact bmod64_eq (by omega) (by omega)
    rw [h64]
    refine ⟨?_, hcond.2.1, hcond.2.2⟩
    rw [hcond.1] at hr; conv => lhs; rw [hr]
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]; grind
  · exact absurd rfl h

/-- A unit: a dimension and an exact positive factor (an amount `v` in it is `v × factor` of the dimension's base unit).
Carries canonical unboxed scalar metadata (`pow10`, `smallInt`) uniquely determined by `factor` for O(1) unit ops. -/
structure QUnit' where
  dimension : Dimension
  factor : Rat
  pos : 0 < factor
  pow10 : Int8 := factorPow10 factor
  smallInt : Int64 := factorSmallInt factor
  pow10_eq : pow10 = factorPow10 factor := by rfl
  smallInt_eq : smallInt = factorSmallInt factor := by rfl

def invRat3 : Rat := ⟨1, 3, by decide, by decide⟩
def invRat7 : Rat := ⟨1, 7, by decide, by decide⟩
def invRat9 : Rat := ⟨1, 9, by decide, by decide⟩
def invRat11 : Rat := ⟨1, 11, by decide, by decide⟩
def invRat13 : Rat := ⟨1, 13, by decide, by decide⟩

def invNatRat (d : Nat) (hd : d ≠ 0) : Rat :=
  if d = 3 then invRat3
  else if d = 7 then invRat7
  else if d = 9 then invRat9
  else if d = 11 then invRat11
  else if d = 13 then invRat13
  else ⟨1, d, hd, by simp⟩

theorem invNatRat_eq (d : Nat) (hd : d ≠ 0) :
    invNatRat d hd = (⟨1, d, hd, by simp⟩ : Rat) := by
  unfold invNatRat
  split <;> rename_i h1
  · subst h1; rfl
  · split <;> rename_i h2
    · subst h2; rfl
    · split <;> rename_i h3
      · subst h3; rfl
      · split <;> rename_i h4
        · subst h4; rfl
        · split <;> rename_i h5
          · subst h5; rfl
          · rfl

/-- Zero-`Rat.div`, zero-`gcd`, zero-`factorPow10` constructor for `1 / d` factor when `d > 1` and `d % 10 ≠ 0`. -/
def QUnit'.ofInvNat (k : Dimension) (d : Nat) (hgt : 1 < d) (hmod : d % 10 ≠ 0) : QUnit' :=
  let r : Rat := invNatRat d (by omega)
  have hr : r = ⟨1, d, by omega, by simp⟩ := invNatRat_eq d (by omega)
  have hpos : (0 : Rat) < r := by
    rw [hr]
    have h1 : (⟨1, d, by omega, by simp⟩ : Rat) = (1 : Rat) / (d : Rat) := by
      have := Rat.num_divInt_den (⟨1, d, by omega, by simp⟩ : Rat); rw [Rat.divInt_eq_div] at this
      push_cast at this; exact this.symm
    rw [h1, Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.2 (by exact_mod_cast (show 0 < d by omega)))
  have hp10 : notPow10 = factorPow10 r := by
    rw [hr]; simp [factorPow10, pow10Nat, show d ≠ 1 by omega, hmod]
  have hsi : (0 : Int64) = factorSmallInt r := by
    rw [hr]; simp [factorSmallInt, show d ≠ 1 by omega]
  ⟨k, r, hpos, notPow10, 0, hp10, hsi⟩

@[simp] theorem QUnit'.ofInvNat_dimension (k : Dimension) (d : Nat) (hgt : 1 < d) (hmod : d % 10 ≠ 0) :
    (QUnit'.ofInvNat k d hgt hmod).dimension = k := rfl

@[simp] theorem QUnit'.ofInvNat_factor (k : Dimension) (d : Nat) (hgt : 1 < d) (hmod : d % 10 ≠ 0) :
    (QUnit'.ofInvNat k d hgt hmod).factor = (1 : Rat) / (d : Rat) := by
  unfold QUnit'.ofInvNat; dsimp only
  rw [invNatRat_eq d (by omega)]
  have h := Rat.num_divInt_den (⟨1, d, by omega, by simp⟩ : Rat)
  rw [Rat.divInt_eq_div] at h
  push_cast at h; exact h.symm

def QUnit'.ofFactor (k : Dimension) (f : Rat) (h : 0 < f) : QUnit' :=
  ⟨k, f, h, factorPow10 f, factorSmallInt f, rfl, rfl⟩

@[simp] theorem QUnit'.ofFactor_dimension (k : Dimension) (f : Rat) (h : 0 < f) : (QUnit'.ofFactor k f h).dimension = k := rfl
@[simp] theorem QUnit'.ofFactor_factor (k : Dimension) (f : Rat) (h : 0 < f) : (QUnit'.ofFactor k f h).factor = f := rfl

@[ext] theorem QUnit'.ext {a b : QUnit'} (hk : a.dimension = b.dimension) (hf : a.factor = b.factor) : a = b := by
  cases a with | mk d1 f1 pos1 p1 s1 hp1 hs1 =>
  cases b with | mk d2 f2 pos2 p2 s2 hp2 hs2 =>
  simp only at hk hf; subst hk hf
  have hp : p1 = p2 := hp1.trans hp2.symm
  have hs : s1 = s2 := hs1.trans hs2.symm
  subst hp hs; rfl

theorem QUnit'.pow10_spec (u : QUnit') (h : u.pow10 ≠ notPow10) :
    u.factor = (10 : Rat) ^ u.pow10.toInt ∧ -18 ≤ u.pow10.toInt ∧ u.pow10.toInt ≤ 18 := by
  rw [u.pow10_eq] at h ⊢; exact factorPow10_eq h

theorem QUnit'.smallInt_spec (u : QUnit') (h : u.smallInt ≠ 0) :
    u.factor = (u.smallInt.toInt : Rat) ∧ 1 ≤ u.smallInt.toInt ∧ u.smallInt.toInt ≤ 2000000000 := by
  rw [u.smallInt_eq] at h ⊢; exact factorSmallInt_eq h

theorem QUnit'.factor_eq_one_of_pow10_zero {u : QUnit'} (h : u.pow10 = 0) : u.factor = 1 := by
  have ⟨hf, _, _⟩ := u.pow10_spec (by rw [h]; decide)
  rw [h] at hf; exact hf

instance : DecidableEq QUnit' := fun a b =>
  if h : a.dimension = b.dimension ∧ a.factor = b.factor then isTrue (QUnit'.ext h.1 h.2)
  else isFalse fun e => h ⟨e ▸ rfl, e ▸ rfl⟩

instance : Hashable QUnit' := ⟨fun u => mixHash (hash u.dimension) (mixHash (hash u.factor.num) (hash u.factor.den))⟩

/-- The power of ten `10^s` of a dimension's base unit (`k€` is `decimal EUR 3`). -/
def QUnit'.decimal (k : Dimension) (s : Int) : QUnit' := QUnit'.ofFactor k ((10 : Rat) ^ s) (Rat.zpow_pos (by decide))
/-- A dimension's base unit (factor `1`). -/
def QUnit'.base (k : Dimension) : QUnit' := ⟨k, 1, by decide, 0, 1, by decide, by decide⟩
def QUnit'.mul (a b : @& QUnit') : QUnit' :=
  if a.pow10 = 0 then
    ⟨a.dimension.mul b.dimension, b.factor, b.pos, b.pow10, b.smallInt, b.pow10_eq, b.smallInt_eq⟩
  else if b.pow10 = 0 then
    ⟨a.dimension.mul b.dimension, a.factor, a.pos, a.pow10, a.smallInt, a.pow10_eq, a.smallInt_eq⟩
  else
    QUnit'.ofFactor (a.dimension.mul b.dimension) (a.factor * b.factor) (Rat.mul_pos a.pos b.pos)

@[simp] theorem QUnit'.mul_dimension (a b : QUnit') : (a.mul b).dimension = a.dimension.mul b.dimension := by
  unfold QUnit'.mul; split
  · rfl
  · split <;> rfl

@[simp] theorem QUnit'.mul_factor (a b : QUnit') : (a.mul b).factor = a.factor * b.factor := by
  unfold QUnit'.mul; split
  · rename_i ha; simp [QUnit'.factor_eq_one_of_pow10_zero ha]
  · split
    · rename_i hb; simp [QUnit'.factor_eq_one_of_pow10_zero hb]
    · rfl

def QUnit'.inv (a : QUnit') : QUnit' :=
  if a.pow10 = 0 then
    ⟨a.dimension.inv, 1, by decide, 0, 1, by decide, by decide⟩
  else
    QUnit'.ofFactor a.dimension.inv a.factor⁻¹ (Rat.inv_pos.2 a.pos)

@[simp] theorem QUnit'.inv_dimension (a : QUnit') : a.inv.dimension = a.dimension.inv := by
  unfold QUnit'.inv; split <;> rfl

@[simp] theorem QUnit'.inv_factor (a : QUnit') : a.inv.factor = a.factor⁻¹ := by
  unfold QUnit'.inv; split
  · rename_i ha; rw [QUnit'.factor_eq_one_of_pow10_zero ha]; grind
  · rfl
def QUnit'.div (a b : QUnit') : QUnit' :=
  if a.pow10 = 0 ∧ b.pow10 = 0 then
    ⟨a.dimension.div b.dimension, 1, by decide, 0, 1, by decide, by decide⟩
  else
    QUnit'.ofFactor (a.dimension.div b.dimension) (a.factor / b.factor) (by
      rw [Rat.div_def]; exact Rat.mul_pos a.pos (Rat.inv_pos.2 b.pos))

@[simp] theorem QUnit'.div_dimension (a b : QUnit') : (a.div b).dimension = a.dimension.div b.dimension := by
  unfold QUnit'.div; split <;> rfl

@[simp] theorem QUnit'.div_factor (a b : QUnit') : (a.div b).factor = a.factor / b.factor := by
  unfold QUnit'.div; split
  · rename_i h
    rw [QUnit'.factor_eq_one_of_pow10_zero h.1, QUnit'.factor_eq_one_of_pow10_zero h.2]; grind
  · rfl
def QUnit'.one : QUnit' := QUnit'.base Dimension.one
instance : Mul QUnit' := ⟨QUnit'.mul⟩
instance : Div QUnit' := ⟨QUnit'.div⟩

/-- A unit raised to an integer power: its dimension's exponents and its factor raised. -/
def QUnit'.pow (u : QUnit') (n : Int) : QUnit' := QUnit'.ofFactor (u.dimension.zpow n) (u.factor ^ n) (Rat.zpow_pos u.pos)

/-- **A unit of a dimension**: the dimension in its type (`QUnit k`), so mismatched dimensions do not compile. -/
abbrev QUnit (k : Dimension) := {u : QUnit' // u.dimension = k}

/-- **The jargon table**: each token's unit (declared by a program or a library: `k€`, `%`, `bp`). -/
abbrev Jargon := List (String × QUnit')

/-- **A jargon table is valid**: each token a valid name (no separator, whitespace or superscript), none twice (blind
round 31: duplicates and tokens ending in `²` were silently shadowed). -/
def Jargon.valid (j : Jargon) : Bool :=
  (j.map (·.1)).all validName && (j.map (·.1)).Nodup

/-- A token's unit: the table's entry, or a declared base name; any other token is refused (a typo
became a new dimension). -/
def readToken (j : Jargon) (bases : List String) (t : String) : Option QUnit' :=
  -- the micro sign (U+00B5) and the Greek mu (U+03BC) are one prefix to readers: each spelling reads a symbol
  -- declared with the other; the declared one is written
  let other := if t.contains 'µ' then t.replace "µ" "μ" else t.replace "μ" "µ"
  match j.lookup t |>.or (if other == t then none else j.lookup other) with
  | some u => some u
  | none => if h : validName t = true then (if bases.contains t then some (QUnit'.base (Dimension.base t h)) else none) else none

/-- A trailing run of superscripts as an exponent (`m²`, `m⁻¹`, `m¹⁰`), and the token before it. -/
def splitSuper (f : String) : String × Option Int :=
  let cs := f.toList
  let sup := (cs.reverse.takeWhile fun c => (superChars.lookup c).isSome).reverse
  if sup.isEmpty then (f, none) else
  (String.ofList (cs.take (cs.length - sup.length)), readExp (String.ofList (sup.filterMap (fun c => List.lookup c superChars))))

/-- **The largest exponent a unit is read with**: `1000`. A unit's power is computed (`km^-999999` is a
three-million-digit factor) before any bound on its size can be checked, so a larger exponent is refused first. -/
def maxUnitExponent : Nat := 1000

/-- About the bits of a unit's factor, numerator and denominator together. -/
def QUnit'.factorBits (u : QUnit') : Nat := u.factor.num.natAbs.log2 + u.factor.den.log2 + 2

/-- **The most bits a unit's factor is computed with** (about 20,000 digits): a unit is a physical scale, and a
larger factor (`eV⁹⁹⁹·eV⁹⁹⁹·…`: seconds for 842 characters) is refused before it is computed. -/
def maxFactorBits : Nat := 65536

/-- A unit raised to `n`, unless its factor would pass `maxFactorBits`: bounded before the power is computed. -/
def QUnit'.boundedPow (u : QUnit') (n : Int) : Option QUnit' :=
  if u.factorBits * n.natAbs > maxFactorBits then none else some (u.pow n)

/-- Two units multiplied, unless their factor would pass `maxFactorBits`: bounded before the product. -/
def QUnit'.boundedMul (a b : QUnit') : Option QUnit' :=
  if a.factorBits + b.factorBits > maxFactorBits then none else some (a.mul b)

/-- One factor: `t`, `t^n` or `t` with superscripts, its exponent at most `maxUnitExponent`. -/
def readFactor (j : Jargon) (bases : List String) (f : String) : Option QUnit' :=
  match f.splitOn "^" with
  | [_] => match splitSuper f with
    -- superscripts that are no exponent (`s⁻`, `m²⁻`) are refused, never dropped
    | (t, none) => if t == f then readToken j bases t else none
    | (t, some e) => if e.natAbs > maxUnitExponent then none else (readToken j bases t).bind (·.boundedPow e)
  | [t, e] => do
    let u ← readToken j bases t; let n ← readExp e
    if n.natAbs > maxUnitExponent then none else u.boundedPow n
  | _ => none

/-- **Reading a unit**: factors joined by `·` or `*`, then at most one `/` followed by one factor, or by factors in
parentheses (`a/(b·c)`, NIST SP 811 6.1.6); `a/b·c` and `a/b/c` are ambiguous, refused (ISO 80000-1); `1` only as the
whole numerator. The table must be valid and every name declared (`bases`). -/
def QUnit'.parseIn (j : Jargon) (bases : List String) (t : String) : Option QUnit' :=
  let prod (s : String) : Option QUnit' :=
    ((s.replace "*" "·").splitOn "·").foldlM (fun acc f => (readFactor j bases f).bind acc.boundedMul) QUnit'.one
  match t.splitOn "/" with
  | [num] => prod num
  | [num, den] => do
    let n ← if num == "1" then some QUnit'.one else prod num
    let d ← if den.startsWith "(" && den.endsWith ")" && den.length > 2 then
        let inner := ((den.drop 1).dropEnd 1).toString
        if inner.contains '(' || inner.contains ')' then none else prod inner
      else if (den.replace "*" "·").contains '·' then none
      else readFactor j bases den
    n.boundedMul d.inv
  | _ => none

/-- **Reads a unit** with a jargon table, refused when the table is not valid (`Jargon.valid`); a vocabulary,
whose table is proved valid, reads with `QUnit'.parseIn` and does not check it again on every text. -/
def QUnit'.parse (j : Jargon) (bases : List String) (t : String) : Option QUnit' :=
  if !j.valid then none else QUnit'.parseIn j bases t

/-- The exponent `s` of a factor that is `10^s`. -/
def powerOfTen? (r : Rat) : Option Int :=
  let rec ofNat (n : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 => if n = 1 then some 0 else if n % 10 = 0 then (ofNat (n / 10) f).map (· + 1) else none
  if r.den = 1 ∧ 0 < r.num then (ofNat r.num.toNat (r.num.toNat + 1)).map Int.ofNat
  else if r.num = 1 then (ofNat r.den (r.den + 1)).map fun e => -(e : Int) else none

/-- A unit as text: its dimension and its factor (`EUR×10^3`, `m×0.3048`, `K×5/9`). -/
def QUnit'.print (u : QUnit') : String :=
  match powerOfTen? u.factor with
  | some 0 => u.dimension.print
  | some s => s!"{u.dimension.print}×10^{s}"
  | none =>
    if h : IsDecimal u.factor then s!"{u.dimension.print}×{Decimal.toText (Decimal.ofRatExact u.factor h)}"
    else s!"{u.dimension.print}×{u.factor.num}/{u.factor.den}"

instance : ToString QUnit' := ⟨QUnit'.print⟩
instance : Repr QUnit' := ⟨fun u _ => .text (toString u)⟩

end Quantity
