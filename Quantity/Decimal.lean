module

@[expose] public section
/-!
# Exact decimals, why an operation has no result, rounding

An amount is an exact decimal: a rational with a finite decimal form (`IsDecimal`). Amounts are rationals, so equal
amounts are equal values (`1.50` and `1.5` are one amount) and the algebraic laws are those of `Rat`.

Operations not defined for every input return their value or the reason it has none (`Outcome`), named by its
meaning (`Undefined`): a zero divisor, a value with no finite decimal form, an argument outside the domain, a result
outside the range. Proved here: a quotient is `nonTerminating` exactly when no decimal equals it
(`Decimal.ofRat?_none`), which happens exactly when its reduced denominator has a prime factor other than 2 and 5.

Rounding is explicit: ten modes (`RoundingMode`), each specified on `Rat.floor` and proved to stay within one step of
the value, half a step for the `half` modes, and to leave integers alone.
-/

namespace Quantity

/-- **Why an operation has no result**, by its meaning. -/
inductive Undefined where
  /-- The value does not exist: `x / 0`, a negative power of zero, shares of a zero total. -/
  | divisionByZero
  /-- The exact value has no finite decimal form (`1/3`, a minute in hours): round it explicitly. -/
  | nonTerminating
  /-- An argument outside the operation's domain (a quantum that is not positive, bounds out of order). -/
  | outOfDomain
  /-- A result outside what a value holds. -/
  | outOfRange
  /-- A rounding asked to change nothing (`unnecessary`) that would change the value. -/
  | inexact
  deriving DecidableEq, Repr, Inhabited

instance : ToString Undefined := ⟨fun
  | .divisionByZero => "division-by-zero"
  | .nonTerminating => "non-terminating"
  | .outOfDomain => "out-of-domain"
  | .outOfRange => "out-of-range"
  | .inexact => "inexact"⟩

/-- **A value, or the reason it has none.** -/
abbrev Outcome (α : Type) := Except Undefined α

/-! ## Decimals -/

/-- A rational is a decimal: some integer over a power of ten. -/
def IsDecimal (r : Rat) : Prop := ∃ (m : Int) (n : Nat), r = (m : Rat) / (10 : Rat) ^ n

theorem ten_pow_pos (n : Nat) : (0 : Rat) < (10 : Rat) ^ n := Rat.pow_pos (by decide)
theorem ten_pow_ne (n : Nat) : (10 : Rat) ^ n ≠ 0 := Rat.ne_of_gt (ten_pow_pos n)

theorem IsDecimal.int (m : Int) : IsDecimal (m : Rat) := ⟨m, 0, by rw [Rat.pow_zero]; grind⟩

theorem IsDecimal.add {a b : Rat} : IsDecimal a → IsDecimal b → IsDecimal (a + b)
  | ⟨m, n, ha⟩, ⟨m', n', hb⟩ => ⟨m * 10 ^ n' + m' * 10 ^ n, n + n', by
      have := ten_pow_ne n; have := ten_pow_ne n'
      subst ha hb; push_cast; grind⟩

theorem IsDecimal.neg {a : Rat} : IsDecimal a → IsDecimal (-a)
  | ⟨m, n, ha⟩ => ⟨-m, n, by subst ha; push_cast; grind⟩

theorem IsDecimal.sub {a b : Rat} (ha : IsDecimal a) (hb : IsDecimal b) : IsDecimal (a - b) := by
  have := ha.add hb.neg; rwa [← Rat.sub_eq_add_neg] at this

theorem IsDecimal.mul {a b : Rat} : IsDecimal a → IsDecimal b → IsDecimal (a * b)
  | ⟨m, n, ha⟩, ⟨m', n', hb⟩ => ⟨m * m', n + n', by
      have := ten_pow_ne n; have := ten_pow_ne n'
      subst ha hb; push_cast; grind⟩

theorem IsDecimal.pow {a : Rat} (h : IsDecimal a) : ∀ n : Nat, IsDecimal (a ^ n)
  | 0 => ⟨1, 0, by rw [Rat.pow_zero, Rat.pow_zero]; grind⟩
  | n + 1 => by rw [Rat.pow_succ]; exact (h.pow n).mul h

theorem IsDecimal.ten_zpow (e : Int) : IsDecimal ((10 : Rat) ^ e) := by
  cases e with
  | ofNat n => exact ⟨10 ^ n, 0, by rw [Int.ofNat_eq_natCast, Rat.zpow_natCast, Rat.pow_zero]; push_cast; grind⟩
  | negSucc n =>
    refine ⟨1, n + 1, ?_⟩
    have : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [this, Rat.zpow_neg, Rat.zpow_natCast]; have := ten_pow_ne (n + 1); push_cast; grind

/-! ### Which rationals are decimals: the twos and fives of the denominator -/

/-- A number's factors of `p` removed: how many, and what is left. -/
def stripFactor (p : Nat) (hp : 1 < p) (d : Nat) : Nat × Nat :=
  if h : d ≠ 0 ∧ d % p = 0 then
    let r := stripFactor p hp (d / p)
    (r.1 + 1, r.2)
  else (0, d)
termination_by d
decreasing_by exact Nat.div_lt_self (by omega) hp

theorem stripFactor_spec (p : Nat) (hp : 1 < p) (d : Nat) :
    d = p ^ (stripFactor p hp d).1 * (stripFactor p hp d).2 ∧ (d ≠ 0 → ¬ p ∣ (stripFactor p hp d).2) := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    rw [stripFactor]
    split
    · rename_i h
      have hlt : d / p < d := Nat.div_lt_self (by omega) hp
      obtain ⟨h1, h2⟩ := ih (d / p) hlt
      refine ⟨?_, fun _ => h2 (by
        intro h0; have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2); rw [h0] at this; omega)⟩
      simp only
      have hd := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, ← h1]; rw [Nat.mul_comm]; exact hd.symm
    · rename_i h
      refine ⟨by simp, fun hd hdvd => h ⟨hd, Nat.mod_eq_zero_of_dvd hdvd⟩⟩

/-- A denominator's twos, fives, and the rest. -/
def strip25 (d : Nat) : Nat × Nat × Nat :=
  let t := stripFactor 2 (by decide) d
  let f := stripFactor 5 (by decide) t.2
  (t.1, f.1, f.2)

theorem strip25_spec (d : Nat) :
    d = 2 ^ (strip25 d).1 * 5 ^ (strip25 d).2.1 * (strip25 d).2.2 ∧
    (d ≠ 0 → ¬ 2 ∣ (strip25 d).2.2 ∧ ¬ 5 ∣ (strip25 d).2.2) := by
  obtain ⟨t1, t2⟩ := stripFactor_spec 2 (by decide) d
  obtain ⟨f1, f2⟩ := stripFactor_spec 5 (by decide) (stripFactor 2 (by decide) d).2
  simp only [strip25]
  refine ⟨by rw [Nat.mul_assoc, ← f1]; exact t1, fun hd => ?_⟩
  have hn : (stripFactor 2 (by decide) d).2 ≠ 0 := by intro h0; rw [h0, Nat.mul_zero] at t1; exact hd t1
  refine ⟨fun h2 => t2 hd ?_, f2 hn⟩
  rw [f1]; exact Nat.dvd_mul_left_of_dvd h2 _

/-- A number with no factor 2 or 5 is coprime to 10. -/
theorem coprime_ten {r : Nat} (h2 : ¬ 2 ∣ r) (h5 : ¬ 5 ∣ r) : Nat.Coprime r 10 := by
  have c2 : Nat.Coprime r 2 := by
    have hd := Nat.gcd_dvd_right r 2
    have hl := Nat.le_of_dvd (by decide) hd
    have : Nat.gcd r 2 = 0 ∨ Nat.gcd r 2 = 1 ∨ Nat.gcd r 2 = 2 := by omega
    rcases this with h | h | h
    · rw [h] at hd; exact absurd hd (by decide)
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_left r 2) h2
  have c5 : Nat.Coprime r 5 := by
    have hd := Nat.gcd_dvd_right r 5
    have hl := Nat.le_of_dvd (by decide) hd
    have : Nat.gcd r 5 = 0 ∨ Nat.gcd r 5 = 1 ∨ Nat.gcd r 5 = 2 ∨ Nat.gcd r 5 = 3 ∨ Nat.gcd r 5 = 4 ∨
        Nat.gcd r 5 = 5 := by omega
    rcases this with h | h | h | h | h | h
    · rw [h] at hd; exact absurd hd (by decide)
    · exact h
    · rw [h] at hd; exact absurd hd (by decide)
    · rw [h] at hd; exact absurd hd (by decide)
    · rw [h] at hd; exact absurd hd (by decide)
    · exact absurd (h ▸ Nat.gcd_dvd_left r 5) h5
  exact (Nat.coprime_mul_iff_right (m := 2) (n := 5)).2 ⟨c2, c5⟩

/-- A divisor of a power of ten has no prime factor but 2 and 5. -/
theorem strip25_rest_of_dvd {d n : Nat} (hd : d ∣ 10 ^ n) : (strip25 d).2.2 = 1 := by
  have hd0 : d ≠ 0 := by intro h; rw [h] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (Nat.ne_of_gt (Nat.pow_pos (n := n) (show 0 < 10 by decide)))
  obtain ⟨e, h⟩ := strip25_spec d
  obtain ⟨h2, h5⟩ := h hd0
  have c := (coprime_ten h2 h5).pow_right n
  have hr : (strip25 d).2.2 ∣ 10 ^ n := Nat.dvd_trans ⟨2 ^ (strip25 d).1 * 5 ^ (strip25 d).2.1, by
    rw [Nat.mul_comm]; exact e⟩ hd
  exact Nat.Coprime.eq_one_of_dvd c hr

/-- The denominator of `m / 10^n` divides `10^n`. -/
theorem den_dvd_ten_pow (m : Int) (n : Nat) : ((m : Rat) / (10 : Rat) ^ n).den ∣ 10 ^ n := by
  have : ((m : Rat) / (10 : Rat) ^ n) = Rat.divInt m ((10 ^ n : Nat) : Int) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [this, Rat.den_divInt]
  have h0 : ((10 ^ n : Nat) : Int) ≠ 0 := by
    have := Nat.pow_pos (n := n) (show 0 < 10 by decide); omega
  simp only [h0, ↓reduceIte]
  have := Nat.div_dvd_of_dvd (Int.gcd_dvd_natAbs_left ((10 ^ n : Nat) : Int) m)
  rwa [Int.natAbs_natCast] at this

/-- **A decimal form of a rational**, when it has one: digits and a number of decimals. -/
def decimalForm? (r : Rat) : Option (Int × Nat) :=
  let s := strip25 r.den
  if s.2.2 = 1 then
    let k := max s.1 s.2.1
    some (r.num * (2 ^ (k - s.1) * 5 ^ (k - s.2.1) : Nat), k)
  else none

theorem decimalForm?_some {r : Rat} {m : Int} {n : Nat} (h : decimalForm? r = some (m, n)) :
    r = (m : Rat) / (10 : Rat) ^ n := by
  dsimp only [decimalForm?] at h
  split at h
  · rename_i hrest
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hm, hn⟩ := h
    subst hm hn
    obtain ⟨e, -⟩ := strip25_spec r.den
    rw [hrest, Nat.mul_one] at e
    -- den · 2^(k-a) · 5^(k-b) = 10^k
    have hk : r.den * (2 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).1) *
        5 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).2.1)) =
        10 ^ max (strip25 r.den).1 (strip25 r.den).2.1 := by
      generalize (strip25 r.den).1 = a at e ⊢; generalize (strip25 r.den).2.1 = b at e ⊢
      rw [e, show (10 : Nat) = 2 * 5 from rfl, Nat.mul_pow]
      rw [show 2 ^ a * 5 ^ b * (2 ^ (max a b - a) * 5 ^ (max a b - b)) =
        (2 ^ a * 2 ^ (max a b - a)) * (5 ^ b * 5 ^ (max a b - b)) by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]]
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 2 <;> omega
    have hden : (r.den : Rat) ≠ 0 := by have := r.den_pos; exact_mod_cast Nat.ne_of_gt this
    have hr : r = (r.num : Rat) / (r.den : Rat) := by
      conv => lhs; rw [← Rat.num_divInt_den r]
      rw [Rat.divInt_eq_div]; rfl
    generalize (2 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).1) *
        5 ^ (max (strip25 r.den).1 (strip25 r.den).2.1 - (strip25 r.den).2.1)) = c at hk ⊢
    generalize max (strip25 r.den).1 (strip25 r.den).2.1 = k at hk ⊢
    have hk' : (r.den : Rat) * (c : Rat) = (10 : Rat) ^ k := by exact_mod_cast hk
    have hc : (c : Rat) ≠ 0 := by intro h0; rw [h0, Rat.mul_zero] at hk'; exact ten_pow_ne k hk'.symm
    rw [← hk']; push_cast
    conv => lhs; rw [hr]
    grind
  · simp at h

theorem decimalForm?_none {r : Rat} (h : decimalForm? r = none) : ¬ IsDecimal r := by
  rintro ⟨m, n, hr⟩
  dsimp only [decimalForm?] at h
  split at h
  · simp at h
  · rename_i hrest
    exact hrest (strip25_rest_of_dvd (hr ▸ den_dvd_ten_pow m n))

theorem isDecimal_iff (r : Rat) : IsDecimal r ↔ (decimalForm? r).isSome := by
  constructor
  · intro h
    cases e : decimalForm? r with
    | none => exact absurd h (decimalForm?_none e)
    | some _ => rfl
  · intro h
    cases e : decimalForm? r with
    | none => rw [e] at h; simp at h
    | some p => exact ⟨p.1, p.2, decimalForm?_some e⟩

theorem isDecimal_iff_strip25 (r : Rat) : IsDecimal r ↔ (strip25 r.den).2.2 = 1 := by
  rw [isDecimal_iff]
  dsimp only [decimalForm?]
  split <;> simp_all

/-- Fast `Decidable (IsDecimal r)`: checks `r.den = 1` in O(1), else `(strip25 r.den).2.2 = 1`
without computing `decimalForm?` powers or multiplying `r.num`. -/
instance (r : Rat) : Decidable (IsDecimal r) :=
  if h1 : r.den = 1 then
    isTrue (by
      have hr : r = (r.num : Rat) / (r.den : Rat) := by
        conv => lhs; rw [← Rat.num_divInt_den r]
        rw [Rat.divInt_eq_div]; rfl
      rw [h1] at hr
      have heq : r = (r.num : Rat) := by grind
      rw [heq]; exact IsDecimal.int r.num)
  else
    decidable_of_iff ((strip25 r.den).2.2 = 1) (isDecimal_iff_strip25 r).symm

/-- Strip trailing base-10 zeros from `m`, incrementing `e` for each factor of 10 removed. -/
def stripZeros (m : Int) (e : Int) : Int × Int :=
  if h : m ≠ 0 ∧ m % 10 = 0 then
    stripZeros (m / 10) (e + 1)
  else
    (m, e)
termination_by m.natAbs
decreasing_by
  have : m = 10 * (m / 10) := by omega
  have : m.natAbs = 10 * (m / 10).natAbs := by omega
  have : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h.1
  omega

theorem ten_zpow_add (a b : Int) : (10 : Rat) ^ (a + b) = (10 : Rat) ^ a * (10 : Rat) ^ b :=
  Rat.zpow_add (show (10 : Rat) ≠ 0 by decide) a b

theorem ten_zpow_ne (e : Int) : (10 : Rat) ^ e ≠ 0 :=
  Rat.ne_of_gt (Rat.zpow_pos (show (0 : Rat) < 10 by decide))

theorem ten_zpow_mul_nat (e : Int) : ∀ n : Nat, ((10 : Rat) ^ e) ^ n = (10 : Rat) ^ (e * (n : Int))
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, ten_zpow_mul_nat e n, ← ten_zpow_add]
    congr 1; push_cast; grind

theorem stripZeros_spec (m e : Int) :
    ((stripZeros m e).1 : Rat) * (10 : Rat) ^ (stripZeros m e).2 = (m : Rat) * (10 : Rat) ^ e ∧
    (m ≠ 0 → (stripZeros m e).1 ≠ 0) ∧
    ((stripZeros m e).1 ≠ 0 → (stripZeros m e).1 % 10 ≠ 0) := by
  induction hn : m.natAbs using Nat.strongRecOn generalizing m e with
  | _ k ih =>
    rw [stripZeros]
    split
    · rename_i h
      have hdiv : m = 10 * (m / 10) := by omega
      have hlt : (m / 10).natAbs < k := by
        have : m.natAbs = 10 * (m / 10).natAbs := by omega
        have : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h.1
        omega
      obtain ⟨hval, hne, hmod⟩ := ih (m / 10).natAbs hlt (m / 10) (e + 1) rfl
      have hne' : m / 10 ≠ 0 := by omega
      refine ⟨?_, fun _ => hne hne', hmod⟩
      rw [hval, ten_zpow_add, Rat.zpow_one]
      have hm : (m : Rat) = ((m / 10 : Int) : Rat) * 10 := by
        have := congrArg (fun x : Int => (x : Rat)) hdiv
        push_cast at this; grind
      rw [hm]; grind
    · rename_i h
      refine ⟨rfl, fun hm => hm, fun hm hmod => h ⟨hm, hmod⟩⟩

/-- Inline scalar bounds for `Decimal.small`: `|m| ≤ 4 × 10^18` (so `m1 ± m2` never overflows `Int64`)
and `|e| ≤ 10^9` (so `e1 ± e2` never overflows `Int32`). -/
def smallMLim : Int := 4000000000000000000
def smallELim : Int := 1000000000
def smallMLim64 : Int64 := 4000000000000000000
def smallNegMLim64 : Int64 := -4000000000000000000
def smallMulLim64 : Int64 := 2000000000
def smallNegMulLim64 : Int64 := -2000000000
def smallELim32 : Int32 := 1000000000
def smallNegELim32 : Int32 := -1000000000

def InSmall (m e : Int) : Prop :=
  -smallMLim ≤ m ∧ m ≤ smallMLim ∧ -smallELim ≤ e ∧ e ≤ smallELim

instance (m e : Int) : Decidable (InSmall m e) :=
  inferInstanceAs (Decidable (-smallMLim ≤ m ∧ m ≤ smallMLim ∧ -smallELim ≤ e ∧ e ≤ smallELim))

theorem bmod64_eq {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem bmod32_eq {x : Int} (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    x.bmod (2 ^ 32) = x :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

theorem int64_mod10_ne_zero {x : Int64} (h : x % 10 ≠ 0) : x.toInt % 10 ≠ 0 := by
  intro hmod
  apply h
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_mod]
  change x.toInt.tmod 10 = 0
  have hk : x.toInt = 10 * (x.toInt / 10) := by omega
  rw [hk, Int.mul_tmod_right]

/-- **An exact decimal amount.** Canonical 2-variant representation (`mantissa * 10^exp`):
- `small m e`: unboxed `Int64` + `Int32` scalar fields (0 pointer fields, 0 `Int` heap allocations!).
- `big m e`: arbitrary-precision `Int` fallback strictly outside `InSmall`.
Equal amounts are equal values (`1.50` is `1.5`), with zero-GCD arithmetic. -/
inductive Decimal where
  | small (m : Int64) (e : Int32)
      (in_small : InSmall m.toInt e.toInt)
      (zero_exp : m = 0 → e = 0)
      (no_trailing_zero : m ≠ 0 → m.toInt % 10 ≠ 0)
  | big (m : Int) (e : Int)
      (out_of_small : ¬ InSmall m e)
      (zero_exp : m = 0 → e = 0)
      (no_trailing_zero : m ≠ 0 → m % 10 ≠ 0)

namespace Decimal

/-- Extract mantissa as `Int`. -/
def mantissa : Decimal → Int
  | .small m _ _ _ _ => m.toInt
  | .big m _ _ _ _ => m

/-- Extract base-10 exponent as `Int`. -/
def exp : Decimal → Int
  | .small _ e _ _ _ => e.toInt
  | .big _ e _ _ _ => e

theorem zero_exp_prop (d : Decimal) : d.mantissa = 0 → d.exp = 0 := by
  cases d with
  | small m e _ hz _ => intro hm; exact congrArg Int32.toInt (hz (Int64.toInt_inj.mp hm))
  | big m e _ hz _ => exact hz

theorem no_trailing_zero_prop (d : Decimal) : d.mantissa ≠ 0 → d.mantissa % 10 ≠ 0 := by
  cases d with
  | small m e _ _ hnt => intro hm; exact hnt (fun h0 => hm (congrArg Int64.toInt h0))
  | big m e _ _ hnt => exact hnt

/-- The exact rational value `mantissa * 10^exp`. -/
def val (d : Decimal) : Rat := (d.mantissa : Rat) * (10 : Rat) ^ d.exp

theorem isDecimal (d : Decimal) : IsDecimal d.val :=
  (IsDecimal.int d.mantissa).mul (IsDecimal.ten_zpow d.exp)

private theorem ten_pow_dvd_of_rat_eq {a b : Int} {n : Nat}
    (h : (a : Rat) * (10 : Rat) ^ n = (b : Rat)) : (a * (10 ^ n : Nat) : Int) = b := by
  have hcast : ((a * (10 ^ n : Nat) : Int) : Rat) = (b : Rat) := by
    push_cast; exact h
  exact Rat.intCast_inj.mp hcast

private theorem rat_zero_of_mul_ten_zpow {m e : Int} (h : (m : Rat) * (10 : Rat) ^ e = 0) : m = 0 := by
  have h10 := ten_zpow_ne e
  have hm : (m : Rat) = 0 := by grind
  exact Rat.intCast_inj.mp hm

private theorem eq_of_mantissa_exp {a b : Decimal} (hm : a.mantissa = b.mantissa) (he : a.exp = b.exp) : a = b := by
  cases a with
  | small am ae ains _ _ =>
    cases b with
    | small bm be bins _ _ =>
      simp only [mantissa, exp] at hm he
      have h1 : am = bm := Int64.toInt_inj.mp hm
      have h2 : ae = be := Int32.toInt_inj.mp he
      subst h1 h2; rfl
    | big bm be bout _ _ =>
      simp only [mantissa, exp] at hm he
      rw [hm, he] at ains; exact absurd ains bout
  | big am ae aout _ _ =>
    cases b with
    | small bm be bins _ _ =>
      simp only [mantissa, exp] at hm he
      rw [← hm, ← he] at bins; exact absurd bins aout
    | big bm be bout _ _ =>
      simp only [mantissa, exp] at hm he
      subst hm he; rfl

@[ext] theorem ext {a b : Decimal} (h : a.val = b.val) : a = b := by
  have az := a.zero_exp_prop
  have ant := a.no_trailing_zero_prop
  have bz := b.zero_exp_prop
  have bnt := b.no_trailing_zero_prop
  simp only [val] at h
  by_cases ha0 : a.mantissa = 0
  · have hae := az ha0
    have hb0 : b.mantissa = 0 := by
      have h0 : (b.mantissa : Rat) * (10 : Rat) ^ b.exp = 0 := by rw [← h, ha0]; push_cast; grind
      exact rat_zero_of_mul_ten_zpow h0
    have hbe := bz hb0
    exact eq_of_mantissa_exp (by omega) (by omega)
  · have hb0 : b.mantissa ≠ 0 := by
      intro hbm
      have h0 : (a.mantissa : Rat) * (10 : Rat) ^ a.exp = 0 := by rw [h, hbm]; push_cast; grind
      exact ha0 (rat_zero_of_mul_ten_zpow h0)
    have hexp : a.exp = b.exp := by
      if hne : a.exp = b.exp then exact hne
      else
        rcases Int.lt_or_gt_of_ne hne with hlt | hgt
        · let d := (b.exp - a.exp).toNat
          have hbe_eq : b.exp = a.exp + (d : Int) := by omega
          rw [hbe_eq, ten_zpow_add, Rat.zpow_natCast] at h
          have h10 := ten_zpow_ne a.exp
          have heq : (b.mantissa : Rat) * (10 : Rat) ^ d = (a.mantissa : Rat) := by grind
          have hint := ten_pow_dvd_of_rat_eq heq
          have hdvd : a.mantissa % 10 = 0 := by
            rw [← hint]
            obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
            rw [hk, Nat.pow_succ]; push_cast; rw [← Int.mul_assoc]; exact Int.mul_emod_left _ 10
          exact absurd hdvd (ant ha0)
        · let d := (a.exp - b.exp).toNat
          have hae_eq : a.exp = b.exp + (d : Int) := by omega
          rw [hae_eq, ten_zpow_add, Rat.zpow_natCast] at h
          have h10 := ten_zpow_ne b.exp
          have heq : (a.mantissa : Rat) * (10 : Rat) ^ d = (b.mantissa : Rat) := by grind
          have hint := ten_pow_dvd_of_rat_eq heq
          have hdvd : b.mantissa % 10 = 0 := by
            rw [← hint]
            obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
            rw [hk, Nat.pow_succ]; push_cast; rw [← Int.mul_assoc]; exact Int.mul_emod_left _ 10
          exact absurd hdvd (bnt hb0)
    have h10 := ten_zpow_ne a.exp
    rw [hexp] at h
    have h10b := ten_zpow_ne b.exp
    have hm : a.mantissa = b.mantissa := Rat.intCast_inj.mp (by grind)
    exact eq_of_mantissa_exp hm hexp

instance : DecidableEq Decimal := fun a b =>
  match a, b with
  | .small m1 e1 _ _ _, .small m2 e2 _ _ _ =>
    if h : m1 = m2 ∧ e1 = e2 then
      isTrue (by obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl)
    else
      isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .big m1 e1 _ _ _, .big m2 e2 _ _ _ =>
    if h : m1 = m2 ∧ e1 = e2 then
      isTrue (by obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl)
    else
      isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .small _ _ _ _ _, .big _ _ _ _ _ => isFalse fun h => by cases h
  | .big _ _ _ _ _, .small _ _ _ _ _ => isFalse fun h => by cases h

instance : Hashable Decimal := ⟨fun d =>
  match d with
  | .small m e _ _ _ => mixHash (hash m) (hash e)
  | .big m e _ _ _ => mixHash (hash m) (hash e)⟩

/-- Construct a canonical `Decimal` from `(m, e)` by stripping trailing base-10 zeros,
packing into unboxed `Decimal.small` whenever `InSmall`. -/
def normalize (m : Int) (e : Int) : Decimal :=
  if hm : m = 0 then
    .small 0 0 (by decide) (fun _ => rfl) (fun h => absurd rfl h)
  else
    let p := stripZeros m e
    have hspec := stripZeros_spec m e
    if hs : InSmall p.1 p.2 then
      let m64 := Int64.ofInt p.1
      let e32 := Int32.ofInt p.2
      have hm64 : m64.toInt = p.1 := by
        dsimp only [m64]; rw [Int64.toInt_ofInt]; exact bmod64_eq (by unfold InSmall smallMLim at hs; omega) (by unfold InSmall smallMLim at hs; omega)
      have he32 : e32.toInt = p.2 := by
        dsimp only [e32]; rw [Int32.toInt_ofInt]; exact bmod32_eq (by unfold InSmall smallELim at hs; omega) (by unfold InSmall smallELim at hs; omega)
      .small m64 e32 (by rw [hm64, he32]; exact hs)
        (fun h0 => absurd (hm64 ▸ congrArg Int64.toInt h0) (hspec.2.1 hm))
        (fun hne => by rw [hm64]; exact hspec.2.2 (hspec.2.1 hm))
    else
      .big p.1 p.2 hs
        (fun hp => absurd hp (hspec.2.1 hm))
        hspec.2.2

theorem val_normalize (m e : Int) : (normalize m e).val = (m : Rat) * (10 : Rat) ^ e := by
  unfold normalize
  split
  · rename_i hm; subst hm; simp only [val, mantissa, exp]; push_cast; grind
  · rename_i hm
    dsimp only
    split
    · rename_i hs
      simp only [val, mantissa, exp]
      have hm64 : (Int64.ofInt (stripZeros m e).1).toInt = (stripZeros m e).1 := by
        rw [Int64.toInt_ofInt]; exact bmod64_eq (by unfold InSmall smallMLim at hs; omega) (by unfold InSmall smallMLim at hs; omega)
      have he32 : (Int32.ofInt (stripZeros m e).2).toInt = (stripZeros m e).2 := by
        rw [Int32.toInt_ofInt]; exact bmod32_eq (by unfold InSmall smallELim at hs; omega) (by unfold InSmall smallELim at hs; omega)
      rw [hm64, he32]; exact (stripZeros_spec m e).1
    · exact (stripZeros_spec m e).1

def ofInt (n : Int) : Decimal := normalize n 0
instance : OfNat Decimal n := ⟨ofInt n⟩
instance : IntCast Decimal := ⟨ofInt⟩

/-- `m × 10^e`: the decimal of digits and a power of ten. Zero is zero at every exponent: no power of ten is
computed for it. -/
def make (m : Int) (e : Int) : Decimal := normalize m e

/-- `make`'s value, whatever the guard: `m × 10^e`. -/
theorem val_make (m e : Int) : (make m e).val = m * (10 : Rat) ^ e := val_normalize m e

/-- Multiply by `10^shift` in O(1) without division or trailing-zero stripping (unboxed `Int64`/`Int32` fast path). -/
def scalePow10 (d : Decimal) (shift : Int) : Decimal :=
  match d with
  | .small m e hins _ hnt =>
    if hm : m = 0 then
      .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if hs : -smallELim ≤ e.toInt + shift ∧ e.toInt + shift ≤ smallELim then
      let ne := Int32.ofInt (e.toInt + shift)
      have hne : ne.toInt = e.toInt + shift := by
        dsimp only [ne]; rw [Int32.toInt_ofInt]
        exact bmod32_eq (by unfold smallELim at hs; omega) (by unfold smallELim at hs; omega)
      .small m ne
        (by rw [hne]; exact ⟨hins.1, hins.2.1, hs.1, hs.2⟩)
        (fun h0 => absurd h0 hm)
        hnt
    else
      .big m.toInt (e.toInt + shift)
        (fun h => hs ⟨h.2.2.1, h.2.2.2⟩)
        (fun h0 => absurd (Int64.toInt_inj.mp h0) hm)
        (fun h0 => hnt (fun h1 => h0 (congrArg Int64.toInt h1)))
  | .big m e _ _ hnt =>
    if hm : m = 0 then
      .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if hs : InSmall m (e + shift) then
      let m64 := Int64.ofInt m
      let e32 := Int32.ofInt (e + shift)
      have hm64 : m64.toInt = m := by
        dsimp only [m64]; rw [Int64.toInt_ofInt]
        exact bmod64_eq (by unfold InSmall smallMLim at hs; omega) (by unfold InSmall smallMLim at hs; omega)
      have he32 : e32.toInt = e + shift := by
        dsimp only [e32]; rw [Int32.toInt_ofInt]
        exact bmod32_eq (by unfold InSmall smallELim at hs; omega) (by unfold InSmall smallELim at hs; omega)
      .small m64 e32 (by rw [hm64, he32]; exact hs)
        (fun h0 => absurd (hm64 ▸ congrArg Int64.toInt h0) hm)
        (fun _ => by rw [hm64]; exact hnt hm)
    else
      .big m (e + shift) hs (fun h0 => absurd h0 hm) hnt

@[simp] theorem val_scalePow10 (d : Decimal) (shift : Int) :
    (d.scalePow10 shift).val = d.val * (10 : Rat) ^ shift := by
  cases d with
  | small m e hins _ hnt =>
    simp only [scalePow10]
    split
    · rename_i hm; simp only [val, mantissa, exp, hm]; push_cast; grind
    · split
      · rename_i hm hs
        simp only [val, mantissa, exp]
        have hne : (Int32.ofInt (e.toInt + shift)).toInt = e.toInt + shift := by
          rw [Int32.toInt_ofInt]; exact bmod32_eq (by unfold smallELim at hs; omega) (by unfold smallELim at hs; omega)
        rw [hne, ten_zpow_add]; grind
      · simp only [val, mantissa, exp, ten_zpow_add]; grind
  | big m e _ _ hnt =>
    simp only [scalePow10]
    split
    · rename_i hm; simp only [val, mantissa, exp, hm]; push_cast; grind
    · split
      · rename_i hm hs
        simp only [val, mantissa, exp]
        have hm64 : (Int64.ofInt m).toInt = m := by
          rw [Int64.toInt_ofInt]; exact bmod64_eq (by unfold InSmall smallMLim at hs; omega) (by unfold InSmall smallMLim at hs; omega)
        have he32 : (Int32.ofInt (e + shift)).toInt = e + shift := by
          rw [Int32.toInt_ofInt]; exact bmod32_eq (by unfold InSmall smallELim at hs; omega) (by unfold InSmall smallELim at hs; omega)
        rw [hm64, he32, ten_zpow_add]; grind
      · simp only [val, mantissa, exp, ten_zpow_add]; grind

theorem mul_bound_2e9 {x y : Int}
    (hx : -(2000000000 : Int) ≤ x ∧ x ≤ 2000000000)
    (hy : -(2000000000 : Int) ≤ y ∧ y ≤ 2000000000) :
    -(4000000000000000000 : Int) ≤ x * y ∧ x * y ≤ 4000000000000000000 := by
  have hx' : x.natAbs ≤ 2000000000 := by omega
  have hy' : y.natAbs ≤ 2000000000 := by omega
  have hmul : (x * y).natAbs ≤ 4000000000000000000 := by
    rw [Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul hx' hy') (by decide)
  omega

/-- Top-level `Int64`/`Int32` constants so Lean emits direct C loads instead of `lean_uint64_once` atomic cells. -/
def i64Zero : Int64 := 0
def i64One : Int64 := 1
def i64Ten : Int64 := 10
def i64Hundred : Int64 := 100
def i32Zero : Int32 := 0
def i32One : Int32 := 1
def i32Two : Int32 := 2
def i32Nine : Int32 := 9
@[simp] theorem i64Zero_eq : i64Zero = 0 := rfl
@[simp] theorem i64One_eq : i64One = 1 := rfl
@[simp] theorem i64Ten_eq : i64Ten = 10 := rfl
@[simp] theorem i64Hundred_eq : i64Hundred = 100 := rfl
@[simp] theorem i32Zero_eq : i32Zero = 0 := rfl
@[simp] theorem i32One_eq : i32One = 1 := rfl
@[simp] theorem i32Two_eq : i32Two = 2 := rfl
@[simp] theorem i32Nine_eq : i32Nine = 9 := rfl

/-- Inline `UInt64` `% 10 ≠ 0` check (compiles to `umulh` magic multiply, zero `lean_int64_mod` / `sdiv`). -/
@[inline] def notDiv10 (s : Int64) : Bool :=
  (if s < i64Zero then (-s).toUInt64 else s.toUInt64) % 10 != 0

theorem int64_toUInt64_toNat_of_nonneg (x : Int64) (h : 0 ≤ x.toInt) : (x.toUInt64.toNat : Int) = x.toInt := by
  have h1 : x.toInt = x.toBitVec.toInt := rfl
  have h2 : x.toUInt64.toNat = x.toBitVec.toNat := rfl
  have hlt := x.toBitVec.isLt
  rw [h1, BitVec.toInt_eq_toNat_bmod, Int.bmod_def] at h ⊢
  rw [h2]
  have hmod : (x.toBitVec.toNat : Int) % (2 ^ 64 : Nat) = (x.toBitVec.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod] at h ⊢
  split at h <;> split <;> omega

theorem uint64_toInt64_toInt_of_le (a : UInt64) (h : a.toNat < 2 ^ 63) : a.toInt64.toInt = (a.toNat : Int) := by
  have h1 : a.toInt64.toInt = a.toBitVec.toInt := rfl
  have h2 : a.toNat = a.toBitVec.toNat := rfl
  rw [h1, BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
  have hmod : (a.toBitVec.toNat : Int) % (2 ^ 64 : Nat) = (a.toBitVec.toNat : Int) :=
    Int.emod_eq_of_lt (by omega) (by rw [← h2]; omega)
  rw [hmod]
  split <;> omega

theorem notDiv10_spec {s : Int64} (h : notDiv10 s = true) (hlo : smallNegMLim64 ≤ s) : s.toInt % 10 ≠ 0 := by
  have hlo' : -(4000000000000000000 : Int) ≤ s.toInt := Int64.le_iff_toInt_le.mp hlo
  have hhi' : s.toInt < 2 ^ 63 := s.toInt_lt
  unfold notDiv10 at h
  simp only [bne_iff_ne, ne_eq] at h
  split at h
  · rename_i hneg
    have hlt : s.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
    have hns : (-s).toInt = -s.toInt := by
      rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
    have hnat : ((-s).toUInt64.toNat : Int) = -s.toInt := by
      rw [int64_toUInt64_toNat_of_nonneg (-s) (by omega), hns]
    intro hmod
    apply h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod]
    change (-s).toUInt64.toNat % 10 = 0
    omega
  · rename_i hneg
    have hge : 0 ≤ s.toInt := Int64.le_iff_toInt_le.mp (Int64.not_lt.mp hneg)
    have hnat : (s.toUInt64.toNat : Int) = s.toInt := int64_toUInt64_toNat_of_nonneg s hge
    intro hmod
    apply h
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod]
    change s.toUInt64.toNat % 10 = 0
    omega
def i64Pow10_1 : Int64 := 10
def i64Pow10_2 : Int64 := 100
def i64Pow10_3 : Int64 := 1000
def i64Pow10_4 : Int64 := 10000
def i64Pow10_5 : Int64 := 100000
def i64Pow10_6 : Int64 := 1000000
def i64Pow10_7 : Int64 := 10000000
def i64Pow10_8 : Int64 := 100000000
def i64Pow10_9 : Int64 := 1000000000

/-- O(1) unboxed `Int64` power of 10 for `0 ≤ d ≤ 9` directly on `Int32` (C `switch`, zero `lean_once`!). -/
@[inline] def pow10_64_i32 (d : Int32) : Int64 :=
  match d.toUInt32 with
  | 1 => i64Pow10_1
  | 2 => i64Pow10_2
  | 3 => i64Pow10_3
  | 4 => i64Pow10_4
  | 5 => i64Pow10_5
  | 6 => i64Pow10_6
  | 7 => i64Pow10_7
  | 8 => i64Pow10_8
  | 9 => i64Pow10_9
  | _ => i64One

theorem pow10_64_i32_toInt (d : Int32) (hlo : 0 ≤ d.toInt) (hhi : d.toInt ≤ 9) :
    (pow10_64_i32 d).toInt = ((10 ^ d.toInt.toNat : Nat) : Int) := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    have : d.toInt = 0 ∨ d.toInt = 1 ∨ d.toInt = 2 ∨ d.toInt = 3 ∨ d.toInt = 4 ∨
           d.toInt = 5 ∨ d.toInt = 6 ∨ d.toInt = 7 ∨ d.toInt = 8 ∨ d.toInt = 9 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Int32.toInt_inj.mp h)
    · exact Or.inr (Or.inl (Int32.toInt_inj.mp h))
    · exact Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Int32.toInt_inj.mp h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Int32.toInt_inj.mp h)))))))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- O(1) unboxed `Int64` power of 10 for `k ≤ 9`. -/
def pow10_64 : Nat → Int64
  | 0 => 1
  | 1 => 10
  | 2 => 100
  | 3 => 1000
  | 4 => 10000
  | 5 => 100000
  | 6 => 1000000
  | 7 => 10000000
  | 8 => 100000000
  | _ => 1000000000

theorem pow10_64_toInt (k : Nat) (hk : k ≤ 9) : (pow10_64 k).toInt = ((10 ^ k : Nat) : Int) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | k + 10 => omega

/-- Unboxed `Int32` power-of-10 shift (zero `Int` allocations when result stays in `InSmall`). -/
def scalePow10Small (d : Decimal) (shift : Int32) : Decimal :=
  match d with
  | .small m e hins _ hnt =>
    if hm : m = 0 then
      .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if hs : smallNegELim32 ≤ shift ∧ shift ≤ smallELim32 then
      let ne := e + shift
      have hne : ne.toInt = e.toInt + shift.toInt := by
        dsimp only [ne]; rw [Int32.toInt_add]
        have hs1 : -(1000000000 : Int) ≤ shift.toInt := Int32.le_iff_toInt_le.mp hs.1
        have hs2 : shift.toInt ≤ 1000000000 := Int32.le_iff_toInt_le.mp hs.2
        unfold InSmall smallELim at hins
        exact bmod32_eq (by omega) (by omega)
      if hok : smallNegELim32 ≤ ne ∧ ne ≤ smallELim32 then
        .small m ne
          ⟨hins.1, hins.2.1, Int32.le_iff_toInt_le.mp hok.1, Int32.le_iff_toInt_le.mp hok.2⟩
          (fun h0 => absurd h0 hm)
          hnt
      else
        d.scalePow10 shift.toInt
    else
      d.scalePow10 shift.toInt
  | .big _ _ _ _ _ => d.scalePow10 shift.toInt

@[simp] theorem val_scalePow10Small (d : Decimal) (shift : Int32) :
    (d.scalePow10Small shift).val = d.val * (10 : Rat) ^ shift.toInt := by
  cases d with
  | small m e hins _ hnt =>
    simp only [scalePow10Small]
    split
    · rename_i hm; simp only [val, mantissa, exp, hm]; push_cast; grind
    · split
      · rename_i hm hs
        have hne : (e + shift).toInt = e.toInt + shift.toInt := by
          rw [Int32.toInt_add]
          have hs1 : -(1000000000 : Int) ≤ shift.toInt := Int32.le_iff_toInt_le.mp hs.1
          have hs2 : shift.toInt ≤ 1000000000 := Int32.le_iff_toInt_le.mp hs.2
          unfold InSmall smallELim at hins
          exact bmod32_eq (by omega) (by omega)
        split
        · simp only [val, mantissa, exp, hne, ten_zpow_add]; grind
        · exact val_scalePow10 ..
      · exact val_scalePow10 ..
  | big _ _ _ _ _ => simp only [scalePow10Small]; exact val_scalePow10 ..

/-- Unboxed `Int64` multiplication by a small integer (zero `Int` allocations for `h → s`, `min → s`, etc.). -/
def mulSmallInt (d : Decimal) (n : Int) : Decimal :=
  match d with
  | .small m e _ _ _ =>
    if _ : m = 0 ∨ n = 0 then
      .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if _ : smallNegMulLim64 ≤ m ∧ m ≤ smallMulLim64 ∧ -(2000000000 : Int) ≤ n ∧ n ≤ 2000000000 then
      let n64 := Int64.ofInt n
      let p0 := m * n64
      let p1 := if p0 % 100 = 0 then p0 / 100 else p0
      let e1 := if p0 % 100 = 0 then e + 2 else e
      let p2 := if p1 % 10 = 0 then p1 / 10 else p1
      let e2 := if p1 % 10 = 0 then e1 + 1 else e1
      if hok : p2 ≠ 0 ∧ p2 % 10 ≠ 0 ∧ smallNegMLim64 ≤ p2 ∧ p2 ≤ smallMLim64 ∧ smallNegELim32 ≤ e2 ∧ e2 ≤ smallELim32 then
        .small p2 e2
          ⟨Int64.le_iff_toInt_le.mp hok.2.2.1, Int64.le_iff_toInt_le.mp hok.2.2.2.1,
           Int32.le_iff_toInt_le.mp hok.2.2.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2.2.2⟩
          (fun h0 => absurd h0 hok.1)
          (fun _ => int64_mod10_ne_zero hok.2.1)
      else
        normalize (m.toInt * n) e.toInt
    else
      normalize (m.toInt * n) e.toInt
  | .big m e _ _ _ => normalize (m * n) e

@[simp] theorem val_mulSmallInt (d : Decimal) (n : Int) : (d.mulSmallInt n).val = d.val * (n : Rat) := by
  cases d with
  | small m e hins _ _ =>
    simp only [mulSmallInt]
    split
    · rename_i hm0
      rcases hm0 with h0 | h0
      · simp only [val, mantissa, exp, h0]; push_cast; grind
      · simp only [val, mantissa, exp, h0]; push_cast; grind
    · split
      · rename_i _ hfit
        have hn64 : (Int64.ofInt n).toInt = n := by
          rw [Int64.toInt_ofInt]; exact bmod64_eq (by omega) (by omega)
        have hprod := mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2.1⟩ ⟨hfit.2.2.1, hfit.2.2.2⟩
        have hp0 : (m * Int64.ofInt n).toInt = m.toInt * n := by
          rw [Int64.toInt_mul, hn64]; exact bmod64_eq (by omega) (by omega)
        let p0 := m * Int64.ofInt n
        let p1 := if p0 % 100 = 0 then p0 / 100 else p0
        let e1 := if p0 % 100 = 0 then e + 2 else e
        let p2 := if p1 % 10 = 0 then p1 / 10 else p1
        let e2 := if p1 % 10 = 0 then e1 + 1 else e1
        have hp0b : -(4000000000000000000 : Int) ≤ p0.toInt ∧ p0.toInt ≤ 4000000000000000000 := by
          dsimp only [p0]; rw [hp0]; exact hprod
        have he0b : -(1000000000 : Int) ≤ e.toInt ∧ e.toInt ≤ 1000000000 := ⟨hins.2.2.1, hins.2.2.2⟩
        have hp1_val : (p1.toInt : Rat) * (10 : Rat) ^ e1.toInt = (p0.toInt : Rat) * (10 : Rat) ^ e.toInt ∧
            -(4000000000000000000 : Int) ≤ p1.toInt ∧ p1.toInt ≤ 4000000000000000000 ∧
            -(1000000002 : Int) ≤ e1.toInt ∧ e1.toInt ≤ 1000000002 := by
          dsimp only [p1, e1]
          split
          · rename_i hm100
            have hmod : p0.toInt.tmod 100 = 0 := by
              have := congrArg Int64.toInt hm100; rw [Int64.toInt_mod] at this; exact this
            have hmul : 100 * p0.toInt.tdiv 100 = p0.toInt := Int.mul_tdiv_cancel_of_tmod_eq_zero hmod
            have hdiv : (p0 / 100).toInt = p0.toInt.tdiv 100 := by
              rw [Int64.toInt_div]; change (p0.toInt.tdiv 100).bmod (2 ^ 64) = p0.toInt.tdiv 100
              exact bmod64_eq (by omega) (by omega)
            have he1 : (e + 2).toInt = e.toInt + 2 := by
              rw [Int32.toInt_add]; change (e.toInt + 2).bmod (2 ^ 32) = e.toInt + 2
              exact bmod32_eq (by omega) (by omega)
            refine ⟨?_, by rw [hdiv]; omega, by rw [hdiv]; omega, by rw [he1]; omega, by rw [he1]; omega⟩
            rw [hdiv, he1, ten_zpow_add]
            have h100 : (10 : Rat) ^ (2 : Int) = 100 := by decide
            rw [h100]
            have hcast : (100 : Rat) * ((p0.toInt.tdiv 100 : Int) : Rat) = (p0.toInt : Rat) := by exact_mod_cast hmul
            grind
          · exact ⟨rfl, hp0b.1, hp0b.2, by omega, by omega⟩
        have hp2_val : (p2.toInt : Rat) * (10 : Rat) ^ e2.toInt = (p1.toInt : Rat) * (10 : Rat) ^ e1.toInt := by
          dsimp only [p2, e2]
          split
          · rename_i hm10
            have hmod : p1.toInt.tmod 10 = 0 := by
              have := congrArg Int64.toInt hm10; rw [Int64.toInt_mod] at this; exact this
            have hmul : 10 * p1.toInt.tdiv 10 = p1.toInt := Int.mul_tdiv_cancel_of_tmod_eq_zero hmod
            have hdiv : (p1 / 10).toInt = p1.toInt.tdiv 10 := by
              rw [Int64.toInt_div]; change (p1.toInt.tdiv 10).bmod (2 ^ 64) = p1.toInt.tdiv 10
              exact bmod64_eq (by omega) (by omega)
            have he2 : (e1 + 1).toInt = e1.toInt + 1 := by
              rw [Int32.toInt_add]; change (e1.toInt + 1).bmod (2 ^ 32) = e1.toInt + 1
              exact bmod32_eq (by omega) (by omega)
            rw [hdiv, he2, ten_zpow_add, Rat.zpow_one]
            have hcast : (10 : Rat) * ((p1.toInt.tdiv 10 : Int) : Rat) = (p1.toInt : Rat) := by exact_mod_cast hmul
            grind
          · rfl
        change (if hok : p2 ≠ 0 ∧ p2 % 10 ≠ 0 ∧ smallNegMLim64 ≤ p2 ∧ p2 ≤ smallMLim64 ∧ smallNegELim32 ≤ e2 ∧ e2 ≤ smallELim32 then
          Decimal.small p2 e2
            ⟨Int64.le_iff_toInt_le.mp hok.2.2.1, Int64.le_iff_toInt_le.mp hok.2.2.2.1,
             Int32.le_iff_toInt_le.mp hok.2.2.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2.2.2⟩
            (fun h0 => absurd h0 hok.1)
            (fun _ => int64_mod10_ne_zero hok.2.1)
          else normalize (m.toInt * n) e.toInt).val = (Decimal.small m e hins _ _).val * (n : Rat)
        split
        · simp only [val, mantissa, exp]
          rw [hp2_val, hp1_val.1, hp0]; push_cast; grind
        · rw [val_normalize]; simp only [val, mantissa, exp]; push_cast; grind
      · rw [val_normalize]; simp only [val, mantissa, exp]; push_cast; grind
  | big m e _ _ _ =>
    simp only [mulSmallInt]; rw [val_normalize]; simp only [val, mantissa, exp]; push_cast; grind

/-- Exact constructor from a rational already known to satisfy `IsDecimal r`. -/
def ofRatExact (r : Rat) (h : IsDecimal r) : Decimal :=
  if r.den = 1 then
    normalize r.num 0
  else
    match hd : decimalForm? r with
    | some (m, n) => normalize m (-(n : Int))
    | none => absurd h (decimalForm?_none hd)

@[simp] theorem val_ofRatExact (r : Rat) (h : IsDecimal r) : (ofRatExact r h).val = r := by
  unfold ofRatExact
  split
  · rename_i h1
    rw [val_normalize, Rat.zpow_zero, Rat.mul_one]
    have hr : r = (r.num : Rat) / (r.den : Rat) := by
      conv => lhs; rw [← Rat.num_divInt_den r]
      rw [Rat.divInt_eq_div]; rfl
    rw [h1] at hr; push_cast at hr; grind
  · split
    · rename_i m n hd
      rw [val_normalize, Rat.zpow_neg, Rat.zpow_natCast, decimalForm?_some hd]
      rw [Rat.div_def]
    · rename_i hd
      exact absurd h (decimalForm?_none hd)

/-- A rational as a decimal: `nonTerminating` when it has no finite decimal form. -/
def ofRat (r : Rat) : Outcome Decimal :=
  if r.den = 1 then
    .ok (normalize r.num 0)
  else
    match decimalForm? r with
    | some (m, n) => .ok (normalize m (-(n : Int)))
    | none => .error .nonTerminating

theorem ofRat_ok_val {r : Rat} {d : Decimal} (h : ofRat r = .ok d) : d.val = r := by
  unfold ofRat at h
  split at h
  · rename_i h1
    simp only [Except.ok.injEq] at h; subst h
    rw [val_normalize, Rat.zpow_zero, Rat.mul_one]
    have hr : r = (r.num : Rat) / (r.den : Rat) := by
      conv => lhs; rw [← Rat.num_divInt_den r]
      rw [Rat.divInt_eq_div]; rfl
    rw [h1] at hr; push_cast at hr; grind
  · split at h
    · rename_i m n hd
      simp only [Except.ok.injEq] at h; subst h
      rw [val_normalize, Rat.zpow_neg, Rat.zpow_natCast, decimalForm?_some hd, Rat.div_def]
    · simp at h

theorem ofRat_eq_error_iff (r : Rat) : ofRat r = .error .nonTerminating ↔ ¬ IsDecimal r := by
  unfold ofRat
  split
  · rename_i h1
    constructor
    · intro h; simp at h
    · intro hnd; exfalso; apply hnd
      have hr : r = (r.num : Rat) / (r.den : Rat) := by
        conv => lhs; rw [← Rat.num_divInt_den r]
        rw [Rat.divInt_eq_div]; rfl
      rw [h1] at hr; push_cast at hr
      have : r = (r.num : Rat) := by grind
      rw [this]; exact IsDecimal.int r.num
  · split
    · rename_i m n hd
      constructor
      · intro h; simp at h
      · intro hnd; exact absurd ⟨m, n, decimalForm?_some hd⟩ hnd
    · rename_i hd
      exact ⟨fun _ => decimalForm?_none hd, fun _ => rfl⟩

/-- Fast O(1) power of 10 in `Int` for `n ≤ 9` (avoids `Nat.pow` loop on add/sub/cmp). -/
def intPow10 : Nat → Int
  | 0 => 1
  | 1 => 10
  | 2 => 100
  | 3 => 1000
  | 4 => 10000
  | 5 => 100000
  | 6 => 1000000
  | 7 => 10000000
  | 8 => 100000000
  | 9 => 1000000000
  | n => ((10 ^ n : Nat) : Int)

theorem intPow10_eq (n : Nat) : intPow10 n = ((10 ^ n : Nat) : Int) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => rfl

/-- General `Int` fallback for decimal addition. -/
def addGeneral (a b : Decimal) : Decimal :=
  if a.exp = b.exp then
    normalize (a.mantissa + b.mantissa) a.exp
  else if a.mantissa = 0 then
    b
  else if b.mantissa = 0 then
    a
  else if a.exp > b.exp then
    normalize (a.mantissa * intPow10 (a.exp - b.exp).toNat + b.mantissa) b.exp
  else
    normalize (a.mantissa + b.mantissa * intPow10 (b.exp - a.exp).toNat) a.exp

/-- Zero-GCD exact decimal addition with unboxed `Int64`/`Int32` fast paths (same-exp AND `|e1 - e2| ≤ 9`). -/
def add (a b : Decimal) : Decimal :=
  match a, b with
  | .small m1 e1 h1 _ _, .small m2 e2 h2 _ _ =>
    if he : e1 = e2 then
      let s := m1 + m2
      if hs0 : s = 0 then
        .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
      else if hnt : s % 10 ≠ 0 ∧ smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
        .small s e1
          ⟨Int64.le_iff_toInt_le.mp hnt.2.1, Int64.le_iff_toInt_le.mp hnt.2.2, h1.2.2.1, h1.2.2.2⟩
          (fun h0 => absurd h0 hs0)
          (fun _ => int64_mod10_ne_zero hnt.1)
      else
        normalize (m1.toInt + m2.toInt) e1.toInt
    else if hm1 : m1 = 0 then
      b
    else if hm2 : m2 = 0 then
      a
    else if hgt : e2 < e1 then
      let diff := e1 - e2
      if hfit : diff ≤ 9 ∧ smallNegMulLim64 ≤ m1 ∧ m1 ≤ smallMulLim64 then
        let p := pow10_64_i32 diff
        let s := m1 * p + m2
        if hs0 : s = 0 then
          .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
        else if hnt : s % 10 ≠ 0 ∧ smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
          .small s e2
            ⟨Int64.le_iff_toInt_le.mp hnt.2.1, Int64.le_iff_toInt_le.mp hnt.2.2, h2.2.2.1, h2.2.2.2⟩
            (fun h0 => absurd h0 hs0)
            (fun _ => int64_mod10_ne_zero hnt.1)
        else
          addGeneral a b
      else
        addGeneral a b
    else
      let diff := e2 - e1
      if hfit : diff ≤ 9 ∧ smallNegMulLim64 ≤ m2 ∧ m2 ≤ smallMulLim64 then
        let p := pow10_64_i32 diff
        let s := m1 + m2 * p
        if hs0 : s = 0 then
          .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
        else if hnt : s % 10 ≠ 0 ∧ smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
          .small s e1
            ⟨Int64.le_iff_toInt_le.mp hnt.2.1, Int64.le_iff_toInt_le.mp hnt.2.2, h1.2.2.1, h1.2.2.2⟩
            (fun h0 => absurd h0 hs0)
            (fun _ => int64_mod10_ne_zero hnt.1)
        else
          addGeneral a b
      else
        addGeneral a b
  | _, _ => addGeneral a b

def neg (a : Decimal) : Decimal :=
  match a with
  | .small m e hins hze hnt =>
    have hneg : (-m).toInt = -m.toInt := by
      rw [Int64.toInt_neg]; exact bmod64_eq (by unfold InSmall smallMLim at hins; omega) (by unfold InSmall smallMLim at hins; omega)
    .small (-m) e
      (by rw [hneg]; unfold InSmall smallMLim at hins ⊢; omega)
      (fun h0 => hze (Int64.toInt_inj.mp (by have := congrArg Int64.toInt h0; rw [hneg, Int64.toInt_zero] at this; rw [Int64.toInt_zero]; omega)))
      (fun h0 => by rw [hneg]; have := hnt (fun h1 => h0 (Int64.toInt_inj.mp (by rw [hneg, h1]; rfl))); omega)
  | .big m e hout hze hnt =>
    .big (-m) e
      (fun h => hout (by unfold InSmall smallMLim at h ⊢; omega))
      (fun h => hze (by omega))
      (fun h hmod => hnt (by omega) (by omega))

/-- Zero-GCD exact decimal subtraction with unboxed `Int64`/`Int32` fast path. -/
def sub (a b : Decimal) : Decimal :=
  match a, b with
  | .small m1 e1 h1 _ _, .small m2 e2 _ _ _ =>
    if he : e1 = e2 then
      let s := m1 - m2
      if hs0 : s = 0 then
        .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
      else if hnt : s % 10 ≠ 0 ∧ smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
        .small s e1
          ⟨Int64.le_iff_toInt_le.mp hnt.2.1, Int64.le_iff_toInt_le.mp hnt.2.2, h1.2.2.1, h1.2.2.2⟩
          (fun h0 => absurd h0 hs0)
          (fun _ => int64_mod10_ne_zero hnt.1)
      else
        normalize (m1.toInt - m2.toInt) e1.toInt
    else
      add a (neg b)
  | _, _ =>
    if a.exp = b.exp then
      normalize (a.mantissa - b.mantissa) a.exp
    else
      add a (neg b)

/-- Zero-GCD exact decimal multiplication with unboxed `Int64`/`Int32` fast path. -/
def mul (a b : Decimal) : Decimal :=
  match a, b with
  | .small m1 e1 h1 _ _, .small m2 e2 h2 _ _ =>
    if hm0 : m1 = 0 ∨ m2 = 0 then
      .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if hmul : smallNegMulLim64 ≤ m1 ∧ m1 ≤ smallMulLim64 ∧ smallNegMulLim64 ≤ m2 ∧ m2 ≤ smallMulLim64 then
      let p := m1 * m2
      let pe := e1 + e2
      have hpe : pe.toInt = e1.toInt + e2.toInt := by
        dsimp only [pe]; rw [Int32.toInt_add]
        exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
      have hprod : -(4000000000000000000 : Int) ≤ m1.toInt * m2.toInt ∧ m1.toInt * m2.toInt ≤ 4000000000000000000 :=
        mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hmul.1, Int64.le_iff_toInt_le.mp hmul.2.1⟩
                      ⟨Int64.le_iff_toInt_le.mp hmul.2.2.1, Int64.le_iff_toInt_le.mp hmul.2.2.2⟩
      have hp : p.toInt = m1.toInt * m2.toInt := by
        dsimp only [p]; rw [Int64.toInt_mul]
        exact bmod64_eq (by omega) (by omega)
      if hok : p ≠ 0 ∧ p % 10 ≠ 0 ∧ smallNegELim32 ≤ pe ∧ pe ≤ smallELim32 then
        .small p pe
          ⟨by rw [hp]; exact hprod.1, by rw [hp]; exact hprod.2,
           Int32.le_iff_toInt_le.mp hok.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2⟩
          (fun h0 => absurd h0 hok.1)
          (fun _ => int64_mod10_ne_zero hok.2.1)
      else
        normalize (m1.toInt * m2.toInt) (e1.toInt + e2.toInt)
    else
      normalize (m1.toInt * m2.toInt) (e1.toInt + e2.toInt)
  | _, _ =>
    if a.mantissa = 0 || b.mantissa = 0 then
      .small 0 0 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else
      normalize (a.mantissa * b.mantissa) (a.exp + b.exp)

def npow (a : Decimal) (n : Nat) : Decimal :=
  if n = 0 then
    .small 1 0 (by decide) (fun h => absurd h (by decide)) (fun _ => by decide)
  else if a.mantissa = 0 then
    .small 0 0 (by decide) (fun _ => rfl) (fun h => absurd rfl h)
  else
    normalize (a.mantissa ^ n) (a.exp * (n : Int))

instance : Add Decimal := ⟨add⟩
instance : Neg Decimal := ⟨neg⟩
instance : Sub Decimal := ⟨sub⟩
instance : Mul Decimal := ⟨mul⟩
instance : LT Decimal := ⟨fun a b => a.val < b.val⟩
instance : LE Decimal := ⟨fun a b => a.val ≤ b.val⟩

theorem val_eq_zero_iff (d : Decimal) : d.val = 0 ↔ d.mantissa = 0 :=
  ⟨fun h => rat_zero_of_mul_ten_zpow h, fun h => by simp only [val, h]; push_cast; grind⟩

theorem val_pos_iff (d : Decimal) : 0 < d.val ↔ 0 < d.mantissa := by
  have h10 : (0 : Rat) < (10 : Rat) ^ d.exp := Rat.zpow_pos (by decide)
  simp only [val]
  constructor
  · intro h
    if hm : 0 < d.mantissa then exact hm
    else
      have hle : (d.mantissa : Rat) ≤ 0 := by exact_mod_cast (show d.mantissa ≤ 0 by omega)
      have hmul : (d.mantissa : Rat) * (10 : Rat) ^ d.exp ≤ 0 * (10 : Rat) ^ d.exp :=
        Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt h10)
      rw [Rat.zero_mul] at hmul; exact absurd h (Rat.not_lt.2 hmul)
  · intro h
    have hm : (0 : Rat) < (d.mantissa : Rat) := by exact_mod_cast h
    exact Rat.mul_pos hm h10

theorem val_lt_zero_iff (d : Decimal) : d.val < 0 ↔ d.mantissa < 0 := by
  have h10 : (0 : Rat) < (10 : Rat) ^ d.exp := Rat.zpow_pos (by decide)
  simp only [val]
  constructor
  · intro h
    if hm : d.mantissa < 0 then exact hm
    else
      have hge : (0 : Rat) ≤ (d.mantissa : Rat) := by exact_mod_cast (show 0 ≤ d.mantissa by omega)
      have hmul : (0 : Rat) * (10 : Rat) ^ d.exp ≤ (d.mantissa : Rat) * (10 : Rat) ^ d.exp :=
        Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt h10)
      rw [Rat.zero_mul] at hmul; exact absurd h (Rat.not_lt.2 hmul)
  · intro h
    have hm : (d.mantissa : Rat) < 0 := by exact_mod_cast h
    have hmul := Rat.mul_lt_mul_of_pos_right hm h10
    rwa [Rat.zero_mul] at hmul

/-- Zero-`Rat` exact comparison on canonical `(mantissa, exp)` with unboxed `Int64`/`Int32` fast path. -/
def cmpGeneral (a b : Decimal) : Ordering :=
  if a.exp = b.exp then
    compare a.mantissa b.mantissa
  else if a.mantissa = 0 then
    if 0 < b.mantissa then .lt else if b.mantissa = 0 then .eq else .gt
  else if b.mantissa = 0 then
    if a.mantissa < 0 then .lt else .gt
  else if a.mantissa < 0 && 0 < b.mantissa then .lt
  else if 0 < a.mantissa && b.mantissa < 0 then .gt
  else if a.exp > b.exp then
    compare (a.mantissa * intPow10 (a.exp - b.exp).toNat) b.mantissa
  else
    compare a.mantissa (b.mantissa * intPow10 (b.exp - a.exp).toNat)

def cmp (a b : Decimal) : Ordering :=
  match a, b with
  | .small m1 e1 _ _ _, .small m2 e2 _ _ _ =>
    if e1 = e2 then
      if m1 < m2 then .lt else if m1 = m2 then .eq else .gt
    else
      cmpGeneral a b
  | _, _ => cmpGeneral a b

private theorem compare_int_lt (x y : Int) : (compare x y = .lt) ↔ x < y := by
  simp only [compare, compareOfLessAndEq]
  split
  · rename_i h; simp [h]
  · split
    · rename_i h1 _; simp [h1]
    · rename_i h1 _; simp [h1]

private theorem cmpGeneral_eq_lt_iff (a b : Decimal) : a.cmpGeneral b = .lt ↔ a.val < b.val := by
  unfold cmpGeneral
  split
  · rename_i heq
    rw [compare_int_lt]; simp only [val, heq]
    have h10 : (0 : Rat) < (10 : Rat) ^ b.exp := Rat.zpow_pos (by decide)
    constructor
    · intro h; exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) h10
    · intro h
      if hlt : a.mantissa < b.mantissa then exact hlt
      else
        have hge : (b.mantissa : Rat) ≤ (a.mantissa : Rat) := by exact_mod_cast (show b.mantissa ≤ a.mantissa by omega)
        have hmul := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt h10)
        exact absurd h (Rat.not_lt.2 hmul)
  · split
    · rename_i ha0
      have hav : a.val = 0 := (val_eq_zero_iff a).mpr ha0
      rw [hav, val_pos_iff]
      split
      · rename_i hbp; simp [hbp]
      · split
        · rename_i h1 _; simp [h1]
        · rename_i h1 _; simp [h1]
    · split
      · rename_i ha0 hb0
        have hbv : b.val = 0 := (val_eq_zero_iff b).mpr hb0
        rw [hbv, val_lt_zero_iff]
        split <;> simp_all
      · split
        · rename_i hsign
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsign
          have ha : a.val < 0 := (val_lt_zero_iff a).mpr hsign.1
          have hb : 0 < b.val := (val_pos_iff b).mpr hsign.2
          simp; grind
        · split
          · rename_i hsign
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsign
            have ha : 0 < a.val := (val_pos_iff a).mpr hsign.1
            have hb : b.val < 0 := (val_lt_zero_iff b).mpr hsign.2
            simp; grind
          · split
            · rename_i hgt
              rw [compare_int_lt]; simp only [val, intPow10_eq]
              generalize hk : (a.exp - b.exp).toNat = k
              have hae : a.exp = b.exp + (k : Int) := by omega
              have h10 : (0 : Rat) < (10 : Rat) ^ b.exp := Rat.zpow_pos (by decide)
              rw [hae, ten_zpow_add, Rat.zpow_natCast]
              have hmul_eq : (a.mantissa : Rat) * ((10 : Rat) ^ b.exp * (10 : Rat) ^ k) =
                  ((a.mantissa * ((10 ^ k : Nat) : Int) : Int) : Rat) * (10 : Rat) ^ b.exp := by
                push_cast; grind
              rw [hmul_eq]
              constructor
              · intro h; exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) h10
              · intro h
                if hlt : a.mantissa * ((10 ^ k : Nat) : Int) < b.mantissa then exact hlt
                else
                  have hge : (b.mantissa : Rat) ≤ ((a.mantissa * ((10 ^ k : Nat) : Int) : Int) : Rat) := by
                    exact_mod_cast (show b.mantissa ≤ a.mantissa * ((10 ^ k : Nat) : Int) by omega)
                  have hm := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt h10)
                  exact absurd h (Rat.not_lt.2 hm)
            · rename_i hne _ _ _ _ hng
              rw [compare_int_lt]; simp only [val, intPow10_eq]
              generalize hk : (b.exp - a.exp).toNat = k
              have hbe : b.exp = a.exp + (k : Int) := by omega
              have h10 : (0 : Rat) < (10 : Rat) ^ a.exp := Rat.zpow_pos (by decide)
              rw [hbe, ten_zpow_add, Rat.zpow_natCast]
              have hmul_eq : (b.mantissa : Rat) * ((10 : Rat) ^ a.exp * (10 : Rat) ^ k) =
                  ((b.mantissa * ((10 ^ k : Nat) : Int) : Int) : Rat) * (10 : Rat) ^ a.exp := by
                push_cast; grind
              rw [hmul_eq]
              constructor
              · intro h; exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) h10
              · intro h
                if hlt : a.mantissa < b.mantissa * ((10 ^ k : Nat) : Int) then exact hlt
                else
                  have hge : ((b.mantissa * ((10 ^ k : Nat) : Int) : Int) : Rat) ≤ (a.mantissa : Rat) := by
                    exact_mod_cast (show b.mantissa * ((10 ^ k : Nat) : Int) ≤ a.mantissa by omega)
                  have hm := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt h10)
                  exact absurd h (Rat.not_lt.2 hm)

theorem cmp_eq_lt_iff (a b : Decimal) : a.cmp b = .lt ↔ a.val < b.val := by
  cases a with
  | small m1 e1 _ _ _ =>
    cases b with
    | small m2 e2 _ _ _ =>
      simp only [cmp]
      split
      · rename_i he
        have hlt_iff : (if m1 < m2 then Ordering.lt else if m1 = m2 then Ordering.eq else Ordering.gt) = .lt ↔ m1.toInt < m2.toInt := by
          split
          · rename_i h; simp [Int64.lt_iff_toInt_lt.mp h]
          · split
            · rename_i h1 _; simp [Int64.lt_iff_toInt_lt] at h1; simp [h1]
            · rename_i h1 _; simp [Int64.lt_iff_toInt_lt] at h1; simp [h1]
        rw [hlt_iff]
        simp only [val, mantissa, exp, he]
        have h10 : (0 : Rat) < (10 : Rat) ^ e2.toInt := Rat.zpow_pos (by decide)
        constructor
        · intro h; exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast h) h10
        · intro h
          if hlt : m1.toInt < m2.toInt then exact hlt
          else
            have hge : (m2.toInt : Rat) ≤ (m1.toInt : Rat) := by exact_mod_cast (show m2.toInt ≤ m1.toInt by omega)
            have hm := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt h10)
            exact absurd h (Rat.not_lt.2 hm)
      · exact cmpGeneral_eq_lt_iff ..
    | big _ _ _ _ _ => exact cmpGeneral_eq_lt_iff ..
  | big _ _ _ _ _ => exact cmpGeneral_eq_lt_iff ..

instance (a b : Decimal) : Decidable (a < b) :=
  decidable_of_iff (a.cmp b = .lt) (cmp_eq_lt_iff a b)

instance (a b : Decimal) : Decidable (a ≤ b) :=
  decidable_of_iff (¬ b.cmp a = .lt) (by rw [cmp_eq_lt_iff]; exact Rat.not_lt)

instance : Ord Decimal := ⟨cmp⟩

@[simp] theorem val_neg (a : Decimal) : (-a).val = -a.val := by
  change (neg a).val = -a.val
  cases a with
  | small m e hins _ _ =>
    simp only [neg, val, mantissa, exp]
    have hneg : (-m).toInt = -m.toInt := by
      rw [Int64.toInt_neg]; exact bmod64_eq (by unfold InSmall smallMLim at hins; omega) (by unfold InSmall smallMLim at hins; omega)
    rw [hneg]; push_cast; grind
  | big m e _ _ _ =>
    simp only [neg, val, mantissa, exp]; push_cast; grind

private theorem val_addGeneral (a b : Decimal) : (addGeneral a b).val = a.val + b.val := by
  unfold addGeneral
  split
  · rename_i heq
    rw [val_normalize]; simp only [val, heq]; push_cast; grind
  · split
    · rename_i ha0; simp only [val, ha0]; push_cast; grind
    · split
      · rename_i hb0; simp only [val, hb0]; push_cast; grind
      · split
        · rename_i hgt
          rw [val_normalize]; simp only [val, intPow10_eq]
          have hae : a.exp = b.exp + ((a.exp - b.exp).toNat : Int) := by omega
          rw [hae, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
        · rename_i h1 _ _ h2
          rw [val_normalize]; simp only [val, intPow10_eq]
          have hbe : b.exp = a.exp + ((b.exp - a.exp).toNat : Int) := by omega
          rw [hbe, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind

@[simp] theorem val_add (a b : Decimal) : (a + b).val = a.val + b.val := by
  change (add a b).val = a.val + b.val
  cases a with
  | small m1 e1 h1 _ _ =>
    cases b with
    | small m2 e2 h2 _ _ =>
      simp only [add]
      split
      · rename_i he
        have hs : (m1 + m2).toInt = m1.toInt + m2.toInt := by
          rw [Int64.toInt_add]
          exact bmod64_eq (by unfold InSmall smallMLim at h1 h2; omega) (by unfold InSmall smallMLim at h1 h2; omega)
        split
        · rename_i hs0
          have hsum0 : m1.toInt + m2.toInt = 0 := by rw [← hs, hs0]; rfl
          simp only [val, mantissa, exp, he]
          have : (m1.toInt : Rat) + (m2.toInt : Rat) = 0 := by exact_mod_cast hsum0
          push_cast; grind
        · split
          · simp only [val, mantissa, exp, he, hs]; push_cast; grind
          · rw [val_normalize]; simp only [val, mantissa, exp, he]; push_cast; grind
      · rename_i he
        split
        · rename_i hm1; simp only [val, mantissa, exp, hm1]; push_cast; grind
        · split
          · rename_i hm2; simp only [val, mantissa, exp, hm2]; push_cast; grind
          · split
            · rename_i hgt
              have hlt : e2.toInt < e1.toInt := Int32.lt_iff_toInt_lt.mp hgt
              have hsub : (e1 - e2).toInt = e1.toInt - e2.toInt := by
                rw [Int32.toInt_sub]; exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
              split
              · rename_i hfit
                have hdiff_le : (e1 - e2).toInt ≤ 9 := Int32.le_iff_toInt_le.mp hfit.1
                have hp : (pow10_64_i32 (e1 - e2)).toInt = ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) :=
                  pow10_64_i32_toInt _ (by omega) hdiff_le
                have hpb : -(2000000000 : Int) ≤ (pow10_64_i32 (e1 - e2)).toInt ∧
                    (pow10_64_i32 (e1 - e2)).toInt ≤ 2000000000 := by
                  rw [hp]
                  have h10 : 10 ^ (e1 - e2).toInt.toNat ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
                  have h10_0 : 0 ≤ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
                  omega
                have hmulb := mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.2.1, Int64.le_iff_toInt_le.mp hfit.2.2⟩ hpb
                rw [hp] at hmulb
                have hm1p : (m1 * pow10_64_i32 (e1 - e2)).toInt = m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) := by
                  rw [Int64.toInt_mul, hp]; exact bmod64_eq (by omega) (by omega)
                have hs : (m1 * pow10_64_i32 (e1 - e2) + m2).toInt =
                    m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) + m2.toInt := by
                  rw [Int64.toInt_add, hm1p]; exact bmod64_eq (by unfold InSmall smallMLim at h2; omega) (by unfold InSmall smallMLim at h2; omega)
                have he1_eq : e1.toInt = e2.toInt + ((e1 - e2).toInt.toNat : Int) := by omega
                split
                · rename_i hs0
                  have hsum0 : m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) + m2.toInt = 0 := by rw [← hs, hs0]; rfl
                  simp only [val, mantissa, exp]
                  rw [he1_eq, ten_zpow_add, Rat.zpow_natCast]
                  have : (m1.toInt : Rat) * (10 : Rat) ^ (e1 - e2).toInt.toNat + (m2.toInt : Rat) = 0 := by exact_mod_cast hsum0
                  push_cast; grind
                · split
                  · simp only [val, mantissa, exp, hs]
                    rw [he1_eq, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
                  · exact val_addGeneral ..
              · exact val_addGeneral ..
            · rename_i hgt
              have hlt : e1.toInt < e2.toInt := by
                have hle : e1.toInt ≤ e2.toInt := Int32.le_iff_toInt_le.mp (Int32.not_lt.mp hgt)
                have hne : e1.toInt ≠ e2.toInt := fun h => he (Int32.toInt_inj.mp h)
                omega
              have hsub : (e2 - e1).toInt = e2.toInt - e1.toInt := by
                rw [Int32.toInt_sub]; exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
              split
              · rename_i hfit
                have hdiff_le : (e2 - e1).toInt ≤ 9 := Int32.le_iff_toInt_le.mp hfit.1
                have hp : (pow10_64_i32 (e2 - e1)).toInt = ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) :=
                  pow10_64_i32_toInt _ (by omega) hdiff_le
                have hpb : -(2000000000 : Int) ≤ (pow10_64_i32 (e2 - e1)).toInt ∧
                    (pow10_64_i32 (e2 - e1)).toInt ≤ 2000000000 := by
                  rw [hp]
                  have h10 : 10 ^ (e2 - e1).toInt.toNat ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
                  have h10_0 : 0 ≤ ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
                  omega
                have hmulb := mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.2.1, Int64.le_iff_toInt_le.mp hfit.2.2⟩ hpb
                rw [hp] at hmulb
                have hm2p : (m2 * pow10_64_i32 (e2 - e1)).toInt = m2.toInt * ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) := by
                  rw [Int64.toInt_mul, hp]; exact bmod64_eq (by omega) (by omega)
                have hs : (m1 + m2 * pow10_64_i32 (e2 - e1)).toInt =
                    m1.toInt + m2.toInt * ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) := by
                  rw [Int64.toInt_add, hm2p]; exact bmod64_eq (by unfold InSmall smallMLim at h1; omega) (by unfold InSmall smallMLim at h1; omega)
                have he2_eq : e2.toInt = e1.toInt + ((e2 - e1).toInt.toNat : Int) := by omega
                split
                · rename_i hs0
                  have hsum0 : m1.toInt + m2.toInt * ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) = 0 := by rw [← hs, hs0]; rfl
                  simp only [val, mantissa, exp]
                  rw [he2_eq, ten_zpow_add, Rat.zpow_natCast]
                  have : (m1.toInt : Rat) + (m2.toInt : Rat) * (10 : Rat) ^ (e2 - e1).toInt.toNat = 0 := by exact_mod_cast hsum0
                  push_cast; grind
                · split
                  · simp only [val, mantissa, exp, hs]
                    rw [he2_eq, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
                  · exact val_addGeneral ..
              · exact val_addGeneral ..
    | big _ _ _ _ _ => exact val_addGeneral ..
  | big _ _ _ _ _ => exact val_addGeneral ..

@[simp] theorem val_sub (a b : Decimal) : (a - b).val = a.val - b.val := by
  change (sub a b).val = a.val - b.val
  cases a with
  | small m1 e1 h1 _ _ =>
    cases b with
    | small m2 e2 h2 _ _ =>
      simp only [sub]
      split
      · rename_i he
        have hs : (m1 - m2).toInt = m1.toInt - m2.toInt := by
          rw [Int64.toInt_sub]
          exact bmod64_eq (by unfold InSmall smallMLim at h1 h2; omega) (by unfold InSmall smallMLim at h1 h2; omega)
        split
        · rename_i hs0
          have hsum0 : m1.toInt - m2.toInt = 0 := by rw [← hs, hs0]; rfl
          simp only [val, mantissa, exp, he]
          have : (m1.toInt : Rat) - (m2.toInt : Rat) = 0 := by exact_mod_cast hsum0
          push_cast; grind
        · split
          · simp only [val, mantissa, exp, he, hs]; push_cast; grind
          · rw [val_normalize]; simp only [val, mantissa, exp, he]; push_cast; grind
      · change (Decimal.small m1 e1 h1 _ _ + -(Decimal.small m2 e2 h2 _ _)).val = _
        rw [val_add, val_neg]; grind
    | big bm be bh2 hz2 hnt2 =>
      simp only [sub]; split
      · rename_i heq; rw [val_normalize]; simp only [val, heq]; push_cast; grind
      · change (Decimal.small m1 e1 h1 _ _ + -(Decimal.big bm be bh2 hz2 hnt2)).val = _
        rw [val_add, val_neg]; grind
  | big am ae ah1 hz1 hnt1 =>
    simp only [sub]; split
    · rename_i heq; rw [val_normalize]; simp only [val, heq]; push_cast; grind
    · change (Decimal.big am ae ah1 hz1 hnt1 + -b).val = _
      rw [val_add, val_neg]; grind

@[simp] theorem val_mul (a b : Decimal) : (a * b).val = a.val * b.val := by
  change (mul a b).val = a.val * b.val
  cases a with
  | small m1 e1 h1 _ _ =>
    cases b with
    | small m2 e2 h2 _ _ =>
      simp only [mul]
      split
      · rename_i hm0
        rcases hm0 with h0 | h0 <;> (simp only [val, mantissa, exp, h0]; push_cast; grind)
      · split
        · rename_i _ hmul
          have hpe : (e1 + e2).toInt = e1.toInt + e2.toInt := by
            rw [Int32.toInt_add]
            exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
          have hprod := mul_bound_2e9
            ⟨Int64.le_iff_toInt_le.mp hmul.1, Int64.le_iff_toInt_le.mp hmul.2.1⟩
            ⟨Int64.le_iff_toInt_le.mp hmul.2.2.1, Int64.le_iff_toInt_le.mp hmul.2.2.2⟩
          have hp : (m1 * m2).toInt = m1.toInt * m2.toInt := by
            rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
          split
          · simp only [val, mantissa, exp, hp, hpe, ten_zpow_add]; push_cast; grind
          · rw [val_normalize]; simp only [val, mantissa, exp, ten_zpow_add]; push_cast; grind
        · rw [val_normalize]; simp only [val, mantissa, exp, ten_zpow_add]; push_cast; grind
    | big _ _ _ _ _ =>
      simp only [mul]; split
      · rename_i h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with ha | hb
        · simp only [val, ha]; simp only [mantissa, exp]; push_cast; grind
        · simp only [val, hb]; simp only [mantissa, exp]; push_cast; grind
      · rw [val_normalize]; simp only [val, ten_zpow_add]; push_cast; grind
  | big _ _ _ _ _ =>
    simp only [mul]; split
    · rename_i h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ha | hb
      · simp only [val, ha]; simp only [mantissa, exp]; push_cast; grind
      · simp only [val, hb]; simp only [mantissa, exp]; push_cast; grind
    · rw [val_normalize]; simp only [val, ten_zpow_add]; push_cast; grind

private theorem rat_mul_pow_dec (x y : Rat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by simp
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow_dec x y n]; grind

@[simp] theorem val_npow (a : Decimal) (n : Nat) : (a.npow n).val = a.val ^ n := by
  unfold npow
  split
  · rename_i h0; subst h0; simp [val, mantissa, exp]
  · split
    · rename_i hn0 ha0
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Rat.pow_succ]; simp only [val, ha0]; simp only [mantissa, exp]; push_cast; grind
    · rw [val_normalize]; simp only [val, rat_mul_pow_dec, ten_zpow_mul_nat]; push_cast; rfl

@[simp] theorem val_ofInt (n : Int) : (ofInt n).val = n := by
  unfold ofInt; rw [val_normalize, Rat.zpow_zero, Rat.mul_one]

@[simp] theorem val_zero : (0 : Decimal).val = 0 := by
  show (ofInt 0).val = 0; rw [val_ofInt]; rfl

@[simp] theorem val_one : (1 : Decimal).val = 1 := by
  show (ofInt 1).val = 1; rw [val_ofInt]; rfl

/-- **Exact quotient**: `divisionByZero` for a zero divisor, `nonTerminating` when the quotient has no finite decimal
form. -/
def div (a b : Decimal) : Outcome Decimal :=
  if b.mantissa = 0 then .error .divisionByZero else ofRat (a.val / b.val)

theorem div_ok {a b q : Decimal} (h : a.div b = .ok q) : q.val * b.val = a.val ∧ b.val ≠ 0 := by
  unfold div at h
  split at h
  · simp at h
  · rename_i hbm
    have hb : b.val ≠ 0 := fun hz => hbm (rat_zero_of_mul_ten_zpow hz)
    have hq := ofRat_ok_val h
    exact ⟨by rw [hq]; grind, hb⟩

/-- `nonTerminating` is honest: no decimal is the quotient. -/
theorem div_nonTerminating {a b : Decimal} (h : a.div b = .error .nonTerminating) :
    b.val ≠ 0 ∧ ∀ q : Decimal, q.val * b.val ≠ a.val := by
  unfold div at h
  split at h
  · simp at h
  · rename_i hbm
    have hb : b.val ≠ 0 := fun hz => hbm (rat_zero_of_mul_ten_zpow hz)
    have hnd := (ofRat_eq_error_iff (a.val / b.val)).mp h
    refine ⟨hb, fun q hq => hnd ?_⟩
    have : a.val / b.val = q.val := by rw [← hq]; grind
    rw [this]; exact q.isDecimal

theorem div_divisionByZero {a b : Decimal} : a.div b = .error .divisionByZero ↔ b.val = 0 := by
  unfold div
  have hiff : b.mantissa = 0 ↔ b.val = 0 :=
    ⟨fun h => by simp only [val, h]; push_cast; grind, fun h => rat_zero_of_mul_ten_zpow h⟩
  constructor
  · intro h
    split at h
    · exact hiff.mp ‹_›
    · unfold ofRat at h; split at h
      · simp at h
      · split at h <;> simp at h
  · intro h
    simp [hiff.mpr h]

/-- The digits and number of decimals of a decimal, the digits without trailing zeros unless the value is an
integer (then `0` decimals). O(1) directly from canonical `(mantissa, exp)`! -/
def form (d : Decimal) : Int × Nat :=
  if d.exp = 0 then
    (d.mantissa, 0)
  else if d.exp > 0 then
    (d.mantissa * intPow10 d.exp.toNat, 0)
  else
    (d.mantissa, (-d.exp).toNat)

/-- Decimal text: `-12.5`, `0.05`, `3`. -/
def toText (d : Decimal) : String :=
  let (m, n) := d.form
  let digits := toString m.natAbs
  let sign := if m < 0 then "-" else ""
  if n = 0 then sign ++ digits else
  let padded := String.ofList (List.replicate (n + 1 - digits.length) '0') ++ digits
  let cut := padded.length - n
  sign ++ (padded.take cut).toString ++ "." ++ (padded.drop cut).toString

instance : ToString Decimal := ⟨toText⟩
instance : Repr Decimal := ⟨fun d _ => .text (toText d)⟩

end Decimal

/-! ## Rounding -/

/-- **How to round**: toward a direction, or to the nearest with a rule for ties. -/
inductive RoundingMode where
  | ceil | floor | toZero | fromZero
  | halfCeil | halfFloor | halfToZero | halfFromZero | halfEven | halfOdd
  /-- No rounding: an operation asked to round so refuses (`inexact`) when the value is not already whole. -/
  | unnecessary
  deriving DecidableEq, Repr, Inhabited

namespace RoundingMode

/-- The `half` modes: to the nearest integer. -/
def nearest : RoundingMode → Bool
  | ceil | floor | toZero | fromZero | unnecessary => false
  | _ => true

end RoundingMode

/-- **A rational rounded to an integer** by a mode. -/
def roundRat (x : Rat) : RoundingMode → Int
  | .floor => x.floor
  | .ceil => x.ceil
  | .toZero | .unnecessary => if 0 ≤ x then x.floor else x.ceil
  | .fromZero => if 0 ≤ x then x.ceil else x.floor
  | m =>
    let f := x.floor
    let d := x - f
    if d < 1 / 2 then f else if 1 / 2 < d then f + 1 else
    match m with
    | .halfCeil => f + 1
    | .halfFloor => f
    | .halfToZero => if 0 ≤ x then f else f + 1
    | .halfFromZero => if 0 ≤ x then f + 1 else f
    | .halfEven => if f % 2 = 0 then f else f + 1
    | _ => if f % 2 = 0 then f + 1 else f

theorem ceil_bounds (x : Rat) : (x.ceil : Rat) - 1 < x ∧ x ≤ x.ceil := by
  rw [Rat.ceil_eq_neg_floor_neg]
  have h1 := Rat.floor_le (-x); have h2 := Rat.lt_floor_add_one (-x)
  push_cast at h1 h2 ⊢; constructor <;> grind

theorem floor_bounds (x : Rat) : (x.floor : Rat) ≤ x ∧ x < x.floor + 1 := by
  have h2 := Rat.lt_floor_add_one x; push_cast at h2; exact ⟨Rat.floor_le x, h2⟩

/-- **Every mode stays within one step**: `|x - round x| < 1`. -/
theorem roundRat_within (x : Rat) (m : RoundingMode) :
    (roundRat x m : Rat) - 1 < x ∧ x < roundRat x m + 1 := by
  have ⟨f1, f2⟩ := floor_bounds x; have ⟨c1, c2⟩ := ceil_bounds x
  cases m <;> simp only [roundRat] <;> (repeat' split) <;> push_cast <;> constructor <;> grind

/-- **`floor` and `ceil` round down and up.** -/
theorem roundRat_floor (x : Rat) : (roundRat x .floor : Rat) ≤ x := (floor_bounds x).1
theorem roundRat_ceil (x : Rat) : x ≤ (roundRat x .ceil : Rat) := (ceil_bounds x).2

/-- **The `half` modes round to a nearest integer**: `|x - round x| ≤ 1/2`. -/
theorem roundRat_nearest (x : Rat) (m : RoundingMode) (hm : m.nearest = true) :
    (roundRat x m : Rat) - 1 / 2 ≤ x ∧ x ≤ roundRat x m + 1 / 2 := by
  have ⟨f1, f2⟩ := floor_bounds x
  cases m <;> simp [RoundingMode.nearest] at hm <;> simp only [roundRat] <;> (repeat' split) <;> push_cast <;>
    constructor <;> grind

/-- **A rational rounded by a mode, checked**: `inexact` when the mode is `unnecessary` and the rational is not an
integer, the rounding otherwise. -/
def roundChecked (x : Rat) (m : RoundingMode) : Outcome Int :=
  if m = .unnecessary ∧ x.den ≠ 1 then .error .inexact else .ok (roundRat x m)

/-- **Integers are left alone** by every mode. -/
theorem roundRat_int (n : Int) (m : RoundingMode) : roundRat (n : Rat) m = n := by
  have hf : (n : Rat).floor = n := Rat.floor_intCast n
  have hc : (n : Rat).ceil = n := Rat.ceil_intCast n
  cases m <;> simp only [roundRat, hf, hc] <;> (repeat' split) <;> first | rfl | (exfalso; push_cast at *; grind)

end Quantity
