module

public import Quantity.Unit

@[expose] public section
/-!
# Quantities: an exact decimal amount in a unit of a dimension

`Quantity k κ` is an amount (an exact decimal) in a unit whose dimension is `k`: the dimension is in the type, so a sum of metres
and seconds does not compile, and a product's dimension is the product of dimensions (`mul : Quantity a → Quantity b →
Quantity (a.mul b)`). Every quantity has a **value**, its amount times its unit's factor: the quantity in its dimension's
base unit, an exact rational. Every operation is specified on values, and proved:

- **Exact.** Sums, differences, products, conversions into a unit they fit and integer powers keep the exact value
  (`value_add`, `value_mul`, `convert_value`, `pow_value`). Nothing is rounded unless a rounding is asked for.
- **Units kept.** A sum is in the first quantity's unit when the second converts into it exactly, else in the
  second's, else in a unit dividing both (`common`), so mixed units never lose exactness (`1 ft + 1 m`).
- **Partial operations say why** (`Outcome`): a quotient has no value for a zero divisor (`divisionByZero`), and has
  one for every other (`divide_ok`): what has no finite decimal goes into its unit's factor, from the value alone,
  so equal values have equal quotients and powers.
- **Equality is by value** (`equiv`): `1 km` and `1000 m` are equivalent; comparisons and hashes agree with it.
-/

namespace Quantity

theorem rat_num_pos {q : Rat} (h : 0 < q) : 0 < q.num := by
  have h1 : 0 ≤ q.num := Rat.num_nonneg.2 (Rat.le_of_lt h)
  have h2 : q.num ≠ 0 := fun e => by rw [Rat.num_eq_zero] at e; subst e; exact Rat.lt_irrefl h
  omega

theorem rat_eq_num_div_den (a : Rat) : a = (a.num : Rat) / (a.den : Rat) := by
  conv => lhs; rw [← Rat.num_divInt_den a]
  rw [Rat.divInt_eq_div]; rfl

theorem rat_den_ne (a : Rat) : (a.den : Rat) ≠ 0 := by
  have := a.den_pos; exact_mod_cast Nat.ne_of_gt this

theorem rat_div_self {a : Rat} (h : a ≠ 0) : a / a = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ h]

theorem rat_mul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp [Rat.pow_zero]
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, rat_mul_pow a b n]; grind

/-- The twos and fives of a denominator: its gcd with a power of ten past them. -/
def twosFives (d : Nat) : Nat := Nat.gcd d (10 ^ (d.log2 + 1))

theorem twosFives_pos {d : Nat} (h : 0 < d) : 0 < twosFives d := Nat.gcd_pos_of_pos_left _ h

theorem twosFives_cast_ne (d : Nat) (h : 0 < d) : (twosFives d : Rat) ≠ 0 := by
  have : (0 : Rat) < (twosFives d : Rat) := by exact_mod_cast twosFives_pos h
  exact Rat.ne_of_gt this

theorem split_isDecimal (q : Rat) : IsDecimal ((q.num : Rat) / (twosFives q.den : Rat)) := by
  obtain ⟨s, hs⟩ := Nat.gcd_dvd_right q.den (10 ^ (q.den.log2 + 1))
  refine ⟨q.num * s, q.den.log2 + 1, ?_⟩
  have hten : (10 : Rat) ^ (q.den.log2 + 1) = (twosFives q.den : Rat) * (s : Rat) := by
    have := congrArg (fun n : Nat => (n : Rat)) hs; push_cast at this; exact this
  have ht := twosFives_cast_ne q.den q.den_pos
  have hs0 : (s : Rat) ≠ 0 := by
    intro h; rw [h, Rat.mul_zero] at hten; exact ten_pow_ne _ hten
  rw [hten]; push_cast
  generalize (twosFives q.den : Rat) = t at *
  grind

/-- **A rational as a decimal times a positive factor**, both from its value alone: `n / t` and `t / d` for `q = n / d`,
`t` the twos and fives of `d`. The factor is `1` when `q` is a decimal (`split_val`, `split_decimal`): an exact
quotient or power keeps its unit, and another carries in its unit what has no finite decimal. -/
def split (q : Rat) : Decimal × {f : Rat // 0 < f} :=
  (Decimal.ofRatExact ((q.num : Rat) / (twosFives q.den : Rat)) (split_isDecimal q),
   ⟨(twosFives q.den : Rat) / (q.den : Rat), by
      have h1 : (0 : Rat) < (twosFives q.den : Rat) := by exact_mod_cast twosFives_pos q.den_pos
      have h2 : (0 : Rat) < (q.den : Rat) := by exact_mod_cast q.den_pos
      rw [Rat.div_def]; exact Rat.mul_pos h1 (Rat.inv_pos.2 h2)⟩)

theorem split_val (q : Rat) : (split q).1.val * (split q).2.1 = q := by
  simp only [split, Decimal.val_ofRatExact]
  have h1 := twosFives_cast_ne q.den q.den_pos
  have h2 := rat_den_ne q
  have hq := rat_eq_num_div_den q
  generalize (twosFives q.den : Rat) = t at *
  generalize (q.den : Rat) = d at *
  grind

/-- A unit times a positive factor. -/
def QUnit'.times (u : QUnit') (f : {f : Rat // 0 < f}) : QUnit' := QUnit'.ofFactor u.dimension (u.factor * f.1) (Rat.mul_pos u.pos f.2)

/-- **A quantity**: an exact decimal amount in a unit of dimension `k`, of the kind `κ` when it names one (VIM 1.2:
an absorbed dose and a dose equivalent are both `J/kg`, a torque and an energy both `N·m`). The kind is in the type:
two kinds do not add, subtract, compare or round together (that does not compile), one of no kind takes the other's
(`adopt`, a coercion), a product or a quotient has none. Not part of the value, and nothing at run time.

Flattened 2-variant representation (`mkSmall` packs `Int64` mantissa + `Int32` exponent inline in the `Quantity`
object: 1 heap allocation instead of 2, zero `Decimal` allocations on arithmetic/conversion/comparison).

The constructors are private: a quantity is made by `make` (of no kind), given a kind by `asKind` or by adoption, and
changed by the operations, which keep its kind, or by `map`, which cannot change it. Crossing from one kind to another
is `forget`, then `asKind`, never a relabelling. -/
inductive Quantity (k : Dimension) (κ : Option String := none) where
  | private mkSmall (u : QUnit') (m : Int64) (e : Int32)
      (dim_eq : u.dimension = k)
      (in_small : InSmall m.toInt e.toInt)
      (zero_exp : m = 0 → e = 0)
      (no_trailing_zero : m ≠ 0 → m.toInt % 10 ≠ 0)
  | private mkBig (u : QUnit') (m : Int) (e : Int)
      (dim_eq : u.dimension = k)
      (out_of_small : ¬ InSmall m e)
      (zero_exp : m = 0 → e = 0)
      (no_trailing_zero : m ≠ 0 → m % 10 ≠ 0)

namespace Quantity

variable {k a b : Dimension} {κ κ' κ₁ κ₂ : Option String}

/-- The unit of a quantity. -/
@[no_expose] def unit : Quantity k κ → QUnit'
  | .mkSmall u _ _ _ _ _ _ => u
  | .mkBig u _ _ _ _ _ _ => u

/-- The exact decimal amount of a quantity. -/
@[no_expose] def amount : Quantity k κ → Decimal
  | .mkSmall _ m e _ hins hze hnt => .small m e hins hze hnt
  | .mkBig _ m e _ hout hze hnt => .big m e hout hze hnt

/-- Proof that a quantity's unit has dimension `k`. -/
theorem dimension_eq (q : Quantity k κ) : q.unit.dimension = k :=
  match q with
  | .mkSmall _ _ _ h _ _ _ => h
  | .mkBig _ _ _ h _ _ _ => h

/-- Zero-allocation check whether a quantity uses the inline small representation. -/
@[no_expose] def isSmall : @& Quantity k κ → Bool
  | .mkSmall .. => true
  | .mkBig .. => false

/-- Zero-allocation `Int64` mantissa reader for inline small quantities (`0` if big). -/
@[no_expose] def smallMantissa : @& Quantity k κ → Int64
  | .mkSmall _ m _ _ _ _ _ => m
  | .mkBig .. => Decimal.i64Zero

/-- Zero-allocation `Int32` exponent reader for inline small quantities (`0` if big). -/
@[no_expose] def smallExp : @& Quantity k κ → Int32
  | .mkSmall _ _ e _ _ _ _ => e
  | .mkBig .. => Decimal.i32Zero

/-- Push ASCII decimal digits of a `UInt64` into an exclusive `ByteArray`. -/
@[inline] private def pushUInt64AsciiQ (buf : ByteArray) (n : UInt64) : ByteArray :=
  if n < 10 then
    buf.push (n.toUInt8 + 48)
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
        else
          let b := go b (v / 10) fuel
          b.push ((v % 10).toUInt8 + 48)
    go buf n 20

private def pushStrBytesRecQ (buf : ByteArray) (s : @& String) (i : Nat) : ByteArray :=
  if h : i < s.utf8ByteSize then
    pushStrBytesRecQ (buf.push (s.getUTF8Byte ⟨i⟩ h)) s (i + 1)
  else buf
termination_by s.utf8ByteSize - i

@[inline] private def pushStrBytesQ (buf : ByteArray) (s : @& String) : ByteArray :=
  if h1 : 1 = s.utf8ByteSize then
    buf.push (s.getUTF8Byte ⟨0⟩ (show 0 < s.utf8ByteSize by omega))
  else if h2 : 2 = s.utf8ByteSize then
    let buf := buf.push (s.getUTF8Byte ⟨0⟩ (show 0 < s.utf8ByteSize by omega))
    buf.push (s.getUTF8Byte ⟨1⟩ (show 1 < s.utf8ByteSize by omega))
  else
    pushStrBytesRecQ buf s 0

private def i32Neg1Q : Int32 := -1
private def i32Neg2Q : Int32 := -2

/-- Single-call fast ASCII encoder for inline `mkSmall` quantities with a `pow10` unit (replaces 4 cross-TU calls
with 1 match; returns `""` on miss). -/
private def push3DigitsQ (buf : ByteArray) (n : UInt64) : ByteArray :=
  let buf := buf.push ((n / 100).toUInt8 + 48)
  let r := n % 100
  let buf := buf.push ((r / 10).toUInt8 + 48)
  buf.push ((r % 10).toUInt8 + 48)

private def pushUInt64GroupedQ (buf : ByteArray) (n : UInt64) (grpByte : UInt8) : ByteArray :=
  if n < 1000 then pushUInt64AsciiQ buf n
  else if n < 1000000 then
    let buf := pushUInt64AsciiQ buf (n / 1000)
    let buf := buf.push grpByte
    push3DigitsQ buf (n % 1000)
  else if n < 1000000000 then
    let hi := n / 1000000
    let rem := n % 1000000
    let buf := pushUInt64AsciiQ buf hi
    let buf := buf.push grpByte
    let buf := push3DigitsQ buf (rem / 1000)
    let buf := buf.push grpByte
    push3DigitsQ buf (rem % 1000)
  else
    let rec go (b : ByteArray) (v : UInt64) (fuel : Nat) : ByteArray :=
      match fuel with
      | 0 => b
      | fuel + 1 =>
        if v < 1000 then pushUInt64AsciiQ b v
        else
          let b := go b (v / 1000) fuel
          let b := b.push grpByte
          push3DigitsQ b (v % 1000)
    go buf n 8

private def pow10U64Q (k : Nat) : UInt64 :=
  match k with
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
  | 10 => 10000000000
  | 11 => 100000000000
  | 12 => 1000000000000
  | 13 => 10000000000000
  | 14 => 100000000000000
  | 15 => 1000000000000000
  | 16 => 10000000000000000
  | 17 => 100000000000000000
  | _ => 1000000000000000000

private def pushFixedDigitsQ (buf : ByteArray) (v : UInt64) (width : Nat) : ByteArray :=
  match width with
  | 0 => buf
  | w + 1 =>
    let b := pushFixedDigitsQ buf (v / 10) w
    b.push ((v % 10).toUInt8 + 48)

private def stripU64TrailQ (m : UInt64) (e : Int32) (fuel : Nat) : UInt64 × Int32 :=
  match fuel with
  | 0 => (m, e)
  | fuel + 1 =>
    if m % 10 == 0 then stripU64TrailQ (m / 10) (e + Decimal.i32One) fuel
    else (m, e)

private def formatSmallBaseCore (neg : Bool) (am : UInt64) (effE : Int32)
    (sym : @& String) (symLen : Nat) (maxLen : Nat) (decByte : UInt8) (grpByte : UInt8) : String :=
  if effE == Decimal.i32Zero then
    let buf := ByteArray.emptyWithCapacity (30 + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let buf := if grpByte == 0 then pushUInt64AsciiQ buf am else pushUInt64GroupedQ buf am grpByte
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytesQ buf sym
      String.fromUTF8! buf
    else ""
  else if effE == i32Neg1Q then
    let buf := ByteArray.emptyWithCapacity (32 + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let whole := am / 10
    let buf := if grpByte == 0 then pushUInt64AsciiQ buf whole else pushUInt64GroupedQ buf whole grpByte
    let buf := buf.push decByte
    let buf := buf.push ((am % 10).toUInt8 + 48)
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytesQ buf sym
      String.fromUTF8! buf
    else ""
  else if effE == i32Neg2Q then
    let buf := ByteArray.emptyWithCapacity (34 + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let whole := am / 100
    let buf := if grpByte == 0 then pushUInt64AsciiQ buf whole else pushUInt64GroupedQ buf whole grpByte
    let f := am % 100
    let buf := buf.push decByte
    let buf := buf.push ((f / 10).toUInt8 + 48)
    let buf := buf.push ((f % 10).toUInt8 + 48)
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytesQ buf sym
      String.fromUTF8! buf
    else ""
  else if effE < Decimal.i32Zero && effE ≥ (-18 : Int32) then
    let fracW := (-effE).toInt.toNat
    let p := pow10U64Q fracW
    let whole := am / p
    let frac := am % p
    let buf := ByteArray.emptyWithCapacity (36 + fracW + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let buf := if grpByte == 0 then pushUInt64AsciiQ buf whole else pushUInt64GroupedQ buf whole grpByte
    let buf := buf.push decByte
    let buf := pushFixedDigitsQ buf frac fracW
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytesQ buf sym
      String.fromUTF8! buf
    else ""
  else if effE > Decimal.i32Zero && effE ≤ (6 : Int32) then
    let p := pow10U64Q effE.toInt.toNat
    if am ≤ 9000000000000000000 / p then
      let scaled := am * p
      let buf := ByteArray.emptyWithCapacity (30 + sym.utf8ByteSize)
      let buf := if neg then buf.push 45 else buf
      let buf := if grpByte == 0 then pushUInt64AsciiQ buf scaled else pushUInt64GroupedQ buf scaled grpByte
      let numLen := buf.size
      if numLen + 1 + symLen ≤ maxLen then
        let buf := buf.push 32
        let buf := pushStrBytesQ buf sym
        String.fromUTF8! buf
      else ""
    else ""
  else ""

@[no_expose] def encodeSmallBase (x : @& Quantity k κ) (sym : @& String) (symLen : Nat) (maxLen : Nat)
    (decByte : UInt8 := 46) (grpByte : UInt8 := 0) : String :=
  match x with
  | .mkSmall u m e _ _ _ _ =>
    let p10 := u.pow10
    if p10 != notPow10 then
      let effE := if m == Decimal.i64Zero then Decimal.i32Zero else e + p10.toInt32
      let neg := m < Decimal.i64Zero
      let am : UInt64 := if neg then (-m).toUInt64 else m.toUInt64
      formatSmallBaseCore neg am effE sym symLen maxLen decByte grpByte
    else
      let si := u.smallInt
      if si != Decimal.i64Zero && (-2000000000 : Int64) ≤ m && m ≤ (2000000000 : Int64) then
        if m == Decimal.i64Zero then
          formatSmallBaseCore false 0 Decimal.i32Zero sym symLen maxLen decByte grpByte
        else
          let prod := m * si
          let neg := prod < Decimal.i64Zero
          let am0 : UInt64 := if neg then (-prod).toUInt64 else prod.toUInt64
          let (am, effE) := if am0 % 10 == 0 then stripU64TrailQ am0 e 19 else (am0, e)
          formatSmallBaseCore neg am effE sym symLen maxLen decByte grpByte
      else ""
  | .mkBig .. => ""

private def ofDecimal (d : Decimal) (u : QUnit k) : Quantity k κ :=
  match d with
  | .small m e hins hze hnt => .mkSmall u.1 m e u.2 hins hze hnt
  | .big m e hout hze hnt => .mkBig u.1 m e u.2 hout hze hnt

private theorem ofDecimal_unit (d : Decimal) (u : QUnit k) : (ofDecimal d u : Quantity k κ).unit = u.1 := by
  cases d <;> rfl

private theorem ofDecimal_amount (d : Decimal) (u : QUnit k) : (ofDecimal d u : Quantity k κ).amount = d := by
  cases d <;> rfl

/-- **The value**: the quantity in its dimension's base unit, exactly. -/
def value (q : Quantity k κ) : Rat := q.amount.val * q.unit.factor

private theorem value_ofDecimal (d : Decimal) (u : QUnit k) : (ofDecimal d u : Quantity k κ).value = d.val * u.1.factor := by
  simp only [value, ofDecimal_unit, ofDecimal_amount]

/-- A quantity of an amount in a unit. -/
@[no_expose] def make (amount : Decimal) (u : QUnit k) : Quantity k := ofDecimal amount u

private def mkSmallStripLoop (u : QUnit k) (neg : Bool) (a : UInt64) (e : Int32)
    (ha : a.toNat ≤ 4000000000000000000) (hne : a.toNat ≠ 0)
    (he : -(1000000000 : Int) ≤ e.toInt ∧ e.toInt ≤ 1000000000) : Quantity k κ :=
  if h10 : a % 10 == 0 then
    let a' := a / 10
    let e' := e + Decimal.i32One
    have ha' : a'.toNat < a.toNat := by
      have hmod : a.toNat % 10 = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h10)
      have : a'.toNat = a.toNat / 10 := rfl
      omega
    have hne' : a'.toNat ≠ 0 := by
      have hmod : a.toNat % 10 = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h10)
      have : a'.toNat = a.toNat / 10 := rfl
      omega
    if he' : e' ≤ smallELim32 then
      have he1 : e'.toInt = e.toInt + 1 := by
        dsimp only [e']; rw [Int32.toInt_add, Decimal.i32One_eq]
        change (e.toInt + 1).bmod (2 ^ 32) = e.toInt + 1
        exact bmod32_eq (by omega) (by omega)
      mkSmallStripLoop u neg a' e' (by omega) hne' ⟨by omega, Int32.le_iff_toInt_le.mp he'⟩
    else
      ofDecimal (Decimal.normalize (if neg then -(a.toNat : Int) else (a.toNat : Int)) e.toInt) u
  else
    let s : Int64 := if neg then -(a.toInt64) else a.toInt64
    have hlt : a.toNat < 2 ^ 63 := by omega
    have hai : a.toInt64.toInt = (a.toNat : Int) := Decimal.uint64_toInt64_toInt_of_le a hlt
    have hsi : s.toInt = if neg then -(a.toNat : Int) else (a.toNat : Int) := by
      dsimp only [s]; split
      · rw [Int64.toInt_neg, hai]; exact bmod64_eq (by omega) (by omega)
      · exact hai
    .mkSmall u.1 s e u.2
      ⟨by rw [hsi]; unfold smallMLim; split <;> omega, by rw [hsi]; unfold smallMLim; split <;> omega, he.1, he.2⟩
      (fun h0 => by exfalso; have hsz : s.toInt = 0 := by rw [h0]; rfl
                    rw [hsi] at hsz; cases neg <;> simp at hsz <;> omega)
      (fun _ => by
        have hmod : a.toNat % 10 ≠ 0 := by
          intro hz; exact h10 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by change a.toNat % 10 = 0; exact hz)))
        rw [hsi]; split <;> omega)
termination_by a.toNat

private theorem unit_mkSmallStripLoop (u : QUnit k) (neg : Bool) (a : UInt64) (e : Int32)
    (ha : a.toNat ≤ 4000000000000000000) (hne : a.toNat ≠ 0)
    (he : -(1000000000 : Int) ≤ e.toInt ∧ e.toInt ≤ 1000000000) :
    (mkSmallStripLoop (κ := κ) u neg a e ha hne he).unit = u.1 := by
  unfold mkSmallStripLoop
  split
  · dsimp only; split
    · exact unit_mkSmallStripLoop ..
    · exact ofDecimal_unit ..
  · rfl
termination_by a.toNat

private theorem value_mkSmallStripLoop (u : QUnit k) (neg : Bool) (a : UInt64) (e : Int32)
    (ha : a.toNat ≤ 4000000000000000000) (hne : a.toNat ≠ 0)
    (he : -(1000000000 : Int) ≤ e.toInt ∧ e.toInt ≤ 1000000000) :
    (mkSmallStripLoop (κ := κ) u neg a e ha hne he).value =
      ((if neg then -(a.toNat : Int) else (a.toNat : Int) : Int) : Rat) * (10 : Rat) ^ e.toInt * u.1.factor := by
  unfold mkSmallStripLoop
  split
  · rename_i h10
    have hmod : a.toNat % 10 = 0 := congrArg UInt64.toNat (beq_iff_eq.mp h10)
    have hmul : a.toNat / 10 * 10 = a.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have ha' : (a / 10).toNat < a.toNat := by change a.toNat / 10 < a.toNat; omega
    dsimp only
    split
    · rename_i he'
      have he1 : (e + Decimal.i32One).toInt = e.toInt + 1 := by
        rw [Int32.toInt_add, Decimal.i32One_eq]; change (e.toInt + 1).bmod (2 ^ 32) = e.toInt + 1
        exact bmod32_eq (by omega) (by omega)
      rw [value_mkSmallStripLoop]
      have hd : (a / 10).toNat = a.toNat / 10 := rfl
      rw [hd, he1, ten_zpow_add, Rat.zpow_one]
      have hcast : (((a.toNat / 10 : Nat) : Int) : Rat) * 10 = ((a.toNat : Int) : Rat) := by exact_mod_cast hmul
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · grind
      · have hcastN : (-(a.toNat / 10 : Nat) : Int) * 10 = (-(a.toNat : Nat) : Int) := by omega
        have hcastR : (((-(a.toNat / 10 : Nat) : Int) : Rat)) * 10 = (((-(a.toNat : Nat) : Int) : Rat)) := by exact_mod_cast hcastN
        grind
    · rw [value_ofDecimal, Decimal.val_normalize]
  · have hlt : a.toNat < 2 ^ 63 := by omega
    have hai : a.toInt64.toInt = (a.toNat : Int) := Decimal.uint64_toInt64_toInt_of_le a hlt
    have hsi : (if neg then -a.toInt64 else a.toInt64).toInt = if neg then -(a.toNat : Int) else (a.toNat : Int) := by
      split
      · rw [Int64.toInt_neg, hai]; exact bmod64_eq (by omega) (by omega)
      · exact hai
    simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hsi]
termination_by a.toNat

/-- Direct unboxed constructor for `Quantity k` (no kind) from `(m : Int64, e : Int32)` without allocating a `Decimal`,
including zero-alloc `UInt64` trailing-zero stripping via `mkSmallStripLoop`. -/
@[no_expose] def makeSmallFast (m : Int64) (e : Int32) (u : @& QUnit k) : Quantity k :=
  if hm : m = Decimal.i64Zero then
    .mkSmall u.1 Decimal.i64Zero Decimal.i32Zero u.2 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
  else if hok : smallNegMLim64 ≤ m ∧ m ≤ smallMLim64 ∧ smallNegELim32 ≤ e ∧ e ≤ smallELim32 then
    if hnt : Decimal.notDiv10 m = true then
      .mkSmall u.1 m e u.2
        ⟨Int64.le_iff_toInt_le.mp hok.1, Int64.le_iff_toInt_le.mp hok.2.1,
         Int32.le_iff_toInt_le.mp hok.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2⟩
        (fun h0 => absurd h0 hm)
        (fun _ => Decimal.notDiv10_spec hnt hok.1)
    else
      let neg : Bool := m < Decimal.i64Zero
      let a : UInt64 := if neg then (-m).toUInt64 else m.toUInt64
      have ha_eq : (if neg then -(a.toNat : Int) else (a.toNat : Int)) = m.toInt ∧ a.toNat ≤ 4000000000000000000 := by
        have hlo : -(4000000000000000000 : Int) ≤ m.toInt := Int64.le_iff_toInt_le.mp hok.1
        have hhi : m.toInt ≤ 4000000000000000000 := Int64.le_iff_toInt_le.mp hok.2.1
        dsimp only [a, neg]; split
        · rename_i hn
          have hlt0 : m.toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
          have hnm : (-m).toInt = -m.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
          have := Decimal.int64_toUInt64_toNat_of_nonneg (-m) (by omega); omega
        · rename_i hn
          have hge0 : 0 ≤ m.toInt := by
            have : ¬(m < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
            have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
          have := Decimal.int64_toUInt64_toNat_of_nonneg m hge0; omega
      have hne : a.toNat ≠ 0 := by
        intro hz
        have hmz : m.toInt = 0 := by rw [← ha_eq.1, hz]; split <;> omega
        exact hm (Int64.toInt_inj.mp (by rw [Decimal.i64Zero_eq, Int64.toInt_zero]; exact hmz))
      mkSmallStripLoop u neg a e ha_eq.2 hne ⟨Int32.le_iff_toInt_le.mp hok.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2⟩
  else
    ofDecimal (Decimal.normalize m.toInt e.toInt) u

theorem makeSmallFast_unit (m : Int64) (e : Int32) (u : QUnit k) :
    (makeSmallFast m e u : Quantity k).unit = u.1 := by
  unfold makeSmallFast; split
  · rfl
  · split
    · split
      · rfl
      · exact unit_mkSmallStripLoop ..
    · exact ofDecimal_unit ..

theorem makeSmallFast_value (m : Int64) (e : Int32) (u : QUnit k) :
    (makeSmallFast m e u : Quantity k).value = (m.toInt : Rat) * (10 : Rat) ^ e.toInt * u.1.factor := by
  unfold makeSmallFast; split
  · rename_i hm
    simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hm, Decimal.i64Zero_eq]
    push_cast; grind
  · split
    · split
      · rfl
      · rename_i hm hok _
        dsimp only
        rw [value_mkSmallStripLoop]
        have hlo : -(4000000000000000000 : Int) ≤ m.toInt := Int64.le_iff_toInt_le.mp hok.1
        have hhi : m.toInt ≤ 4000000000000000000 := Int64.le_iff_toInt_le.mp hok.2.1
        have ha_eq : (if decide (m < Decimal.i64Zero) = true then -((if decide (m < Decimal.i64Zero) = true then (-m).toUInt64 else m.toUInt64).toNat : Int)
            else ((if decide (m < Decimal.i64Zero) = true then (-m).toUInt64 else m.toUInt64).toNat : Int)) = m.toInt := by
          split
          · rename_i hn
            have hlt0 : m.toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
            have hnm : (-m).toInt = -m.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
            have := Decimal.int64_toUInt64_toNat_of_nonneg (-m) (by omega); omega
          · rename_i hn
            have hge0 : 0 ≤ m.toInt := by
              have : ¬(m < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
              have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
            have := Decimal.int64_toUInt64_toNat_of_nonneg m hge0; omega
        rw [ha_eq]
    · rw [value_ofDecimal, Decimal.val_normalize]

@[simp] theorem make_unit (d : Decimal) (u : QUnit k) : (make d u).unit = u.1 := ofDecimal_unit d u
@[simp] theorem make_amount (d : Decimal) (u : QUnit k) : (make d u).amount = d := ofDecimal_amount d u

@[simp] theorem value_make (d : Decimal) (u : QUnit k) : (make d u).value = d.val * u.1.factor := value_ofDecimal d u

/-- **A quantity of no kind as one of any kind** (VIM 1.2: one of no kind takes the other's); the coercion below. -/
@[no_expose] def adopt : Quantity k → Quantity k κ
  | .mkSmall u m e hd hi hz hnt => .mkSmall u m e hd hi hz hnt
  | .mkBig u m e hd ho hz hnt => .mkBig u m e hd ho hz hnt

@[simp] theorem adopt_unit (q : Quantity k) : (q.adopt : Quantity k κ).unit = q.unit := by cases q <;> rfl
@[simp] theorem adopt_amount (q : Quantity k) : (q.adopt : Quantity k κ).amount = q.amount := by cases q <;> rfl

@[simp] theorem value_adopt (q : Quantity k) : (q.adopt : Quantity k κ).value = q.value := by
  simp only [value, adopt_unit, adopt_amount]

/-- Direct unboxed constructor for `Quantity k κ` avoiding `.adopt` on the 90% non-div-10 fast path. -/
@[no_expose] def makeSmallFastK (m : Int64) (e : Int32) (u : @& QUnit k) : Quantity k κ :=
  if hm : m = Decimal.i64Zero then
    .mkSmall u.1 Decimal.i64Zero Decimal.i32Zero u.2 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
  else if hok : smallNegMLim64 ≤ m ∧ m ≤ smallMLim64 ∧ smallNegELim32 ≤ e ∧ e ≤ smallELim32 then
    if hnt : Decimal.notDiv10 m = true then
      .mkSmall u.1 m e u.2
        ⟨Int64.le_iff_toInt_le.mp hok.1, Int64.le_iff_toInt_le.mp hok.2.1,
         Int32.le_iff_toInt_le.mp hok.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2⟩
        (fun h0 => absurd h0 hm)
        (fun _ => Decimal.notDiv10_spec hnt hok.1)
    else
      (makeSmallFast m e u).adopt
  else
    (makeSmallFast m e u).adopt

theorem makeSmallFastK_unit (m : Int64) (e : Int32) (u : QUnit k) :
    (makeSmallFastK m e u : Quantity k κ).unit = u.1 := by
  unfold makeSmallFastK; split
  · rfl
  · split
    · split
      · rfl
      · rw [adopt_unit, makeSmallFast_unit]
    · rw [adopt_unit, makeSmallFast_unit]

theorem makeSmallFastK_value (m : Int64) (e : Int32) (u : QUnit k) :
    (makeSmallFastK m e u : Quantity k κ).value = (m.toInt : Rat) * (10 : Rat) ^ e.toInt * u.1.factor := by
  unfold makeSmallFastK; split
  · rename_i hm
    simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hm, Decimal.i64Zero_eq]
    push_cast; grind
  · split
    · split
      · rfl
      · rw [value_adopt, makeSmallFast_value]
    · rw [value_adopt, makeSmallFast_value]

/-- **Drops the kind**: the same value, of no kind. Crossing from one kind to another is explicit: `forget`, then
`asKind`. -/
@[no_expose] def forget : Quantity k κ → Quantity k
  | .mkSmall u m e hd hi hz hnt => .mkSmall u m e hd hi hz hnt
  | .mkBig u m e hd ho hz hnt => .mkBig u m e hd ho hz hnt

@[simp] theorem forget_unit (q : Quantity k κ) : q.forget.unit = q.unit := by cases q <;> rfl
@[simp] theorem forget_amount (q : Quantity k κ) : q.forget.amount = q.amount := by cases q <;> rfl

@[simp] theorem value_forget (q : Quantity k κ) : q.forget.value = q.value := by
  simp only [value, forget_unit, forget_amount]


/-- **The range of an amount's power of ten** a quantity is made with: past it, `make?` refuses (`outOfRange`), as a
value of a million digits is not computed with in useful time. -/
def maxExponent : Nat := 100000

/-- A quantity of `m × 10^e` in a unit: `outOfRange` when a non-zero amount's power of ten is past `maxExponent`. -/
def make? (m : Int) (e : Int) (u : QUnit k) : Outcome (Quantity k) :=
  if m = 0 then .ok (make 0 u) else if e.natAbs > maxExponent then .error .outOfRange else .ok (make (Decimal.make m e) u)

/-- The unit of a quantity, its dimension in the type. -/
def qunit (q : Quantity k κ) : QUnit k := ⟨q.unit, q.dimension_eq⟩

@[simp] theorem qunit_val (q : Quantity k κ) : q.qunit.1 = q.unit := rfl
@[simp] theorem qunit_make (d : Decimal) (u : QUnit k) : (make d u).qunit = u := Subtype.ext (make_unit d u)

/-- **A quantity of a value in a unit**, when the value has a decimal amount there (proved by `h`). -/
@[no_expose] def ofValue (u : QUnit k) (v : Rat) (h : IsDecimal (v / u.1.factor)) : Quantity k κ :=
  if h1 : u.1.pow10 = 0 then
    have hf1 : u.1.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero h1
    ofDecimal (Decimal.ofRatExact v (by
      rw [hf1] at h
      have hv : v / 1 = v := by grind
      rw [hv] at h
      exact h)) u
  else
    ofDecimal (Decimal.ofRatExact (v / u.1.factor) h) u

@[simp] theorem unit_ofValue (u : QUnit k) (v : Rat) (h) : (ofValue u v h : Quantity k κ).unit = u.1 := by
  unfold ofValue; split <;> exact ofDecimal_unit ..

/-- The kind of a quantity: the one its type names, `none` for no kind. -/
def kind (_ : Quantity k κ) : Option String := κ

/-- **Changes a quantity, keeping its kind**: `f` works on the quantity of no kind, and the result is given back the
kind `κ`. The extension point for an operation of one kind the library lacks: it cannot change a kind. -/
def map (f : Quantity k → Quantity k) (q : Quantity k κ) : Quantity k κ :=
  (f q.forget).adopt

/-- **Combines two quantities of one kind, keeping it**: `map` for two operands, both of the kind `κ` (one of no kind
adopts it). -/
def map₂ (f : Quantity k → Quantity k → Quantity k) (x y : Quantity k κ) : Quantity k κ :=
  (f x.forget y.forget).adopt

/-- **A quantity of no kind as one of the kind `s`**: `(make 1 Gy').asKind "absorbed dose"`. -/
def asKind (q : Quantity k) (s : String) : Quantity k (some s) := q.adopt

/-- **One of no kind takes the other's** (VIM 1.2): a quantity of no kind is one of any kind, so `gy + make 1 u`
adopts the kind of `gy`, and `gy + sv` of two kinds does not compile. -/
instance : CoeTail (Quantity k) (Quantity k (some s)) := ⟨adopt⟩

/-- A quantity whose kind is known only at run time, as one read from a text names it. -/
abbrev AnyKind (k : Dimension) := Σ κ : Option String, Quantity k κ

/-- **Quantities of run-time kinds as quantities of one kind**: the kind one names, those of no kind taking it;
`none` when two kinds are named (VIM 1.2). The one way to bring quantities read at run time into an operation of one
kind. -/
def AnyKind.join (xs : List (AnyKind k)) : Option (Σ κ : Option String, List (Quantity k κ)) :=
  match xs.filterMap (·.1) with
  | [] => some ⟨none, xs.map fun ⟨_, q⟩ => q.forget.adopt⟩
  | s :: rest => if rest.all (· == s) then some ⟨some s, xs.map fun ⟨_, q⟩ => q.forget.adopt⟩
    else none


@[simp] theorem value_ofValue (u : QUnit k) (v : Rat) (h) : (ofValue u v h : Quantity k κ).value = v := by
  have := Rat.ne_of_gt u.1.pos
  unfold ofValue
  split
  · rename_i h1
    have hf1 := QUnit'.factor_eq_one_of_pow10_zero h1
    simp only [value_ofDecimal, hf1, Rat.mul_one, Decimal.val_ofRatExact]
  · simp only [value_ofDecimal, Decimal.val_ofRatExact]; grind

/-- An amount times a decimal factor ratio is a decimal. -/
theorem isDecimal_in (q : Quantity k κ) (u : QUnit k) (h : IsDecimal (q.unit.factor / u.1.factor)) :
    IsDecimal (q.value / u.1.factor) := by
  have e : q.value / u.1.factor = q.amount.val * (q.unit.factor / u.1.factor) := by
    simp only [value]; have := Rat.ne_of_gt u.1.pos; grind
  rw [e]; exact q.amount.isDecimal.mul h

/-! ## Equality by value -/

/-- **Equivalent**: the same value (`1 km` and `1000 m`). -/
def equiv (x y : Quantity k κ) : Prop := x.value = y.value

theorem value_eq_of_same_factor {x y : Quantity k κ} (hf : x.unit.factor = y.unit.factor) :
    x.value = y.value ↔ x.amount = y.amount := by
  have hpos := Rat.ne_of_gt y.unit.pos
  simp only [value, hf]
  constructor
  · intro h; exact Decimal.ext (by grind)
  · intro h; rw [h]

theorem value_lt_of_same_factor {x y : Quantity k κ} (hf : x.unit.factor = y.unit.factor) :
    x.value < y.value ↔ x.amount < y.amount := by
  have hpos := y.unit.pos
  simp only [value, hf, LT.lt]
  constructor
  · intro h
    if hlt : x.amount.val < y.amount.val then exact hlt
    else
      have hge : y.amount.val ≤ x.amount.val := Rat.not_lt.1 hlt
      have hm := Rat.mul_le_mul_of_nonneg_right hge (Rat.le_of_lt hpos)
      exact absurd h (Rat.not_lt.2 hm)
  · intro h; exact Rat.mul_lt_mul_of_pos_right h hpos

theorem value_le_of_same_factor {x y : Quantity k κ} (hf : x.unit.factor = y.unit.factor) :
    x.value ≤ y.value ↔ x.amount ≤ y.amount := by
  have hpos := y.unit.pos
  simp only [value, hf, LE.le]
  constructor
  · intro h
    if hle : x.amount.val ≤ y.amount.val then exact hle
    else
      have hlt : y.amount.val < x.amount.val := Rat.not_le.1 hle
      have hm := Rat.mul_lt_mul_of_pos_right hlt hpos
      exact absurd h (Rat.not_le.2 hm)
  · intro h; exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hpos)

instance (x y : Quantity k κ) : Decidable (equiv x y) :=
  if hf : x.unit.factor = y.unit.factor then
    decidable_of_iff (x.amount = y.amount) (value_eq_of_same_factor hf).symm
  else
    inferInstanceAs (Decidable (x.value = y.value))

instance : BEq (Quantity k κ) := ⟨fun x y => decide (equiv x y)⟩
instance : Hashable (Quantity k κ) := ⟨fun q => mixHash (hash q.value.num) (hash q.value.den)⟩

theorem equiv_refl (x : Quantity k κ) : equiv x x := rfl
theorem equiv_symm {x y : Quantity k κ} (h : equiv x y) : equiv y x := h.symm
theorem equiv_trans {x y z : Quantity k κ} (h : equiv x y) (h' : equiv y z) : equiv x z := h.trans h'
/-- Equivalent quantities hash equally. -/
theorem hash_equiv {x y : Quantity k κ} (h : equiv x y) : hash x = hash y := by
  simp only [hash, equiv] at *; rw [h]
theorem beq_iff {x y : Quantity k κ} : (x == y) = true ↔ equiv x y := by
  show decide (equiv x y) = true ↔ equiv x y
  exact Iff.of_eq (@decide_eq_true_eq (equiv x y) _)

/-! ## Order by value -/

instance : LT (Quantity k κ) := ⟨fun x y => x.value < y.value⟩
instance : LE (Quantity k κ) := ⟨fun x y => x.value ≤ y.value⟩
theorem lt_def {x y : Quantity k κ} : x < y ↔ x.value < y.value := Iff.rfl
theorem le_def {x y : Quantity k κ} : x ≤ y ↔ x.value ≤ y.value := Iff.rfl
instance (x y : Quantity k κ) : Decidable (x < y) :=
  if hf : x.unit.factor = y.unit.factor then
    decidable_of_iff (x.amount < y.amount) (value_lt_of_same_factor hf).symm
  else
    inferInstanceAs (Decidable (x.value < y.value))
instance (x y : Quantity k κ) : Decidable (x ≤ y) :=
  if hf : x.unit.factor = y.unit.factor then
    decidable_of_iff (x.amount ≤ y.amount) (value_le_of_same_factor hf).symm
  else
    inferInstanceAs (Decidable (x.value ≤ y.value))
/-- Comparison by value (zero-allocation, zero-RC, zero-`Rat` fast path on `mkSmall` + `QUnit'.pow10`). -/
@[no_expose] def compareValue (x y : @& Quantity k κ) : Ordering :=
  match x, y with
  | .mkSmall ux mx ex _ _ _ _, .mkSmall uy my ey _ _ _ _ =>
    if ux.pow10 != notPow10 && uy.pow10 != notPow10 then
      let z64 := Decimal.i64Zero
      let shift : Int32 := ux.pow10.toInt32 - uy.pow10.toInt32
      let ex' : Int32 := if mx = z64 then Decimal.i32Zero else ex + shift
      if ex' = ey then
        if mx < my then .lt else if mx = my then .eq else .gt
      else if mx = z64 then
        if z64 < my then .lt else if my = z64 then .eq else .gt
      else if my = z64 then
        if mx < z64 then .lt else .gt
      else if mx < z64 && z64 < my then .lt
      else if z64 < mx && my < z64 then .gt
      else if ey < ex' then
        let d := ex' - ey
        if d ≤ Decimal.i32Nine && smallNegMulLim64 ≤ mx && mx ≤ smallMulLim64 then
          let lhs := mx * Decimal.pow10_64_i32 d
          if lhs < my then .lt else if lhs = my then .eq else .gt
        else
          let xv := x.value; let yv := y.value
          if xv < yv then .lt else if xv = yv then .eq else .gt
      else
        let d := ey - ex'
        if d ≤ Decimal.i32Nine && smallNegMulLim64 ≤ my && my ≤ smallMulLim64 then
          let rhs := my * Decimal.pow10_64_i32 d
          if mx < rhs then .lt else if mx = rhs then .eq else .gt
        else
          let xv := x.value; let yv := y.value
          if xv < yv then .lt else if xv = yv then .eq else .gt
    else if ux.factor = uy.factor then
      x.amount.cmp y.amount
    else
      let xv := x.value; let yv := y.value
      if xv < yv then .lt else if xv = yv then .eq else .gt
  | _, _ =>
    if x.unit.factor = y.unit.factor then
      x.amount.cmp y.amount
    else
      let xv := x.value; let yv := y.value
      if xv < yv then .lt else if xv = yv then .eq else .gt
instance : Ord (Quantity k κ) := ⟨compareValue⟩

def min (x y : Quantity k κ) : Quantity k κ := if x ≤ y then x else y
def max (x y : Quantity k κ) : Quantity k κ := if y ≤ x then x else y
/-- **Clamped** to a range `[lo, hi]`: `outOfDomain` when the range is empty (`hi < lo`), as no value lies in it. -/
def clamp (x lo hi : Quantity k κ) : Outcome (Quantity k κ) :=
  if hi < lo then .error .outOfDomain else .ok (if x < lo then lo else if hi < x then hi else x)
def between (x lo hi : Quantity k κ) : Bool := decide (lo ≤ x) && decide (x ≤ hi)

theorem min_le_left (x y : Quantity k κ) : min x y ≤ x := by
  show (min x y).value ≤ x.value; unfold min; split
  · exact Rat.le_refl
  · rename_i h; exact Rat.le_of_lt (Rat.not_le.1 h)
theorem min_le_right (x y : Quantity k κ) : min x y ≤ y := by
  show (min x y).value ≤ y.value; unfold min; split
  · assumption
  · exact Rat.le_refl
theorem le_max_left (x y : Quantity k κ) : x ≤ max x y := by
  show x.value ≤ (max x y).value; unfold max; split
  · exact Rat.le_refl
  · rename_i h; exact Rat.le_of_lt (Rat.not_le.1 h)
theorem le_max_right (x y : Quantity k κ) : y ≤ max x y := by
  show y.value ≤ (max x y).value; unfold max; split
  · assumption
  · exact Rat.le_refl
/-- `min` and `max` return one of their arguments (the combiners are selections). -/
theorem min_mem (x y : Quantity k κ) : min x y = x ∨ min x y = y := by unfold min; split <;> simp
theorem max_mem (x y : Quantity k κ) : max x y = x ∨ max x y = y := by unfold max; split <;> simp
/-- A clamped value lies in a non-empty range. -/
theorem clamp_between {x lo hi r : Quantity k κ} (h : clamp x lo hi = .ok r) : lo ≤ r ∧ r ≤ hi := by
  unfold clamp at h
  split at h
  · simp at h
  · rename_i h0; simp only [Except.ok.injEq] at h; subst h
    simp only [lt_def, Rat.not_lt] at h0
    rw [le_def, le_def]
    by_cases h1 : x < lo
    · simp only [h1, ite_true]; simp only [lt_def] at h1; constructor <;> first | exact Rat.le_refl | grind
    · simp only [h1, ite_false]; simp only [lt_def, Rat.not_lt] at h1
      by_cases h2 : hi < x
      · simp only [h2, ite_true]; simp only [lt_def] at h2; constructor <;> first | exact Rat.le_refl | grind
      · simp only [h2, ite_false]; simp only [lt_def, Rat.not_lt] at h2; constructor <;> grind

/-! ## Conversion -/

@[inline] private def convertSmallInt (uq : QUnit') (mq : Int64) (eq : Int32) (u : QUnit k)
    (hs : u.1.pow10 = 0 ∧ uq.smallInt ≠ Decimal.i64Zero)
    (hfit : smallNegMulLim64 ≤ mq ∧ mq ≤ smallMulLim64) : Quantity k κ :=
  let p0 := mq * uq.smallInt
  let neg : Bool := p0 < Decimal.i64Zero
  let a0 : UInt64 := if neg then (-p0).toUInt64 else p0.toUInt64
  let d100 : Bool := a0 % 100 == 0
  let a1 : UInt64 := if d100 then a0 / 100 else a0
  let e1 : Int32 := if d100 then eq + Decimal.i32Two else eq
  let d10 : Bool := a1 % 10 == 0
  let a2 : UInt64 := if d10 then a1 / 10 else a1
  let e2 : Int32 := if d10 then e1 + Decimal.i32One else e1
  let p2 : Int64 := if neg then -(a2.toInt64) else a2.toInt64
  if hok : a2 != 0 ∧ a2 % 10 != 0 ∧ smallNegMLim64 ≤ p2 ∧ p2 ≤ smallMLim64 ∧ smallNegELim32 ≤ e2 ∧ e2 ≤ smallELim32 then
    have ha0 : a0.toNat ≤ 4000000000000000000 := by
      have hprod := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2⟩
        ⟨by have := (uq.smallInt_spec hs.2).2.1; omega, (uq.smallInt_spec hs.2).2.2⟩
      have hp0 : p0.toInt = mq.toInt * uq.smallInt.toInt := by
        dsimp only [p0]; rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
      dsimp only [a0, neg]; split
      · rename_i hn
        have hlt0 : p0.toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
        have hnp : (-p0).toInt = -p0.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
        have := Decimal.int64_toUInt64_toNat_of_nonneg (-p0) (by omega); omega
      · rename_i hn
        have hge0 : 0 ≤ p0.toInt := by
          have : ¬(p0 < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
          have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
        have := Decimal.int64_toUInt64_toNat_of_nonneg p0 hge0; omega
    have ha1 : a1.toNat ≤ a0.toNat := by dsimp only [a1]; split <;> first | exact Nat.div_le_self _ _ | exact Nat.le_refl _
    have ha2 : a2.toNat ≤ a1.toNat := by dsimp only [a2]; split <;> first | exact Nat.div_le_self _ _ | exact Nat.le_refl _
    have hlt : a2.toNat < 2 ^ 63 := by omega
    have ha2i : a2.toInt64.toInt = (a2.toNat : Int) := Decimal.uint64_toInt64_toInt_of_le a2 hlt
    have hp2i : p2.toInt = if neg then -(a2.toNat : Int) else (a2.toNat : Int) := by
      dsimp only [p2]; split
      · rw [Int64.toInt_neg, ha2i]; exact bmod64_eq (by omega) (by omega)
      · exact ha2i
    .mkSmall u.1 p2 e2 u.2
      ⟨Int64.le_iff_toInt_le.mp hok.2.2.1, Int64.le_iff_toInt_le.mp hok.2.2.2.1,
       Int32.le_iff_toInt_le.mp hok.2.2.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2.2.2⟩
      (fun h0 => by
        have hne : a2.toNat ≠ 0 := by
          have := hok.1; simp only [bne_iff_ne, ne_eq] at this
          intro hz; exact this (UInt64.toNat_inj.mp (by simpa using hz))
        have hp2z : p2.toInt = 0 := by rw [h0]; rfl
        split at hp2i <;> omega)
      (fun _ => by
        have hmod : a2.toNat % 10 ≠ 0 := by
          have := hok.2.1; simp only [bne_iff_ne, ne_eq] at this
          intro hz; exact this (UInt64.toNat_inj.mp (by change a2.toNat % 10 = 0; exact hz))
        rw [hp2i]; split <;> omega)
  else
    ofDecimal (Decimal.normalize (mq.toInt * uq.smallInt.toInt) eq.toInt) u

private theorem convertSmallInt_spec (uq : QUnit') (mq : Int64) (eq : Int32) (u : QUnit k)
    (hs : u.1.pow10 = 0 ∧ uq.smallInt ≠ Decimal.i64Zero)
    (hfit : smallNegMulLim64 ≤ mq ∧ mq ≤ smallMulLim64)
    (he0b : -(1000000000 : Int) ≤ eq.toInt ∧ eq.toInt ≤ 1000000000) :
    (convertSmallInt (κ := κ) uq mq eq u hs hfit).value = (mq.toInt : Rat) * (10 : Rat) ^ eq.toInt * uq.factor ∧
    (convertSmallInt (κ := κ) uq mq eq u hs hfit).unit = u.1 := by
  have hfu : u.1.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hs.1
  have ⟨hfuq, hlo, hhi⟩ := uq.smallInt_spec hs.2
  have hprod := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2⟩ ⟨by omega, hhi⟩
  have hp0 : (mq * uq.smallInt).toInt = mq.toInt * uq.smallInt.toInt := by
    rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
  unfold convertSmallInt
  dsimp only
  let p0 := mq * uq.smallInt
  let neg : Bool := p0 < Decimal.i64Zero
  let a0 : UInt64 := if neg then (-p0).toUInt64 else p0.toUInt64
  let d100 : Bool := a0 % 100 == 0
  let a1 : UInt64 := if d100 then a0 / 100 else a0
  let e1 : Int32 := if d100 then eq + Decimal.i32Two else eq
  let d10 : Bool := a1 % 10 == 0
  let a2 : UInt64 := if d10 then a1 / 10 else a1
  let e2 : Int32 := if d10 then e1 + Decimal.i32One else e1
  let p2 : Int64 := if neg then -(a2.toInt64) else a2.toInt64
  have hp0b : -(4000000000000000000 : Int) ≤ p0.toInt ∧ p0.toInt ≤ 4000000000000000000 := by
    dsimp only [p0]; rw [hp0]; exact hprod
  have ha0_eq : (if neg then -(a0.toNat : Int) else (a0.toNat : Int)) = p0.toInt ∧ a0.toNat ≤ 4000000000000000000 := by
    dsimp only [a0, neg]; split
    · rename_i hn
      have hlt0 : p0.toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
      have hnp : (-p0).toInt = -p0.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
      have := Decimal.int64_toUInt64_toNat_of_nonneg (-p0) (by omega); omega
    · rename_i hn
      have hge0 : 0 ≤ p0.toInt := by
        have : ¬(p0 < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
        have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
      have := Decimal.int64_toUInt64_toNat_of_nonneg p0 hge0; omega
  have ha1_val : (a1.toNat : Rat) * (10 : Rat) ^ e1.toInt = (a0.toNat : Rat) * (10 : Rat) ^ eq.toInt ∧
      a1.toNat ≤ a0.toNat ∧ -(1000000002 : Int) ≤ e1.toInt ∧ e1.toInt ≤ 1000000002 := by
    dsimp only [a1, e1]; split
    · rename_i hd100
      have hmod : a0.toNat % 100 = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hd100)
      have hmul : a0.toNat / 100 * 100 = a0.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have he1 : (eq + Decimal.i32Two).toInt = eq.toInt + 2 := by
        rw [Int32.toInt_add, Decimal.i32Two_eq]; change (eq.toInt + 2).bmod (2 ^ 32) = eq.toInt + 2
        exact bmod32_eq (by omega) (by omega)
      refine ⟨?_, Nat.div_le_self _ _, by omega, by omega⟩
      have hd : (a0 / 100).toNat = a0.toNat / 100 := rfl
      rw [hd, he1, ten_zpow_add]
      have h100 : (10 : Rat) ^ (2 : Int) = 100 := by decide
      rw [h100]
      have hcast : ((a0.toNat / 100 : Nat) : Rat) * 100 = (a0.toNat : Rat) := by exact_mod_cast hmul
      grind
    · exact ⟨rfl, Nat.le_refl _, by omega, by omega⟩
  have ha2_val : (a2.toNat : Rat) * (10 : Rat) ^ e2.toInt = (a1.toNat : Rat) * (10 : Rat) ^ e1.toInt ∧
      a2.toNat ≤ a1.toNat := by
    dsimp only [a2, e2]; split
    · rename_i hd10
      have hmod : a1.toNat % 10 = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hd10)
      have hmul : a1.toNat / 10 * 10 = a1.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      have he2 : (e1 + Decimal.i32One).toInt = e1.toInt + 1 := by
        rw [Int32.toInt_add, Decimal.i32One_eq]; change (e1.toInt + 1).bmod (2 ^ 32) = e1.toInt + 1
        exact bmod32_eq (by omega) (by omega)
      refine ⟨?_, Nat.div_le_self _ _⟩
      have hd : (a1 / 10).toNat = a1.toNat / 10 := rfl
      rw [hd, he2, ten_zpow_add, Rat.zpow_one]
      have hcast : ((a1.toNat / 10 : Nat) : Rat) * 10 = (a1.toNat : Rat) := by exact_mod_cast hmul
      grind
    · exact ⟨rfl, Nat.le_refl _⟩
  have hp2_val : (p2.toInt : Rat) * (10 : Rat) ^ e2.toInt = (p0.toInt : Rat) * (10 : Rat) ^ eq.toInt := by
    have hlt : a2.toNat < 2 ^ 63 := by omega
    have ha2i : a2.toInt64.toInt = (a2.toNat : Int) := Decimal.uint64_toInt64_toInt_of_le a2 hlt
    have hp2i : p2.toInt = if neg then -(a2.toNat : Int) else (a2.toNat : Int) := by
      dsimp only [p2]; split
      · rw [Int64.toInt_neg, ha2i]; exact bmod64_eq (by omega) (by omega)
      · exact ha2i
    rw [hp2i]; cases hneg : neg <;> simp only [hneg, Bool.false_eq_true, ↓reduceIte] at ha0_eq ⊢
    · rw [← ha0_eq.1]; push_cast; rw [ha2_val.1, ha1_val.1]
    · rw [← ha0_eq.1]; push_cast; rw [Rat.neg_mul, Rat.neg_mul, ha2_val.1, ha1_val.1]
  change (if hok : a2 != 0 ∧ a2 % 10 != 0 ∧ smallNegMLim64 ≤ p2 ∧ p2 ≤ smallMLim64 ∧ smallNegELim32 ≤ e2 ∧ e2 ≤ smallELim32 then
    (Quantity.mkSmall u.1 p2 e2 u.2 _ _ _ : Quantity k κ) else ofDecimal (Decimal.normalize (mq.toInt * uq.smallInt.toInt) eq.toInt) u).value = _ ∧ _
  split
  · refine ⟨?_, rfl⟩
    simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfu, Rat.mul_one, hfuq]
    change (p2.toInt : Rat) * (10 : Rat) ^ e2.toInt = (mq.toInt : Rat) * (10 : Rat) ^ eq.toInt * (uq.smallInt.toInt : Rat)
    rw [hp2_val, hp0]; push_cast; grind
  · refine ⟨?_, ofDecimal_unit ..⟩
    rw [value_ofDecimal, Decimal.val_normalize, hfu, Rat.mul_one]
    show ((mq.toInt * uq.smallInt.toInt : Int) : Rat) * (10 : Rat) ^ eq.toInt =
      (mq.toInt : Rat) * (10 : Rat) ^ eq.toInt * uq.factor
    rw [hfuq]; push_cast; grind

/-- **Exact conversion** into a unit of the dimension: `nonTerminating` when the amount there has no finite decimal. -/
@[no_expose] def convert (q : @& Quantity k κ) (u : @& QUnit k) : Outcome (Quantity k κ) :=
  match q with
  | .mkSmall uq mq eq _ hins hze hnt =>
    if hp : uq.pow10 ≠ notPow10 ∧ u.1.pow10 ≠ notPow10 then
      if hpEq : uq.pow10 = u.1.pow10 then
        .ok (.mkSmall u.1 mq eq u.2 hins hze hnt)
      else if hm0 : mq = Decimal.i64Zero then
        .ok (.mkSmall u.1 Decimal.i64Zero Decimal.i32Zero u.2 (by decide) (fun _ => rfl) (fun h => absurd rfl h))
      else
        let shift : Int32 := uq.pow10.toInt32 - u.1.pow10.toInt32
        let ne := eq + shift
        if hok : smallNegELim32 ≤ ne ∧ ne ≤ smallELim32 then
          .ok (.mkSmall u.1 mq ne u.2
            ⟨hins.1, hins.2.1, Int32.le_iff_toInt_le.mp hok.1, Int32.le_iff_toInt_le.mp hok.2⟩
            (fun h0 => absurd h0 hm0) hnt)
        else
          .ok (ofDecimal ((Decimal.small mq eq hins hze hnt).scalePow10 shift.toInt) u)
    else if hs : u.1.pow10 = 0 ∧ uq.smallInt ≠ Decimal.i64Zero then
      if hm0 : mq = Decimal.i64Zero then
        .ok (.mkSmall u.1 Decimal.i64Zero Decimal.i32Zero u.2 (by decide) (fun _ => rfl) (fun h => absurd rfl h))
      else if hfit : smallNegMulLim64 ≤ mq ∧ mq ≤ smallMulLim64 then
        .ok (convertSmallInt uq mq eq u hs hfit)
      else
        .ok (ofDecimal (Decimal.normalize (mq.toInt * uq.smallInt.toInt) eq.toInt) u)
    else if hsr : uq.pow10 = 0 ∧ u.1.factor.num = 5 ∧ u.1.factor.den ≤ 100000 ∧
        smallNegMulLim64 ≤ mq ∧ mq ≤ smallMulLim64 ∧ smallNegELim32 < eq then
      let f2d : Int64 := Int64.ofInt (2 * (u.1.factor.den : Int))
      let prod : Int64 := mq * f2d
      let ne : Int32 := eq - Decimal.i32One
      .ok (makeSmallFastK prod ne u)
    else if uq.factor = u.1.factor then
      .ok (.mkSmall u.1 mq eq u.2 hins hze hnt)
    else
      let r := q.value / u.1.factor
      if h : IsDecimal r then .ok (ofDecimal (Decimal.ofRatExact r h) u) else .error .nonTerminating
  | .mkBig uq mq eq _ hout hze hnt =>
    if uq.factor = u.1.factor then
      .ok (.mkBig u.1 mq eq u.2 hout hze hnt)
    else
      let r := q.value / u.1.factor
      if h : IsDecimal r then .ok (ofDecimal (Decimal.ofRatExact r h) u) else .error .nonTerminating

private theorem int8_toInt32_toInt (x : Int8) : x.toInt32.toInt = x.toInt := Int8.toInt_toInt32 x

theorem convert_value {q r : Quantity k κ} {u : QUnit k} (h : q.convert u = .ok r) : r.value = q.value ∧ r.unit = u.1 := by
  match q with
  | .mkSmall uq mq eq hdim hins hze hnt =>
    simp only [convert] at h
    split at h
    · rename_i hp
      have ⟨hfuq, hlo1, hhi1⟩ := uq.pow10_spec hp.1
      have ⟨hfu, hlo2, hhi2⟩ := u.1.pow10_spec hp.2
      split at h
      · rename_i hpEq; simp only [Except.ok.injEq] at h; subst h
        exact ⟨by simp only [value, unit, amount, hfuq, hfu, hpEq], rfl⟩
      · split at h
        · rename_i hm0; simp only [Except.ok.injEq] at h; subst h
          refine ⟨?_, rfl⟩
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hm0, Decimal.i64Zero_eq]; push_cast; grind
        · rename_i _ hm0
          have hsh : (uq.pow10.toInt32 - u.1.pow10.toInt32).toInt = uq.pow10.toInt - u.1.pow10.toInt := by
            rw [Int32.toInt_sub, int8_toInt32_toInt, int8_toInt32_toInt]
            exact bmod32_eq (by omega) (by omega)
          have hne : (eq + (uq.pow10.toInt32 - u.1.pow10.toInt32)).toInt = eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) := by
            rw [Int32.toInt_add, hsh]; unfold InSmall smallELim at hins
            exact bmod32_eq (by omega) (by omega)
          have hpow : (10 : Rat) ^ (uq.pow10.toInt - u.1.pow10.toInt) * (10 : Rat) ^ u.1.pow10.toInt = (10 : Rat) ^ uq.pow10.toInt := by
            rw [← ten_zpow_add]; congr 1; omega
          split at h
          · simp only [Except.ok.injEq] at h; subst h
            refine ⟨?_, rfl⟩
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hne, hfuq, hfu, ten_zpow_add]
            grind
          · simp only [Except.ok.injEq] at h; subst h
            refine ⟨?_, ofDecimal_unit ..⟩
            rw [value_ofDecimal, Decimal.val_scalePow10, hsh]
            simp only [value, unit, amount, hfuq, hfu]
            grind
    · split at h
      · rename_i _ hs
        have hfu : u.1.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hs.1
        have ⟨hfuq, hlo, hhi⟩ := uq.smallInt_spec hs.2
        split at h
        · rename_i hm0; simp only [Except.ok.injEq] at h; subst h
          refine ⟨?_, rfl⟩
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hm0, Decimal.i64Zero_eq]; push_cast; grind
        · split at h
          · rename_i _ hfit
            simp only [Except.ok.injEq] at h; subst h
            have hspec := convertSmallInt_spec (κ := κ) uq mq eq u hs hfit ⟨hins.2.2.1, hins.2.2.2⟩
            exact ⟨by simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp]; exact hspec.1, hspec.2⟩
          · simp only [Except.ok.injEq] at h; subst h
            refine ⟨?_, ofDecimal_unit ..⟩
            rw [value_ofDecimal, Decimal.val_normalize, hfu, Rat.mul_one]
            show ((mq.toInt * uq.smallInt.toInt : Int) : Rat) * (10 : Rat) ^ eq.toInt =
              (mq.toInt : Rat) * (10 : Rat) ^ eq.toInt * uq.factor
            rw [hfuq]; push_cast; grind
      · split at h
        · rename_i _ _ hsr
          simp only [Except.ok.injEq] at h; subst h
          have hfuq : uq.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hsr.1
          have hfd_pos : 0 < u.1.factor.den := u.1.factor.den_pos
          have hfd_le : u.1.factor.den ≤ 100000 := hsr.2.2.1
          have hmq1 : -(2000000000 : Int) ≤ mq.toInt := Int64.le_iff_toInt_le.mp hsr.2.2.2.1
          have hmq2 : mq.toInt ≤ 2000000000 := Int64.le_iff_toInt_le.mp hsr.2.2.2.2.1
          have hf2d : (Int64.ofInt (2 * (u.1.factor.den : Int))).toInt = 2 * (u.1.factor.den : Int) := by
            rw [Int64.toInt_ofInt]; exact bmod64_eq (by omega) (by omega)
          have hprod_b := Decimal.mul_bound_2e9 ⟨hmq1, hmq2⟩
            (show -(2000000000 : Int) ≤ 2 * (u.1.factor.den : Int) ∧ 2 * (u.1.factor.den : Int) ≤ 2000000000 by omega)
          have hprod : (mq * Int64.ofInt (2 * (u.1.factor.den : Int))).toInt = mq.toInt * (2 * (u.1.factor.den : Int)) := by
            rw [Int64.toInt_mul, hf2d]; exact bmod64_eq (by omega) (by omega)
          have heq1 : -(1000000000 : Int) < eq.toInt := Int32.lt_iff_toInt_lt.mp hsr.2.2.2.2.2
          have heq2 : eq.toInt ≤ 1000000000 := hins.2.2.2
          have hne : (eq - Decimal.i32One).toInt = eq.toInt - 1 := by
            rw [Int32.toInt_sub, Decimal.i32One_eq]; change (eq.toInt - 1).bmod (2 ^ 32) = eq.toInt - 1
            exact bmod32_eq (by omega) (by omega)
          have hrat : u.1.factor = (5 : Rat) / (u.1.factor.den : Rat) := by
            have := rat_eq_num_div_den u.1.factor; rw [hsr.2.1] at this; exact this
          have hden_ne : (u.1.factor.den : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hfd_pos)
          refine ⟨?_, by rw [makeSmallFastK_unit]⟩
          rw [makeSmallFastK_value, hprod, hne]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfuq, Rat.mul_one]
          rw [hrat, show eq.toInt - 1 = eq.toInt + (-1 : Int) by omega, ten_zpow_add, Rat.zpow_neg, Rat.zpow_one]
          push_cast; grind
        · split at h
          · rename_i _ _ _ hEq; simp only [Except.ok.injEq] at h; subst h
            exact ⟨by simp only [value, unit, amount, hEq], rfl⟩
          · split at h
            · simp only [Except.ok.injEq] at h; subst h
              have hpos := Rat.ne_of_gt u.1.pos
              exact ⟨by rw [value_ofDecimal, Decimal.val_ofRatExact]; grind, ofDecimal_unit ..⟩
            · simp at h
  | .mkBig uq mq eq hdim hout hze hnt =>
    simp only [convert] at h
    split at h
    · rename_i hEq; simp only [Except.ok.injEq] at h; subst h
      exact ⟨by simp only [value, unit, amount, hEq], rfl⟩
    · split at h
      · simp only [Except.ok.injEq] at h; subst h
        have hpos := Rat.ne_of_gt u.1.pos
        exact ⟨by rw [value_ofDecimal, Decimal.val_ofRatExact]; grind, ofDecimal_unit ..⟩
      · simp at h

/-- A conversion keeps the kind. -/
theorem convert_kind {q r : Quantity k κ} {u : QUnit k} (_h : q.convert u = .ok r) : r.kind = q.kind := by
  rfl

/-- Direct zero-intermediate-allocation affine conversion for `Point.convert`:
when `off` and `origP` are `.mkSmall` in `pow10 = 0`, `uS` has `factor = 5 / d` (`d ≤ 100000`),
and `origS` is `.mkSmall` with `origS.unit = uS.1`, computes `(off + origP).convert uS - origS`
in `Int64` registers and allocates a single `.mkSmall` result. -/
@[no_expose] def affineConvertSmall5? (off origP origS : @& Quantity k) (uS : @& QUnit k)
    (_hsu : origS.unit = uS.1) : Option (Quantity k) :=
  match off, origP, origS with
  | .mkSmall u1 m1 e1 _ _ _ _, .mkSmall u2 m2 e2 _ _ _ _, .mkSmall _u3 m3 e3 _ _ _ _ =>
    if u1.pow10 == 0 && u2.pow10 == 0 && uS.1.factor.num == 5 && uS.1.factor.den ≤ 100000 &&
        (-100000000 : Int64) ≤ m1 && m1 ≤ (100000000 : Int64) &&
        (-100000000 : Int64) ≤ m2 && m2 ≤ (100000000 : Int64) &&
        (-100000000 : Int64) ≤ m3 && m3 ≤ (100000000 : Int64) &&
        (-999999900 : Int32) ≤ e1 && e1 ≤ (999999900 : Int32) &&
        (-999999900 : Int32) ≤ e2 && e2 ≤ (999999900 : Int32) &&
        (-999999900 : Int32) ≤ e3 && e3 ≤ (999999900 : Int32) then
      let d12 : Int32 := e1 - e2
      if (-6 : Int32) ≤ d12 && d12 ≤ (6 : Int32) then
        let (absM, absE) : Int64 × Int32 :=
          if d12 ≥ Decimal.i32Zero then
            (m1 * Decimal.pow10_64_i32 d12 + m2, e2)
          else
            (m1 + m2 * Decimal.pow10_64_i32 (-d12), e1)
        if (-1000000000 : Int64) ≤ absM && absM ≤ (1000000000 : Int64) then
          let absSM : Int64 := absM * Int64.ofInt (2 * (uS.1.factor.den : Int))
          let absSE : Int32 := absE - Decimal.i32One
          let dS : Int32 := absSE - e3
          if (-6 : Int32) ≤ dS && dS ≤ (2 : Int32) then
            let (resM, resE) : Int64 × Int32 :=
              if dS ≥ Decimal.i32Zero then
                (absSM * Decimal.pow10_64_i32 dS - m3, e3)
              else
                (absSM - m3 * Decimal.pow10_64_i32 (-dS), absSE)
            some (makeSmallFastK resM resE uS)
          else none
        else none
      else none
    else none
  | _, _, _ => none

theorem affineConvertSmall5?_value {off origP origS r : Quantity k} {uS : QUnit k}
    {hsu : origS.unit = uS.1} (h : affineConvertSmall5? off origP origS uS hsu = some r) :
    r.value + origS.value = off.value + origP.value := by
  match off, origP, origS with
  | .mkSmall u1 m1 e1 _ _ _ _, .mkSmall u2 m2 e2 _ _ _ _, .mkSmall u3 m3 e3 _ _ _ _ =>
    simp only [affineConvertSmall5?] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu1, hu2⟩, hnum⟩, hden⟩, hm1l⟩, hm1h⟩, hm2l⟩, hm2h⟩, hm3l⟩, hm3h⟩,
        he1l⟩, he1h⟩, he2l⟩, he2h⟩, he3l⟩, he3h⟩
      have hfu1 : u1.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hu1
      have hfu2 : u2.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hu2
      have hfd_pos : 0 < uS.1.factor.den := uS.1.factor.den_pos
      have hrat : uS.1.factor = (5 : Rat) / (uS.1.factor.den : Rat) := by
        have := rat_eq_num_div_den uS.1.factor; rw [hnum] at this; exact this
      have hden_ne : (uS.1.factor.den : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hfd_pos)
      have hm1_b : -(100000000 : Int) ≤ m1.toInt ∧ m1.toInt ≤ 100000000 :=
        ⟨Int64.le_iff_toInt_le.mp hm1l, Int64.le_iff_toInt_le.mp hm1h⟩
      have hm2_b : -(100000000 : Int) ≤ m2.toInt ∧ m2.toInt ≤ 100000000 :=
        ⟨Int64.le_iff_toInt_le.mp hm2l, Int64.le_iff_toInt_le.mp hm2h⟩
      have hm3_b : -(100000000 : Int) ≤ m3.toInt ∧ m3.toInt ≤ 100000000 :=
        ⟨Int64.le_iff_toInt_le.mp hm3l, Int64.le_iff_toInt_le.mp hm3h⟩
      have he1_b : -(999999900 : Int) ≤ e1.toInt ∧ e1.toInt ≤ 999999900 :=
        ⟨Int32.le_iff_toInt_le.mp he1l, Int32.le_iff_toInt_le.mp he1h⟩
      have he2_b : -(999999900 : Int) ≤ e2.toInt ∧ e2.toInt ≤ 999999900 :=
        ⟨Int32.le_iff_toInt_le.mp he2l, Int32.le_iff_toInt_le.mp he2h⟩
      have he3_b : -(999999900 : Int) ≤ e3.toInt ∧ e3.toInt ≤ 999999900 :=
        ⟨Int32.le_iff_toInt_le.mp he3l, Int32.le_iff_toInt_le.mp he3h⟩
      have hd12_eq : (e1 - e2).toInt = e1.toInt - e2.toInt := by
        rw [Int32.toInt_sub]; exact bmod32_eq (by omega) (by omega)
      split at h
      · rename_i hd12
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd12
        have hd12_b : -(6 : Int) ≤ (e1 - e2).toInt ∧ (e1 - e2).toInt ≤ 6 :=
          ⟨Int32.le_iff_toInt_le.mp hd12.1, Int32.le_iff_toInt_le.mp hd12.2⟩
        have habs_val :
            let p := if e1 - e2 ≥ Decimal.i32Zero then
              (m1 * Decimal.pow10_64_i32 (e1 - e2) + m2, e2)
            else
              (m1 + m2 * Decimal.pow10_64_i32 (-(e1 - e2)), e1)
            (p.1.toInt : Rat) * (10 : Rat) ^ p.2.toInt =
              (m1.toInt : Rat) * (10 : Rat) ^ e1.toInt + (m2.toInt : Rat) * (10 : Rat) ^ e2.toInt ∧
            -(999999900 : Int) ≤ p.2.toInt ∧ p.2.toInt ≤ 999999900 := by
          dsimp only
          split
          · rename_i hge
            have hge' : 0 ≤ (e1 - e2).toInt := by
              have := Int32.le_iff_toInt_le.mp hge; rwa [Decimal.i32Zero_eq] at this
            have hp := Decimal.pow10_64_i32_toInt (e1 - e2) hge' (by omega)
            have hpow_le : ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) ≤ 1000000 :=
              Int.ofNat_le.mpr (Nat.le_trans (m := 10 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)) (by decide))
            have hpow_ge : (0 : Int) ≤ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
            have hmul : (m1 * Decimal.pow10_64_i32 (e1 - e2)).toInt =
                m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_mul, hp]
              have h1 := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ m1.toInt ∧ m1.toInt ≤ 2000000000 by omega) (show -(2000000000 : Int) ≤ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) ∧ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) ≤ 2000000000 by omega)
              exact bmod64_eq (by omega) (by omega)
            have hadd : (m1 * Decimal.pow10_64_i32 (e1 - e2) + m2).toInt =
                m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) + m2.toInt := by
              rw [Int64.toInt_add, hmul]
              have h1 := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ m1.toInt ∧ m1.toInt ≤ 2000000000 by omega) (show -(2000000000 : Int) ≤ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) ∧ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) ≤ 2000000000 by omega)
              exact bmod64_eq (by omega) (by omega)
            refine ⟨?_, he2_b.1, he2_b.2⟩
            rw [hadd]; push_cast
            have hzp : (10 : Rat) ^ e1.toInt = (10 : Rat) ^ ((e1 - e2).toInt.toNat : Int) * (10 : Rat) ^ e2.toInt := by
              rw [← ten_zpow_add]; congr 1; omega
            rw [hzp, Rat.zpow_natCast]; grind
          · rename_i hlt
            have hlt' : (e1 - e2).toInt < 0 := by
              have hiff := Int32.le_iff_toInt_le (x := Decimal.i32Zero) (y := e1 - e2)
              rw [Decimal.i32Zero_eq] at hiff
              exact Int.not_le.mp (fun h => hlt (hiff.mpr h))
            have hneg : (-(e1 - e2)).toInt = -(e1 - e2).toInt := by
              rw [Int32.toInt_neg]; exact bmod32_eq (by omega) (by omega)
            have hp := Decimal.pow10_64_i32_toInt (-(e1 - e2)) (by omega) (by omega)
            have hpow_le : ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) ≤ 1000000 :=
              Int.ofNat_le.mpr (Nat.le_trans (m := 10 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)) (by decide))
            have hpow_ge : (0 : Int) ≤ ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
            have hmul : (m2 * Decimal.pow10_64_i32 (-(e1 - e2))).toInt =
                m2.toInt * ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_mul, hp]
              have h1 := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ m2.toInt ∧ m2.toInt ≤ 2000000000 by omega) (show -(2000000000 : Int) ≤ ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) ∧ ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) ≤ 2000000000 by omega)
              exact bmod64_eq (by omega) (by omega)
            have hadd : (m1 + m2 * Decimal.pow10_64_i32 (-(e1 - e2))).toInt =
                m1.toInt + m2.toInt * ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_add, hmul]
              have h1 := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ m2.toInt ∧ m2.toInt ≤ 2000000000 by omega) (show -(2000000000 : Int) ≤ ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) ∧ ((10 ^ (-(e1 - e2)).toInt.toNat : Nat) : Int) ≤ 2000000000 by omega)
              exact bmod64_eq (by omega) (by omega)
            refine ⟨?_, he1_b.1, he1_b.2⟩
            rw [hadd]; push_cast
            have hzp : (10 : Rat) ^ e2.toInt = (10 : Rat) ^ ((-(e1 - e2)).toInt.toNat : Int) * (10 : Rat) ^ e1.toInt := by
              rw [← ten_zpow_add]; congr 1; omega
            rw [hzp, Rat.zpow_natCast]; grind
        generalize (if e1 - e2 ≥ Decimal.i32Zero then
          (m1 * Decimal.pow10_64_i32 (e1 - e2) + m2, e2)
        else
          (m1 + m2 * Decimal.pow10_64_i32 (-(e1 - e2)), e1)) = absP at habs_val h
        rcases habs_val with ⟨habs_eq, habsE_l, habsE_h⟩
        split at h
        · rename_i habs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at habs
          have habsM_b : -(1000000000 : Int) ≤ absP.1.toInt ∧ absP.1.toInt ≤ 1000000000 :=
            ⟨Int64.le_iff_toInt_le.mp habs.1, Int64.le_iff_toInt_le.mp habs.2⟩
          have hf2d : (Int64.ofInt (2 * (uS.1.factor.den : Int))).toInt = 2 * (uS.1.factor.den : Int) := by
            rw [Int64.toInt_ofInt]; exact bmod64_eq (by omega) (by omega)
          have habsSM_b : -(200000000000000 : Int) ≤ absP.1.toInt * (2 * (uS.1.factor.den : Int)) ∧
              absP.1.toInt * (2 * (uS.1.factor.den : Int)) ≤ 200000000000000 := by
            have h1 := Int.mul_le_mul_of_nonneg_right habsM_b.2 (show (0 : Int) ≤ 2 * (uS.1.factor.den : Int) by omega)
            have h2 := Int.mul_le_mul_of_nonneg_right habsM_b.1 (show (0 : Int) ≤ 2 * (uS.1.factor.den : Int) by omega)
            have h3 := Int.mul_le_mul_of_nonneg_left (show 2 * (uS.1.factor.den : Int) ≤ 200000 by omega) (show (0 : Int) ≤ 1000000000 by omega)
            omega
          have habsSM : (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int))).toInt =
              absP.1.toInt * (2 * (uS.1.factor.den : Int)) := by
            rw [Int64.toInt_mul, hf2d]; exact bmod64_eq (by omega) (by omega)
          have habsSE : (absP.2 - Decimal.i32One).toInt = absP.2.toInt - 1 := by
            rw [Int32.toInt_sub, Decimal.i32One_eq]; change (absP.2.toInt - 1).bmod (2 ^ 32) = absP.2.toInt - 1
            exact bmod32_eq (by omega) (by omega)
          have hdS_eq : (absP.2 - Decimal.i32One - e3).toInt = absP.2.toInt - 1 - e3.toInt := by
            rw [Int32.toInt_sub, habsSE]; exact bmod32_eq (by omega) (by omega)
          split at h
          · rename_i hdS
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hdS
            have hdS_b : -(6 : Int) ≤ (absP.2 - Decimal.i32One - e3).toInt ∧
                (absP.2 - Decimal.i32One - e3).toInt ≤ 2 :=
              ⟨Int32.le_iff_toInt_le.mp hdS.1, Int32.le_iff_toInt_le.mp hdS.2⟩
            simp only [Option.some.injEq] at h; subst h
            rw [makeSmallFastK_value]
            have hres_eq :
                let q := if absP.2 - Decimal.i32One - e3 ≥ Decimal.i32Zero then
                  (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) * Decimal.pow10_64_i32 (absP.2 - Decimal.i32One - e3) - m3, e3)
                else
                  (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) - m3 * Decimal.pow10_64_i32 (-(absP.2 - Decimal.i32One - e3)), absP.2 - Decimal.i32One)
                (q.1.toInt : Rat) * (10 : Rat) ^ q.2.toInt + (m3.toInt : Rat) * (10 : Rat) ^ e3.toInt =
                  (absP.1.toInt * (2 * (uS.1.factor.den : Int)) : Rat) * (10 : Rat) ^ (absP.2.toInt - 1) := by
              dsimp only
              split
              · rename_i hge
                have hge' : 0 ≤ (absP.2 - Decimal.i32One - e3).toInt := by
                  have := Int32.le_iff_toInt_le.mp hge; rwa [Decimal.i32Zero_eq] at this
                have hp := Decimal.pow10_64_i32_toInt (absP.2 - Decimal.i32One - e3) hge' (by omega)
                have hpow_le : ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) ≤ 100 :=
                  Int.ofNat_le.mpr (Nat.le_trans (m := 10 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)) (by decide))
                have hpow_ge : (0 : Int) ≤ ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
                have hmul_b : -(20000000000000000 : Int) ≤
                    (absP.1.toInt * (2 * (uS.1.factor.den : Int))) * ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) ∧
                    (absP.1.toInt * (2 * (uS.1.factor.den : Int))) * ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) ≤ 20000000000000000 := by
                  have h1 := Int.mul_le_mul_of_nonneg_right habsSM_b.2 (show (0 : Int) ≤ ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) by omega)
                  have h2 := Int.mul_le_mul_of_nonneg_right habsSM_b.1 (show (0 : Int) ≤ ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) by omega)
                  have h3 := Int.mul_le_mul_of_nonneg_left (show ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) ≤ 100 by omega) (show (0 : Int) ≤ 200000000000000 by omega)
                  omega
                have hmul : (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) * Decimal.pow10_64_i32 (absP.2 - Decimal.i32One - e3)).toInt =
                    (absP.1.toInt * (2 * (uS.1.factor.den : Int))) * ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) := by
                  rw [Int64.toInt_mul, habsSM, hp]; exact bmod64_eq (by omega) (by omega)
                have hsub : (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) * Decimal.pow10_64_i32 (absP.2 - Decimal.i32One - e3) - m3).toInt =
                    (absP.1.toInt * (2 * (uS.1.factor.den : Int))) * ((10 ^ (absP.2 - Decimal.i32One - e3).toInt.toNat : Nat) : Int) - m3.toInt := by
                  rw [Int64.toInt_sub, hmul]; exact bmod64_eq (by omega) (by omega)
                rw [hsub]; push_cast
                have hzp : (10 : Rat) ^ (absP.2.toInt - 1) =
                    (10 : Rat) ^ ((absP.2 - Decimal.i32One - e3).toInt.toNat : Int) * (10 : Rat) ^ e3.toInt := by
                  rw [← ten_zpow_add]; congr 1; omega
                rw [hzp, Rat.zpow_natCast]; grind
              · rename_i hlt
                have hlt' : (absP.2 - Decimal.i32One - e3).toInt < 0 := by
                  have hiff := Int32.le_iff_toInt_le (x := Decimal.i32Zero) (y := absP.2 - Decimal.i32One - e3)
                  rw [Decimal.i32Zero_eq] at hiff
                  exact Int.not_le.mp (fun h => hlt (hiff.mpr h))
                have hneg : (-(absP.2 - Decimal.i32One - e3)).toInt = -(absP.2 - Decimal.i32One - e3).toInt := by
                  rw [Int32.toInt_neg]; exact bmod32_eq (by omega) (by omega)
                have hp := Decimal.pow10_64_i32_toInt (-(absP.2 - Decimal.i32One - e3)) (by omega) (by omega)
                have hpow_le : ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) ≤ 1000000 :=
                  Int.ofNat_le.mpr (Nat.le_trans (m := 10 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)) (by decide))
                have hpow_ge : (0 : Int) ≤ ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
                have hmul : (m3 * Decimal.pow10_64_i32 (-(absP.2 - Decimal.i32One - e3))).toInt =
                    m3.toInt * ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) := by
                  rw [Int64.toInt_mul, hp]
                  have h1 := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ m3.toInt ∧ m3.toInt ≤ 2000000000 by omega) (show -(2000000000 : Int) ≤ ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) ∧ ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) ≤ 2000000000 by omega)
                  exact bmod64_eq (by omega) (by omega)
                have hsub : (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) - m3 * Decimal.pow10_64_i32 (-(absP.2 - Decimal.i32One - e3))).toInt =
                    absP.1.toInt * (2 * (uS.1.factor.den : Int)) - m3.toInt * ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) := by
                  rw [Int64.toInt_sub, habsSM, hmul]
                  have h1 := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ m3.toInt ∧ m3.toInt ≤ 2000000000 by omega) (show -(2000000000 : Int) ≤ ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) ∧ ((10 ^ (-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Nat) : Int) ≤ 2000000000 by omega)
                  exact bmod64_eq (by omega) (by omega)
                rw [hsub, habsSE]; push_cast
                have hzp : (10 : Rat) ^ e3.toInt =
                    (10 : Rat) ^ ((-(absP.2 - Decimal.i32One - e3)).toInt.toNat : Int) * (10 : Rat) ^ (absP.2.toInt - 1) := by
                  rw [← ten_zpow_add]; congr 1; omega
                rw [hzp, Rat.zpow_natCast]; grind
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfu1, hfu2, Rat.mul_one] at hsu ⊢
            rw [hsu]
            have hfactor_dist :
                ((if absP.2 - Decimal.i32One - e3 ≥ Decimal.i32Zero then
                    (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) * Decimal.pow10_64_i32 (absP.2 - Decimal.i32One - e3) - m3, e3)
                  else
                    (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) - m3 * Decimal.pow10_64_i32 (-(absP.2 - Decimal.i32One - e3)), absP.2 - Decimal.i32One)).1.toInt : Rat) *
                  (10 : Rat) ^ (if absP.2 - Decimal.i32One - e3 ≥ Decimal.i32Zero then
                    (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) * Decimal.pow10_64_i32 (absP.2 - Decimal.i32One - e3) - m3, e3)
                  else
                    (absP.1 * Int64.ofInt (2 * (uS.1.factor.den : Int)) - m3 * Decimal.pow10_64_i32 (-(absP.2 - Decimal.i32One - e3)), absP.2 - Decimal.i32One)).2.toInt * uS.1.factor +
                (m3.toInt : Rat) * (10 : Rat) ^ e3.toInt * uS.1.factor =
                ((absP.1.toInt * (2 * (uS.1.factor.den : Int)) : Rat) * (10 : Rat) ^ (absP.2.toInt - 1)) * uS.1.factor := by
              rw [← Rat.add_mul, hres_eq]
            rw [hfactor_dist, ← habs_eq, show absP.2.toInt - 1 = absP.2.toInt + (-1 : Int) by omega,
              ten_zpow_add, Rat.zpow_neg, Rat.zpow_one]
            have hcancel : (2 * ((uS.1.factor.den : Int) : Rat) * (10 : Rat)⁻¹) * uS.1.factor = 1 := by
              have h2 : (2 * (uS.1.factor.den : Rat) * (10 : Rat)⁻¹) * ((5 : Rat) / (uS.1.factor.den : Rat)) = 1 := by grind
              push_cast
              exact (congrArg (fun x => 2 * (uS.1.factor.den : Rat) * (10 : Rat)⁻¹ * x) hrat).trans h2
            grind
          · cases h
        · cases h
      · cases h
    · cases h
  | .mkBig .., _, _ => simp [affineConvertSmall5?] at h
  | .mkSmall .., .mkBig .., _ => simp [affineConvertSmall5?] at h
  | .mkSmall .., .mkSmall .., .mkBig .. => simp [affineConvertSmall5?] at h

/-- `nonTerminating` is honest: no amount in the unit has the quantity's value. -/
theorem convert_nonTerminating {q : Quantity k κ} {u : QUnit k} (h : q.convert u = .error .nonTerminating) :
    ∀ d : Decimal, (make d u).value ≠ q.value := by
  match q with
  | .mkSmall uq mq eq hdim hins hze hnt =>
    simp only [convert] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h <;> simp at h
    · split at h
      · split at h
        · simp at h
        · split at h <;> simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i hn; intro d hd; apply hn
              have := Rat.ne_of_gt u.1.pos
              have : (Quantity.mkSmall uq mq eq hdim hins hze hnt : Quantity k κ).value / u.1.factor = d.val := by
                rw [← hd]; simp only [value_make]; grind
              rw [this]; exact d.isDecimal
  | .mkBig uq mq eq hdim hout hze hnt =>
    simp only [convert] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i hn; intro d hd; apply hn
        have := Rat.ne_of_gt u.1.pos
        have : (Quantity.mkBig uq mq eq hdim hout hze hnt : Quantity k κ).value / u.1.factor = d.val := by
          rw [← hd]; simp only [value_make]; grind
        rw [this]; exact d.isDecimal

/-- **The most decimals a rounding takes**: `10^6`, as many digits as an exact result may have. A scale is a plain
number, so past it a short call would build a number of millions of digits (`convertRounded` to
`10^11` decimals panicked); the rounding is refused (`outOfRange`). -/
def maxScale : Nat := 1000000

private def i64One : Int64 := 1
private def i64Two : Int64 := 2
private def i32Neg18 : Int32 := -18
private def i32MinE : Int32 := -500000000
private def i32MaxE : Int32 := 500000000
private theorem i64One_eq : i64One.toInt = 1 := by decide
private theorem i64Two_eq : i64Two.toInt = 2 := by decide
private theorem i32Neg18_eq : i32Neg18.toInt = -18 := by decide
private theorem i32MinE_eq : i32MinE.toInt = -500000000 := by decide
private theorem i32MaxE_eq : i32MaxE.toInt = 500000000 := by decide

private def roundInt64Div (m p : Int64) (mode : RoundingMode) : Int64 :=
  let q := m / p
  let r := m % p
  let f : Int64 := if r < Decimal.i64Zero then q - i64One else q
  let rem : Int64 := if r < Decimal.i64Zero then r + p else r
  match mode with
  | .floor => f
  | .ceil => if rem == Decimal.i64Zero then f else f + i64One
  | .toZero | .unnecessary => if m ≥ Decimal.i64Zero then f else if rem == Decimal.i64Zero then f else f + i64One
  | .fromZero => if m ≥ Decimal.i64Zero then (if rem == Decimal.i64Zero then f else f + i64One) else f
  | _ =>
    let twice : Int64 := rem + rem
    if twice < p then f
    else if p < twice then f + i64One
    else
      match mode with
      | .halfCeil => f + i64One
      | .halfFloor => f
      | .halfToZero => if m ≥ Decimal.i64Zero then f else f + i64One
      | .halfFromZero => if m ≥ Decimal.i64Zero then f + i64One else f
      | .halfEven => if (f % i64Two) == Decimal.i64Zero then f else f + i64One
      | _ => if (f % i64Two) == Decimal.i64Zero then f + i64One else f

private theorem rat_floor_eq_of_bounds {x : Rat} {f : Int} (h1 : (f : Rat) ≤ x) (h2 : x < (f : Rat) + 1) :
    x.floor = f := by
  have ⟨fb1, fb2⟩ := floor_bounds x
  have hi1 : x.floor < f + 1 := by exact_mod_cast (show (x.floor : Rat) < ((f + 1 : Int) : Rat) by push_cast; grind)
  have hi2 : f < x.floor + 1 := by exact_mod_cast (show (f : Rat) < ((x.floor + 1 : Int) : Rat) by push_cast; grind)
  omega

private theorem rat_ceil_eq_of_bounds {x : Rat} {c : Int} (h1 : (c : Rat) - 1 < x) (h2 : x ≤ (c : Rat)) :
    x.ceil = c := by
  have ⟨cb1, cb2⟩ := ceil_bounds x
  have hi1 : c - 1 < x.ceil := by exact_mod_cast (show ((c - 1 : Int) : Rat) < (x.ceil : Rat) by push_cast; grind)
  have hi2 : x.ceil - 1 < c := by exact_mod_cast (show ((x.ceil - 1 : Int) : Rat) < (c : Rat) by push_cast; grind)
  omega

private theorem int_tdiv_bounds_nonneg (m p : Int) (hp : 0 < p) (hm0 : 0 ≤ m) (hm2 : m ≤ 4000000000000000000) :
    0 ≤ m.tdiv p ∧ m.tdiv p ≤ 4000000000000000000 ∧ 0 ≤ m.tmod p ∧ m.tmod p < p := by
  have hmul : p * m.tdiv p + m.tmod p = m := Int.mul_tdiv_add_tmod m p
  have hr1 : 0 ≤ m.tmod p := Int.tmod_nonneg p hm0
  have hr2 : m.tmod p < p := Int.tmod_lt_of_pos m hp
  have hq1 : 0 ≤ m.tdiv p := Int.tdiv_nonneg hm0 (by omega)
  have hq2 : m.tdiv p ≤ m := by
    have : 1 * m.tdiv p ≤ p * m.tdiv p := Int.mul_le_mul_of_nonneg_right (by omega) hq1
    omega
  omega

private theorem int_tdiv_bounds (m p : Int) (hp : 0 < p) (hm1 : -4000000000000000000 ≤ m) (hm2 : m ≤ 4000000000000000000) :
    -4000000000000000000 ≤ m.tdiv p ∧ m.tdiv p ≤ 4000000000000000000 ∧ -p < m.tmod p ∧ m.tmod p < p := by
  by_cases h0 : 0 ≤ m
  · have := int_tdiv_bounds_nonneg m p hp h0 hm2; omega
  · have hpos : 0 ≤ -m := by omega
    have hb := int_tdiv_bounds_nonneg (-m) p hp hpos (by omega)
    rw [Int.neg_tdiv, Int.neg_tmod] at hb; omega

private theorem int_tmod_two_eq_zero_iff (n : Int) : n.tmod 2 = 0 ↔ n % 2 = 0 := by
  by_cases h : 0 ≤ n
  · rw [Int.tmod_eq_emod_of_nonneg h]
  · have hpos : 0 ≤ -n := by omega
    have := Int.tmod_eq_emod_of_nonneg hpos (b := 2)
    rw [Int.neg_tmod] at this
    omega

private theorem roundInt64Div_half_eq (m p f rem : Int64) (mode : RoundingMode)
    (hf1 : (f + (1 : Int64)).toInt = f.toInt + 1)
    (htwice : (rem + rem).toInt = rem.toInt + rem.toInt)
    (hm0_iff : (0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat) ↔ 0 ≤ m.toInt)
    (hpar_iff : f % (2 : Int64) = 0 ↔ f.toInt % 2 = 0)
    (hlt_half : (rem.toInt : Rat) / (p.toInt : Rat) < 1 / 2 ↔ rem.toInt + rem.toInt < p.toInt)
    (hgt_half : (1 / 2 : Rat) < (rem.toInt : Rat) / (p.toInt : Rat) ↔ p.toInt < rem.toInt + rem.toInt) :
    (let twice : Int64 := rem + rem
     if twice < p then f
     else if p < twice then f + (1 : Int64)
     else
       match mode with
       | .halfCeil => f + (1 : Int64)
       | .halfFloor => f
       | .halfToZero => if m ≥ Decimal.i64Zero then f else f + (1 : Int64)
       | .halfFromZero => if m ≥ Decimal.i64Zero then f + (1 : Int64) else f
       | .halfEven => if (f % (2 : Int64)) == Decimal.i64Zero then f else f + (1 : Int64)
       | _ => if (f % (2 : Int64)) == Decimal.i64Zero then f + (1 : Int64) else f).toInt =
    (let d := (rem.toInt : Rat) / (p.toInt : Rat)
     if d < 1 / 2 then f.toInt
     else if 1 / 2 < d then f.toInt + 1
     else
       match mode with
       | .halfCeil => f.toInt + 1
       | .halfFloor => f.toInt
       | .halfToZero => if 0 ≤ (m.toInt : Rat) / (p.toInt : Rat) then f.toInt else f.toInt + 1
       | .halfFromZero => if 0 ≤ (m.toInt : Rat) / (p.toInt : Rat) then f.toInt + 1 else f.toInt
       | .halfEven => if f.toInt % 2 = 0 then f.toInt else f.toInt + 1
       | _ => if f.toInt % 2 = 0 then f.toInt + 1 else f.toInt) := by
  dsimp only
  by_cases h1 : rem.toInt + rem.toInt < p.toInt
  · have ha : rem + rem < p := Int64.lt_iff_toInt_lt.mpr (by rw [htwice]; exact h1)
    have hb : (rem.toInt : Rat) / (p.toInt : Rat) < 1 / 2 := hlt_half.mpr h1
    simp [ha, hb]
  · have ha : ¬ (rem + rem < p) := fun h => h1 (by have := Int64.lt_iff_toInt_lt.mp h; omega)
    have hb : ¬ ((rem.toInt : Rat) / (p.toInt : Rat) < 1 / 2) := fun h => h1 (hlt_half.mp h)
    simp only [ha, hb, ↓reduceIte]
    by_cases h2 : p.toInt < rem.toInt + rem.toInt
    · have ha2 : p < rem + rem := Int64.lt_iff_toInt_lt.mpr (by rw [htwice]; exact h2)
      have hb2 : (1 / 2 : Rat) < (rem.toInt : Rat) / (p.toInt : Rat) := hgt_half.mpr h2
      simp [ha2, hb2, hf1]
    · have ha2 : ¬ (p < rem + rem) := fun h => h2 (by have := Int64.lt_iff_toInt_lt.mp h; omega)
      have hb2 : ¬ ((1 / 2 : Rat) < (rem.toInt : Rat) / (p.toInt : Rat)) := fun h => h2 (hgt_half.mp h)
      simp only [ha2, hb2, ↓reduceIte]
      by_cases hm0 : 0 ≤ m.toInt <;> by_cases hp2 : f.toInt % 2 = 0
      · have hm0r : (0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat) := hm0_iff.mpr hm0
        have hm0i : (0 : Int64) ≤ m := Int64.le_iff_toInt_le.mpr (by simpa using hm0)
        have hp2i : f % (2 : Int64) = 0 := hpar_iff.mpr hp2
        cases mode <;> simp [hm0r, hm0i, hp2, hp2i, hf1, Decimal.i64Zero]
      · have hm0r : (0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat) := hm0_iff.mpr hm0
        have hm0i : (0 : Int64) ≤ m := Int64.le_iff_toInt_le.mpr (by simpa using hm0)
        have hp2i : ¬ (f % (2 : Int64) = 0) := fun h => hp2 (hpar_iff.mp h)
        cases mode <;> simp [hm0r, hm0i, hp2, hp2i, hf1, Decimal.i64Zero]
      · have hm0r : ¬ ((0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat)) := fun h => hm0 (hm0_iff.mp h)
        have hm0i : ¬ ((0 : Int64) ≤ m) := fun h => hm0 (by have := Int64.le_iff_toInt_le.mp h; simpa using this)
        have hp2i : f % (2 : Int64) = 0 := hpar_iff.mpr hp2
        cases mode <;> simp [hm0r, hm0i, hp2, hp2i, hf1, Decimal.i64Zero]
      · have hm0r : ¬ ((0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat)) := fun h => hm0 (hm0_iff.mp h)
        have hm0i : ¬ ((0 : Int64) ≤ m) := fun h => hm0 (by have := Int64.le_iff_toInt_le.mp h; simpa using this)
        have hp2i : ¬ (f % (2 : Int64) = 0) := fun h => hp2 (hpar_iff.mp h)
        cases mode <;> simp [hm0r, hm0i, hp2, hp2i, hf1, Decimal.i64Zero]

private theorem roundInt64Div_eq_roundRat (m p : Int64) (mode : RoundingMode)
    (hm : -4000000000000000000 ≤ m.toInt ∧ m.toInt ≤ 4000000000000000000)
    (hp : 10 ≤ p.toInt ∧ p.toInt ≤ 1000000000000000000) :
    (roundInt64Div m p mode).toInt = roundRat ((m.toInt : Rat) / (p.toInt : Rat)) mode := by
  have hb := int_tdiv_bounds m.toInt p.toInt (by omega) hm.1 hm.2
  have hq : (m / p).toInt = m.toInt.tdiv p.toInt := by
    rw [Int64.toInt_div]; exact bmod64_eq (by omega) (by omega)
  have hr : (m % p).toInt = m.toInt.tmod p.toInt := Int64.toInt_mod m p
  have hmul : p.toInt * (m / p).toInt + (m % p).toInt = m.toInt := by
    rw [hq, hr]; exact Int.mul_tdiv_add_tmod m.toInt p.toInt
  let f : Int64 := if m % p < Decimal.i64Zero then (m / p) - (1 : Int64) else (m / p)
  let rem : Int64 := if m % p < Decimal.i64Zero then (m % p) + p else (m % p)
  have hf_eq : f.toInt = if (m % p).toInt < 0 then (m / p).toInt - 1 else (m / p).toInt := by
    dsimp only [f]; split
    · rename_i hlt
      have hlt' : (m % p).toInt < 0 := Int64.lt_iff_toInt_lt.mp hlt
      simp only [hlt', ↓reduceIte, Int64.toInt_sub]
      change ((m / p).toInt - 1).bmod (2 ^ 64) = _
      exact bmod64_eq (by omega) (by omega)
    · rename_i hge
      have hge' : ¬ ((m % p).toInt < 0) := fun h => hge (Int64.lt_iff_toInt_lt.mpr h)
      simp only [hge', ↓reduceIte]
  have hrem_eq : rem.toInt = if (m % p).toInt < 0 then (m % p).toInt + p.toInt else (m % p).toInt := by
    dsimp only [rem]; split
    · rename_i hlt
      have hlt' : (m % p).toInt < 0 := Int64.lt_iff_toInt_lt.mp hlt
      simp only [hlt', ↓reduceIte, Int64.toInt_add]
      exact bmod64_eq (by omega) (by omega)
    · rename_i hge
      have hge' : ¬ ((m % p).toInt < 0) := fun h => hge (Int64.lt_iff_toInt_lt.mpr h)
      simp only [hge', ↓reduceIte]
  have hf_bounds : -4000000000000000001 ≤ f.toInt ∧ f.toInt ≤ 4000000000000000000 := by omega
  have hrem_bounds : 0 ≤ rem.toInt ∧ rem.toInt < p.toInt := by omega
  have hdecomp : f.toInt * p.toInt + rem.toInt = m.toInt := by
    by_cases hlt : (m % p).toInt < 0
    · simp only [hlt, ↓reduceIte] at hf_eq hrem_eq; rw [hf_eq, hrem_eq]; grind
    · simp only [hlt, ↓reduceIte] at hf_eq hrem_eq; rw [hf_eq, hrem_eq]; grind
  have hp_pos : (0 : Rat) < (p.toInt : Rat) := by exact_mod_cast (show 0 < p.toInt by omega)
  have hp_ne : (p.toInt : Rat) ≠ 0 := Rat.ne_of_gt hp_pos
  have hx_eq : (m.toInt : Rat) / (p.toInt : Rat) = (f.toInt : Rat) + (rem.toInt : Rat) / (p.toInt : Rat) := by
    have hd : (f.toInt : Rat) * (p.toInt : Rat) + (rem.toInt : Rat) = (m.toInt : Rat) := by exact_mod_cast hdecomp
    grind
  have hrem_ge0 : (0 : Rat) ≤ (rem.toInt : Rat) / (p.toInt : Rat) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg (by exact_mod_cast hrem_bounds.1) (Rat.le_of_lt (Rat.inv_pos.2 hp_pos))
  have hrem_lt1 : (rem.toInt : Rat) / (p.toInt : Rat) < 1 := by
    have hlt : (rem.toInt : Rat) < (p.toInt : Rat) := by exact_mod_cast hrem_bounds.2
    rw [Rat.div_def]; have hinv := Rat.inv_pos.2 hp_pos
    have := Rat.mul_lt_mul_of_pos_right hlt hinv
    rw [Rat.mul_inv_cancel _ hp_ne] at this; exact this
  have hfloor : ((m.toInt : Rat) / (p.toInt : Rat)).floor = f.toInt :=
    rat_floor_eq_of_bounds (by rw [hx_eq]; grind) (by rw [hx_eq]; grind)
  have hceil : ((m.toInt : Rat) / (p.toInt : Rat)).ceil = if rem.toInt = 0 then f.toInt else f.toInt + 1 := by
    split
    · rename_i h0
      have h0' : (m.toInt : Rat) / (p.toInt : Rat) = (f.toInt : Rat) := by rw [hx_eq, h0]; grind
      rw [h0', Rat.ceil_intCast]
    · rename_i hne
      have hrpos : (0 : Rat) < (rem.toInt : Rat) / (p.toInt : Rat) := by
        rw [Rat.div_def]; exact Rat.mul_pos (by exact_mod_cast (show 0 < rem.toInt by omega)) (Rat.inv_pos.2 hp_pos)
      exact rat_ceil_eq_of_bounds (by rw [hx_eq]; push_cast; grind) (by rw [hx_eq]; push_cast; grind)
  have hf1 : (f + (1 : Int64)).toInt = f.toInt + 1 := by
    rw [Int64.toInt_add]; change (f.toInt + 1).bmod (2 ^ 64) = f.toInt + 1; exact bmod64_eq (by omega) (by omega)
  have htwice : (rem + rem).toInt = rem.toInt + rem.toInt := by
    rw [Int64.toInt_add]; exact bmod64_eq (by omega) (by omega)
  have hm0_iff : (0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat) ↔ 0 ≤ m.toInt := by
    constructor
    · intro h
      have := Rat.mul_nonneg h (Rat.le_of_lt hp_pos)
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hp_ne, Rat.mul_one] at this
      exact_mod_cast this
    · intro h
      rw [Rat.div_def]; exact Rat.mul_nonneg (by exact_mod_cast h) (Rat.le_of_lt (Rat.inv_pos.2 hp_pos))
  have hrem0_iff : rem = 0 ↔ rem.toInt = 0 := by
    constructor
    · intro h; rw [h]; decide
    · intro h; exact Int64.toInt_inj.mp (by rw [h]; decide)
  have hpar_iff : f % (2 : Int64) = 0 ↔ f.toInt % 2 = 0 := by
    have h2 : (2 : Int64).toInt = 2 := by decide
    have hm2 : (f % (2 : Int64)).toInt = f.toInt.tmod 2 := by rw [Int64.toInt_mod, h2]
    have hiff := int_tmod_two_eq_zero_iff f.toInt
    constructor
    · intro h; exact hiff.mp (by rw [← hm2, h]; decide)
    · intro h; exact Int64.toInt_inj.mp (by rw [hm2, hiff.mpr h]; decide)
  have hd_eq : (m.toInt : Rat) / (p.toInt : Rat) - (f.toInt : Rat) = (rem.toInt : Rat) / (p.toInt : Rat) := by
    rw [hx_eq]; grind
  have h2p_pos : (0 : Rat) < 2 * (p.toInt : Rat) := by grind
  have hlt_half : (rem.toInt : Rat) / (p.toInt : Rat) < 1 / 2 ↔ rem.toInt + rem.toInt < p.toInt := by
    constructor
    · intro h
      have h1 := Rat.mul_lt_mul_of_pos_right h h2p_pos
      have h2 : ((rem.toInt + rem.toInt : Int) : Rat) < (p.toInt : Rat) := by
        have : (rem.toInt : Rat) / (p.toInt : Rat) * (2 * (p.toInt : Rat)) = (rem.toInt : Rat) + (rem.toInt : Rat) := by grind
        have : (1 / 2 : Rat) * (2 * (p.toInt : Rat)) = (p.toInt : Rat) := by grind
        push_cast; grind
      exact_mod_cast h2
    · intro h
      have h2 : (rem.toInt : Rat) + (rem.toInt : Rat) < (p.toInt : Rat) := by exact_mod_cast h
      have hinv := Rat.inv_pos.2 h2p_pos
      have h3 := Rat.mul_lt_mul_of_pos_right h2 hinv
      have h2p_ne : (2 : Rat) * (p.toInt : Rat) ≠ 0 := Rat.ne_of_gt h2p_pos
      have : ((rem.toInt : Rat) + (rem.toInt : Rat)) * (2 * (p.toInt : Rat))⁻¹ = (rem.toInt : Rat) / (p.toInt : Rat) := by grind
      have : (p.toInt : Rat) * (2 * (p.toInt : Rat))⁻¹ = 1 / 2 := by grind
      grind
  have hgt_half : (1 / 2 : Rat) < (rem.toInt : Rat) / (p.toInt : Rat) ↔ p.toInt < rem.toInt + rem.toInt := by
    constructor
    · intro h
      have h1 := Rat.mul_lt_mul_of_pos_right h h2p_pos
      have h2 : (p.toInt : Rat) < ((rem.toInt + rem.toInt : Int) : Rat) := by
        have : (rem.toInt : Rat) / (p.toInt : Rat) * (2 * (p.toInt : Rat)) = (rem.toInt : Rat) + (rem.toInt : Rat) := by grind
        have : (1 / 2 : Rat) * (2 * (p.toInt : Rat)) = (p.toInt : Rat) := by grind
        push_cast; grind
      exact_mod_cast h2
    · intro h
      have h2 : (p.toInt : Rat) < (rem.toInt : Rat) + (rem.toInt : Rat) := by exact_mod_cast h
      have hinv := Rat.inv_pos.2 h2p_pos
      have h3 := Rat.mul_lt_mul_of_pos_right h2 hinv
      have h2p_ne : (2 : Rat) * (p.toInt : Rat) ≠ 0 := Rat.ne_of_gt h2p_pos
      have : ((rem.toInt : Rat) + (rem.toInt : Rat)) * (2 * (p.toInt : Rat))⁻¹ = (rem.toInt : Rat) / (p.toInt : Rat) := by grind
      have : (p.toInt : Rat) * (2 * (p.toInt : Rat))⁻¹ = 1 / 2 := by grind
      grind
  have hceil_i64 : (if rem == Decimal.i64Zero then f else f + (1 : Int64)).toInt =
      if rem.toInt = 0 then f.toInt else f.toInt + 1 := by
    by_cases h0 : rem.toInt = 0
    · simp [hrem0_iff.mpr h0, Decimal.i64Zero]
    · have h0' : ¬ (rem = 0) := fun h => h0 (hrem0_iff.mp h)
      simp [h0, h0', hf1, Decimal.i64Zero]
  unfold roundInt64Div roundRat
  cases mode
  · dsimp only; rw [hceil]; exact hceil_i64
  · exact hfloor.symm
  · dsimp only; rw [hfloor, hceil]
    by_cases hm0 : 0 ≤ m.toInt
    · have hm0i : Decimal.i64Zero ≤ m := Int64.le_iff_toInt_le.mpr (by rw [Decimal.i64Zero_eq]; exact hm0)
      simp only [hm0_iff.mpr hm0, hm0i, ↓reduceIte]; rfl
    · have hm0r : ¬ ((0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat)) := fun h => hm0 (hm0_iff.mp h)
      have hm0i : ¬ (Decimal.i64Zero ≤ m) := fun h => hm0 (by have := Int64.le_iff_toInt_le.mp h; rw [Decimal.i64Zero_eq] at this; exact this)
      simp only [hm0r, hm0i, ↓reduceIte]; exact hceil_i64
  · dsimp only; rw [hfloor, hceil]
    by_cases hm0 : 0 ≤ m.toInt
    · have hm0i : Decimal.i64Zero ≤ m := Int64.le_iff_toInt_le.mpr (by rw [Decimal.i64Zero_eq]; exact hm0)
      simp only [hm0_iff.mpr hm0, hm0i, ↓reduceIte]; exact hceil_i64
    · have hm0r : ¬ ((0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat)) := fun h => hm0 (hm0_iff.mp h)
      have hm0i : ¬ (Decimal.i64Zero ≤ m) := fun h => hm0 (by have := Int64.le_iff_toInt_le.mp h; rw [Decimal.i64Zero_eq] at this; exact this)
      simp only [hm0r, hm0i, ↓reduceIte]; rfl
  · dsimp only; rw [hfloor, hd_eq]; exact roundInt64Div_half_eq m p f rem .halfCeil hf1 htwice hm0_iff hpar_iff hlt_half hgt_half
  · dsimp only; rw [hfloor, hd_eq]; exact roundInt64Div_half_eq m p f rem .halfFloor hf1 htwice hm0_iff hpar_iff hlt_half hgt_half
  · dsimp only; rw [hfloor, hd_eq]; exact roundInt64Div_half_eq m p f rem .halfToZero hf1 htwice hm0_iff hpar_iff hlt_half hgt_half
  · dsimp only; rw [hfloor, hd_eq]; exact roundInt64Div_half_eq m p f rem .halfFromZero hf1 htwice hm0_iff hpar_iff hlt_half hgt_half
  · dsimp only; rw [hfloor, hd_eq]; exact roundInt64Div_half_eq m p f rem .halfEven hf1 htwice hm0_iff hpar_iff hlt_half hgt_half
  · dsimp only; rw [hfloor, hd_eq]; exact roundInt64Div_half_eq m p f rem .halfOdd hf1 htwice hm0_iff hpar_iff hlt_half hgt_half
  · dsimp only; rw [hfloor, hceil]
    by_cases hm0 : 0 ≤ m.toInt
    · have hm0i : Decimal.i64Zero ≤ m := Int64.le_iff_toInt_le.mpr (by rw [Decimal.i64Zero_eq]; exact hm0)
      simp only [hm0_iff.mpr hm0, hm0i, ↓reduceIte]; rfl
    · have hm0r : ¬ ((0 : Rat) ≤ (m.toInt : Rat) / (p.toInt : Rat)) := fun h => hm0 (hm0_iff.mp h)
      have hm0i : ¬ (Decimal.i64Zero ≤ m) := fun h => hm0 (by have := Int64.le_iff_toInt_le.mp h; rw [Decimal.i64Zero_eq] at this; exact this)
      simp only [hm0r, hm0i, ↓reduceIte]; exact hceil_i64

private theorem pow10U64Q_toInt64 (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 18) :
    ((pow10U64Q k).toInt64).toInt = (10 : Int) ^ k ∧
    10 ≤ ((pow10U64Q k).toInt64).toInt ∧ ((pow10U64Q k).toInt64).toInt ≤ 1000000000000000000 := by
  match k, hk1, hk2 with
  | 1, _, _ => decide
  | 2, _, _ => decide
  | 3, _, _ => decide
  | 4, _, _ => decide
  | 5, _, _ => decide
  | 6, _, _ => decide
  | 7, _, _ => decide
  | 8, _, _ => decide
  | 9, _, _ => decide
  | 10, _, _ => decide
  | 11, _, _ => decide
  | 12, _, _ => decide
  | 13, _, _ => decide
  | 14, _, _ => decide
  | 15, _, _ => decide
  | 16, _, _ => decide
  | 17, _, _ => decide
  | 18, _, _ => decide
  | 0, h, _ => omega
  | _ + 19, _, h => omega

/-- Converts into a unit, rounding the amount to `scale` decimals by `mode`, with no bound on `scale`: see
`convertRounded`. -/
@[no_expose] def convertRoundedWithin (q : Quantity k κ) (u : QUnit k) (scale : Nat) (mode : RoundingMode) : Quantity k κ :=
  match q with
  | .mkSmall uq mq eq _ _ _ _ =>
    if uq.pow10 ≠ notPow10 ∧ u.1.pow10 ≠ notPow10 ∧ scale ≤ 18 ∧
        (-4000000000000000000 : Int64) ≤ mq ∧ mq ≤ (4000000000000000000 : Int64) then
      let shift : Int := eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + (scale : Int)
      if -18 ≤ shift ∧ shift < 0 then
        let k' := (-shift).toNat
        let p : Int64 := (pow10U64Q k').toInt64
        let r : Int64 := roundInt64Div mq p mode
        makeSmallFastK r (Int32.ofInt (-(scale : Int))) u
      else
        (make (Decimal.make (roundRat (q.value / u.1.factor * (10 : Rat) ^ scale) mode) (-(scale : Int))) u).adopt
    else
      (make (Decimal.make (roundRat (q.value / u.1.factor * (10 : Rat) ^ scale) mode) (-(scale : Int))) u).adopt
  | .mkBig .. =>
    (make (Decimal.make (roundRat (q.value / u.1.factor * (10 : Rat) ^ scale) mode) (-(scale : Int))) u).adopt

private theorem convertRoundedWithin_value (q : Quantity k κ) (u : QUnit k) (scale : Nat) (mode : RoundingMode) :
    (q.convertRoundedWithin u scale mode).value =
      (roundRat (q.value / u.1.factor * (10 : Rat) ^ scale) mode : Rat) * (10 : Rat) ^ (-(scale : Int)) * u.1.factor := by
  match q with
  | .mkBig .. => simp [convertRoundedWithin, value_adopt, value_make, Decimal.val_make]
  | .mkSmall uq mq eq hdim hins hze hnt =>
    unfold convertRoundedWithin; dsimp only; split
    · rename_i h
      split
      · rename_i hs
        have ⟨hfuq, _, _⟩ := uq.pow10_spec h.1
        have ⟨hfu, _, _⟩ := u.1.pow10_spec h.2.1
        have hk1 : 1 ≤ (-(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale)).toNat := by omega
        have hk2 : (-(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale)).toNat ≤ 18 := by omega
        have ⟨hp_eq, hp_b1, hp_b2⟩ := pow10U64Q_toInt64 _ hk1 hk2
        have hm_b : -4000000000000000000 ≤ mq.toInt ∧ mq.toInt ≤ 4000000000000000000 :=
          ⟨Int64.le_iff_toInt_le.mp h.2.2.2.1, Int64.le_iff_toInt_le.mp h.2.2.2.2⟩
        have hrr := roundInt64Div_eq_roundRat mq _ mode hm_b ⟨hp_b1, hp_b2⟩
        have hsc : (Int32.ofInt (-(scale : Int))).toInt = -(scale : Int) := by
          have : scale ≤ 18 := h.2.2.1
          rw [Int32.toInt_ofInt]; exact bmod32_eq (by omega) (by omega)
        rw [makeSmallFastK_value, hrr, hsc, hp_eq]
        have hrat_eq : (mq.toInt : Rat) / (((10 : Int) ^ (-(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale)).toNat : Int) : Rat) =
            (Quantity.mkSmall uq mq eq hdim hins hze hnt : Quantity k κ).value / u.1.factor * (10 : Rat) ^ scale := by
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfuq, hfu]
          have h10k : (((10 : Int) ^ (-(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale)).toNat : Int) : Rat) =
              (10 : Rat) ^ ((-(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale)).toNat : Int) := by
            push_cast; rw [Rat.zpow_natCast]
          rw [h10k, show ((-(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale)).toNat : Int) =
            -(eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale) by omega]
          rw [Rat.div_def, ← Rat.zpow_neg, Int.neg_neg, Rat.div_def, ← Rat.zpow_neg, ← Rat.zpow_natCast]
          have hne : (10 : Rat) ^ u.1.pow10.toInt ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide : (0 : Rat) < 10))
          rw [show eq.toInt + (uq.pow10.toInt - u.1.pow10.toInt) + ↑scale =
            eq.toInt + uq.pow10.toInt + (-u.1.pow10.toInt) + ↑scale by omega]
          rw [ten_zpow_add, ten_zpow_add, ten_zpow_add]
          grind
        rw [hrat_eq]
      · simp [value_adopt, value_make, Decimal.val_make]
    · simp [value_adopt, value_make, Decimal.val_make]

/-- Converts into a unit, rounding the amount to `scale` decimals by `mode`: `outOfRange` past `maxScale`. -/
def convertRounded (q : Quantity k κ) (u : QUnit k) (scale : Nat) (mode : RoundingMode) : Outcome (Quantity k κ) :=
  if scale > maxScale then .error .outOfRange else
  if mode = .unnecessary ∧ (q.value / u.1.factor * (10 : Rat) ^ scale).den ≠ 1 then .error .inexact else
  .ok (q.convertRoundedWithin u scale mode)

/-- A rounded conversion is within one step (`10^-scale` of the unit) of the value. -/
theorem convertRounded_within (q : Quantity k κ) (u : QUnit k) (scale : Nat) (mode : RoundingMode) :
    (q.convertRoundedWithin u scale mode).value - q.value < u.1.factor / (10 : Rat) ^ scale ∧
    q.value - (q.convertRoundedWithin u scale mode).value < u.1.factor / (10 : Rat) ^ scale := by
  have hf := u.1.pos; have hp := ten_pow_pos scale
  have ⟨h1, h2⟩ := roundRat_within (q.value / u.1.factor * (10 : Rat) ^ scale) mode
  rw [convertRoundedWithin_value, Rat.zpow_neg, Rat.zpow_natCast]
  generalize roundRat (q.value / u.1.factor * (10 : Rat) ^ scale) mode = n at h1 h2 ⊢
  have hne := Rat.ne_of_gt hp; have hfne := Rat.ne_of_gt hf
  -- |n/10^s·f - v| < f/10^s  ⇔  |n - v/f·10^s| < 1
  have key : (n : Rat) * ((10 : Rat) ^ scale)⁻¹ * u.1.factor - q.value =
      ((n : Rat) - q.value / u.1.factor * (10 : Rat) ^ scale) * (u.1.factor / (10 : Rat) ^ scale) := by grind
  have key' : q.value - (n : Rat) * ((10 : Rat) ^ scale)⁻¹ * u.1.factor =
      (q.value / u.1.factor * (10 : Rat) ^ scale - (n : Rat)) * (u.1.factor / (10 : Rat) ^ scale) := by grind
  have hc : 0 < u.1.factor / (10 : Rat) ^ scale := by
    rw [Rat.div_def]; exact Rat.mul_pos hf (Rat.inv_pos.2 hp)
  rw [key, key']
  have a1 : (n : Rat) - q.value / u.1.factor * (10 : Rat) ^ scale < 1 := by grind
  have a2 : q.value / u.1.factor * (10 : Rat) ^ scale - (n : Rat) < 1 := by grind
  have b1 := Rat.mul_lt_mul_of_pos_right a1 hc
  have b2 := Rat.mul_lt_mul_of_pos_right a2 hc
  rw [Rat.one_mul] at b1 b2
  exact ⟨b1, b2⟩

/-- Unboxed `Int64` fast path for `Quantity.round` and `Quantity.convertRoundedTo` when `x` and `quantum` are
`.mkSmall` in the same decimal unit (`ux.pow10 = uq.pow10 ≠ notPow10`) and `quantum` is a power-of-10 step (`mq = 1`). -/
@[no_expose] def roundSmall? (x quantum : @& Quantity k κ) (mode : RoundingMode) : Option (Quantity k κ) :=
  match x, quantum with
  | .mkSmall ux mx ex _ _ _ _, .mkSmall uq mq eq hdq _ _ _ =>
    if mode != .unnecessary && ux.pow10 != notPow10 && ux.pow10 == uq.pow10 && mq == i64One then
      if smallNegMLim64 ≤ mx ∧ mx ≤ smallMLim64 ∧
          i32MinE ≤ ex ∧ ex ≤ i32MaxE ∧
          i32MinE ≤ eq ∧ eq ≤ i32MaxE then
        let shift : Int32 := ex - eq
        if i32Neg18 ≤ shift ∧ shift < Decimal.i32Zero then
          let k' : Nat := (-shift.toInt).toNat
          let p : Int64 := (pow10U64Q k').toInt64
          let r : Int64 := roundInt64Div mx p mode
          some (makeSmallFastK r eq ⟨uq, hdq⟩)
        else if Decimal.i32Zero ≤ shift then
          some x
        else none
      else none
    else none
  | _, _ => none

theorem roundSmall?_spec {x quantum r : Quantity k κ} {mode} (h : roundSmall? x quantum mode = some r) :
    0 < quantum.value ∧ r.value = roundRat (x.value / quantum.value) mode * quantum.value ∧
    mode ≠ .unnecessary := by
  match x, quantum with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uq mq eq hdq h2 hz2 hnt2 =>
    simp only [roundSmall?] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      obtain ⟨⟨⟨hmode, huxp⟩, hpEq⟩, hmq1⟩ := hcond
      have hmq_int : mq.toInt = 1 := by rw [hmq1]; exact i64One_eq
      have hqpos : (0 : Rat) < (Quantity.mkSmall uq mq eq hdq h2 hz2 hnt2 : Quantity k κ).value := by
        simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hmq_int]
        exact Rat.mul_pos (Rat.mul_pos (by decide) (Rat.zpow_pos (by decide : (0 : Rat) < 10))) uq.pos
      have huxf : ux.factor = uq.factor := by
        have ⟨h1f, _, _⟩ := ux.pow10_spec huxp
        have ⟨h2f, _, _⟩ := uq.pow10_spec (by rw [← hpEq]; exact huxp)
        rw [h1f, h2f, hpEq]
      split at h
      · rename_i hbnd
        have hmx1 : -(4000000000000000000 : Int) ≤ mx.toInt := Int64.le_iff_toInt_le.mp hbnd.1
        have hmx2 : mx.toInt ≤ 4000000000000000000 := Int64.le_iff_toInt_le.mp hbnd.2.1
        have hex1 : -(500000000 : Int) ≤ ex.toInt := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.1; rw [i32MinE_eq] at this; exact this
        have hex2 : ex.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.2.1; rw [i32MaxE_eq] at this; exact this
        have heq1 : -(500000000 : Int) ≤ eq.toInt := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.2.2.1; rw [i32MinE_eq] at this; exact this
        have heq2 : eq.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.2.2.2; rw [i32MaxE_eq] at this; exact this
        have hsh_eq : (ex - eq).toInt = ex.toInt - eq.toInt := by
          rw [Int32.toInt_sub]; exact bmod32_eq (by omega) (by omega)
        have hqne : uq.factor ≠ 0 := Rat.ne_of_gt uq.pos
        have h10eq_ne : (10 : Rat) ^ eq.toInt ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide : (0 : Rat) < 10))
        have hratio : (Quantity.mkSmall ux mx ex hdx h1 hz1 hnt1 : Quantity k κ).value /
            (Quantity.mkSmall uq mq eq hdq h2 hz2 hnt2 : Quantity k κ).value =
            (mx.toInt : Rat) * (10 : Rat) ^ (ex.toInt - eq.toInt) := by
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hmq_int, huxf]
          have h10sub : (10 : Rat) ^ ex.toInt = (10 : Rat) ^ (ex.toInt - eq.toInt) * (10 : Rat) ^ eq.toInt := by
            rw [← ten_zpow_add]; congr 1; omega
          rw [h10sub]; push_cast; grind
        split at h
        · rename_i hsh
          simp only [Option.some.injEq] at h; subst h
          have hsh1 : -(18 : Int) ≤ (ex - eq).toInt := by have := Int32.le_iff_toInt_le.mp hsh.1; rw [i32Neg18_eq] at this; exact this
          have hsh2 : (ex - eq).toInt < 0 := by have := Int32.lt_iff_toInt_lt.mp hsh.2; rw [Decimal.i32Zero_eq, Int32.toInt_zero] at this; exact this
          have hk1 : 1 ≤ (-(ex - eq).toInt).toNat := by omega
          have hk2 : (-(ex - eq).toInt).toNat ≤ 18 := by omega
          have ⟨hp_eq, hp_b1, hp_b2⟩ := pow10U64Q_toInt64 _ hk1 hk2
          have hrr := roundInt64Div_eq_roundRat mx _ mode ⟨hmx1, hmx2⟩ ⟨hp_b1, hp_b2⟩
          refine ⟨hqpos, ?_, hmode⟩
          rw [makeSmallFastK_value, hrr, hratio]
          have hdiv_eq : (mx.toInt : Rat) / (((pow10U64Q (-(ex - eq).toInt).toNat).toInt64).toInt : Rat) =
              (mx.toInt : Rat) * (10 : Rat) ^ (ex.toInt - eq.toInt) := by
            rw [hp_eq]
            have h10k : (((10 : Int) ^ (-(ex - eq).toInt).toNat : Int) : Rat) =
                (10 : Rat) ^ ((-(ex - eq).toInt).toNat : Int) := by push_cast; rw [Rat.zpow_natCast]
            rw [h10k, show ((-(ex - eq).toInt).toNat : Int) = -(ex.toInt - eq.toInt) by omega]
            rw [Rat.div_def, ← Rat.zpow_neg, Int.neg_neg]
          rw [hdiv_eq]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hmq_int]
          push_cast; grind
        · split at h
          · rename_i _ hge
            simp only [Option.some.injEq] at h; subst h
            have hge0 : 0 ≤ ex.toInt - eq.toInt := by
              have := Int32.le_iff_toInt_le.mp hge; rw [Decimal.i32Zero_eq, Int32.toInt_zero, hsh_eq] at this; exact this
            refine ⟨hqpos, ?_, hmode⟩
            rw [hratio]
            have hexact : (mx.toInt : Rat) * (10 : Rat) ^ (ex.toInt - eq.toInt) =
                ((mx.toInt * (10 : Int) ^ (ex.toInt - eq.toInt).toNat : Int) : Rat) := by
              push_cast; rw [← Rat.zpow_natCast, show ((ex.toInt - eq.toInt).toNat : Int) = ex.toInt - eq.toInt by omega]
            rw [hexact, roundRat_int, ← hexact, ← hratio]
            have hqne_v : (Quantity.mkSmall uq mq eq hdq h2 hz2 hnt2 : Quantity k κ).value ≠ 0 := Rat.ne_of_gt hqpos
            grind
          · cases h
      · cases h
    · cases h
  | .mkSmall .., .mkBig .. | .mkBig .., .mkSmall .. | .mkBig .., .mkBig .. => cases h

private def i32Pos9 : Int32 := 9
private theorem i32Pos9_eq : i32Pos9.toInt = 9 := by decide

/-- Unboxed `Int64` metadata extractor for `Quantity.allocate` when `x` and `quantum` are `.mkSmall` in matching
decimal units (`ux.pow10 = uq.pow10 ≠ notPow10`) with power-of-10 quantum (`mq = 1`) and `0 ≤ ex - eq ≤ 9`. -/
@[no_expose] def allocateSmallMeta? (x quantum : @& Quantity k κ) : Option (Int64 × Int32 × QUnit k) :=
  match x, quantum with
  | .mkSmall ux mx ex _ _ _ _, .mkSmall uq mq eq hdq _ _ _ =>
    if ux.pow10 != notPow10 && ux.pow10 == uq.pow10 && mq == i64One then
      if smallNegMLim64 ≤ mx ∧ mx ≤ smallMLim64 ∧
          i32MinE ≤ ex ∧ ex ≤ i32MaxE ∧
          i32MinE ≤ eq ∧ eq ≤ i32MaxE then
        let shift : Int32 := ex - eq
        if shift == Decimal.i32Zero then
          some (mx, eq, ⟨uq, hdq⟩)
        else if Decimal.i32Zero < shift ∧ shift ≤ i32Pos9 ∧
            (-200000000 : Int64) ≤ mx ∧ mx ≤ (200000000 : Int64) then
          let p : Int64 := (pow10U64Q shift.toInt.toNat).toInt64
          some (mx * p, eq, ⟨uq, hdq⟩)
        else none
      else none
    else none
  | _, _ => none

theorem allocateSmallMeta?_spec {x quantum : Quantity k κ} {t : Int64} {eq : Int32} {u : QUnit k}
    (h : allocateSmallMeta? x quantum = some (t, eq, u)) :
    0 < quantum.value ∧ x.value = (t.toInt : Rat) * quantum.value ∧
    quantum.value = (10 : Rat) ^ eq.toInt * u.1.factor ∧
    -4000000000000000000 ≤ t.toInt ∧ t.toInt ≤ 4000000000000000000 := by
  match x, quantum with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uq mq eq' hdq h2 hz2 hnt2 =>
    simp only [allocateSmallMeta?] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      obtain ⟨⟨huxp, hpEq⟩, hmq1⟩ := hcond
      have hmq_int : mq.toInt = 1 := by rw [hmq1]; exact i64One_eq
      have hqval : (Quantity.mkSmall uq mq eq' hdq h2 hz2 hnt2 : Quantity k κ).value =
          (10 : Rat) ^ eq'.toInt * uq.factor := by
        simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hmq_int]; push_cast; grind
      have hqpos : (0 : Rat) < (Quantity.mkSmall uq mq eq' hdq h2 hz2 hnt2 : Quantity k κ).value := by
        rw [hqval]; exact Rat.mul_pos (Rat.zpow_pos (by decide : (0 : Rat) < 10)) uq.pos
      have huxf : ux.factor = uq.factor := by
        have ⟨h1f, _, _⟩ := ux.pow10_spec huxp
        have ⟨h2f, _, _⟩ := uq.pow10_spec (by rw [← hpEq]; exact huxp)
        rw [h1f, h2f, hpEq]
      split at h
      · rename_i hbnd
        have hmx1 : -(4000000000000000000 : Int) ≤ mx.toInt := Int64.le_iff_toInt_le.mp hbnd.1
        have hmx2 : mx.toInt ≤ 4000000000000000000 := Int64.le_iff_toInt_le.mp hbnd.2.1
        have hex1 : -(500000000 : Int) ≤ ex.toInt := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.1; rw [i32MinE_eq] at this; exact this
        have hex2 : ex.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.2.1; rw [i32MaxE_eq] at this; exact this
        have heq1 : -(500000000 : Int) ≤ eq'.toInt := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.2.2.1; rw [i32MinE_eq] at this; exact this
        have heq2 : eq'.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hbnd.2.2.2.2.2; rw [i32MaxE_eq] at this; exact this
        have hsh_eq : (ex - eq').toInt = ex.toInt - eq'.toInt := by
          rw [Int32.toInt_sub]; exact bmod32_eq (by omega) (by omega)
        split at h
        · rename_i hsh0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨ht, heq_eq, hu_eq⟩ := h; subst ht heq_eq hu_eq
          have hexe : ex.toInt = eq'.toInt := by
            have := beq_iff_eq.mp hsh0
            have := congrArg Int32.toInt this
            rw [hsh_eq, Decimal.i32Zero_eq, Int32.toInt_zero] at this; omega
          refine ⟨hqpos, ?_, hqval, hmx1, hmx2⟩
          rw [hqval]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huxf, hexe]
          grind
        · split at h
          · rename_i _ hsh
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨ht, heq_eq, hu_eq⟩ := h; subst ht heq_eq hu_eq
            have hsh1 : 0 < (ex - eq').toInt := by have := Int32.lt_iff_toInt_lt.mp hsh.1; rw [Decimal.i32Zero_eq, Int32.toInt_zero] at this; exact this
            have hsh2 : (ex - eq').toInt ≤ 9 := by have := Int32.le_iff_toInt_le.mp hsh.2.1; rw [i32Pos9_eq] at this; exact this
            have hmx1' : -(200000000 : Int) ≤ mx.toInt := Int64.le_iff_toInt_le.mp hsh.2.2.1
            have hmx2' : mx.toInt ≤ 200000000 := Int64.le_iff_toInt_le.mp hsh.2.2.2
            have hk1 : 1 ≤ (ex - eq').toInt.toNat := by omega
            have hk2 : (ex - eq').toInt.toNat ≤ 9 := by omega
            have ⟨hp_eq, hp_b1, _⟩ := pow10U64Q_toInt64 _ hk1 (by omega)
            have hp_le9_nat : (10 : Nat) ^ (ex - eq').toInt.toNat ≤ 1000000000 :=
              Nat.le_trans (Nat.pow_le_pow_right (by decide) hk2) (by decide)
            have hp_le9 : ((pow10U64Q (ex - eq').toInt.toNat).toInt64).toInt ≤ 1000000000 := by
              rw [hp_eq, show (10 : Int) ^ (ex - eq').toInt.toNat = (((10 : Nat) ^ (ex - eq').toInt.toNat : Nat) : Int) from rfl]
              exact Int.ofNat_le.mpr hp_le9_nat
            have hprod_b := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ mx.toInt ∧ mx.toInt ≤ 2000000000 by omega)
              (show -(2000000000 : Int) ≤ ((pow10U64Q (ex - eq').toInt.toNat).toInt64).toInt ∧
                ((pow10U64Q (ex - eq').toInt.toNat).toInt64).toInt ≤ 2000000000 by omega)
            have htmul : (mx * (pow10U64Q (ex - eq').toInt.toNat).toInt64).toInt =
                mx.toInt * ((pow10U64Q (ex - eq').toInt.toNat).toInt64).toInt := by
              rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
            refine ⟨hqpos, ?_, hqval, by omega, by omega⟩
            rw [hqval, htmul, hp_eq]
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huxf]
            have h10k : (10 : Rat) ^ (ex - eq').toInt.toNat = (10 : Rat) ^ (ex.toInt - eq'.toInt) := by
              rw [← Rat.zpow_natCast, show ((ex - eq').toInt.toNat : Int) = ex.toInt - eq'.toInt by omega]
            have h10add : (10 : Rat) ^ (ex.toInt - eq'.toInt) * (10 : Rat) ^ eq'.toInt = (10 : Rat) ^ ex.toInt := by
              rw [← ten_zpow_add]; congr 1; omega
            push_cast; rw [h10k]; grind
          · cases h
      · cases h
    · cases h
  | .mkSmall .., .mkBig .. | .mkBig .., .mkSmall .. | .mkBig .., .mkBig .. => cases h

/-! ## The common unit of two units of a dimension -/

/-- A positive factor dividing two positive factors a whole number of times (their rational gcd). -/
def gcdFactor (x y : Rat) : Rat :=
  ((Nat.gcd (x.num.natAbs * y.den) (y.num.natAbs * x.den) : Nat) : Rat) / ((x.den * y.den : Nat) : Rat)

theorem gcdFactor_div {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    0 < gcdFactor x y ∧ (∃ m : Nat, x / gcdFactor x y = m) ∧ (∃ m : Nat, y / gcdFactor x y = m) := by
  have nx := rat_num_pos hx; have ny := rat_num_pos hy
  have dx := rat_den_ne x; have dy := rat_den_ne y
  have ex := rat_eq_num_div_den x; have ey := rat_eq_num_div_den y
  have hA : 0 < x.num.natAbs * y.den := Nat.mul_pos (by omega) y.den_pos
  have hg : 0 < Nat.gcd (x.num.natAbs * y.den) (y.num.natAbs * x.den) := Nat.gcd_pos_of_pos_left _ hA
  have hgq : ((Nat.gcd (x.num.natAbs * y.den) (y.num.natAbs * x.den) : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hg
  unfold gcdFactor
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left (x.num.natAbs * y.den) (y.num.natAbs * x.den)
  obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right (x.num.natAbs * y.den) (y.num.natAbs * x.den)
  generalize Nat.gcd (x.num.natAbs * y.den) (y.num.natAbs * x.den) = g at hm hm' hg hgq
  have cx : (x.num : Rat) = (x.num.natAbs : Rat) := by
    have : x.num = (x.num.natAbs : Int) := by omega
    rw [this]; rfl
  have cy : (y.num : Rat) = (y.num.natAbs : Rat) := by
    have : y.num = (y.num.natAbs : Int) := by omega
    rw [this]; rfl
  have hmq : ((x.num.natAbs : Nat) : Rat) * (y.den : Rat) = (g : Rat) * (m : Rat) := by exact_mod_cast hm
  have hmq' : ((y.num.natAbs : Nat) : Rat) * (x.den : Rat) = (g : Rat) * (m' : Rat) := by exact_mod_cast hm'
  have hdd : ((x.den : Rat) * (y.den : Rat)) ≠ 0 := by
    intro h; rcases Rat.mul_eq_zero.1 h with h | h; exact dx h; exact dy h
  have hgq' : (g : Rat) ≠ 0 := hgq
  refine ⟨?_, ⟨m, ?_⟩, ⟨m', ?_⟩⟩
  · rw [Rat.div_def]
    exact Rat.mul_pos (by exact_mod_cast hg) (Rat.inv_pos.2 (by exact_mod_cast Nat.mul_pos x.den_pos y.den_pos))
  · push_cast; conv => lhs; rw [ex]
    rw [cx]
    have hm0 : (g : Rat) * (m : Rat) = ((x.num.natAbs : Nat) : Rat) * (y.den : Rat) := hmq.symm
    grind
  · push_cast; conv => lhs; rw [ey]
    rw [cy]
    have hm0 : (g : Rat) * (m' : Rat) = ((y.num.natAbs : Nat) : Rat) * (x.den : Rat) := hmq'.symm
    grind

/-- **The unit two quantities of a dimension combine in**: the first when the second converts into it exactly, else the
second when the first converts into it exactly, else one whose factor divides both factors. -/
def common (x y : QUnit k) :
    {u : QUnit k // IsDecimal (x.1.factor / u.1.factor) ∧ IsDecimal (y.1.factor / u.1.factor)} :=
  if h : IsDecimal (y.1.factor / x.1.factor) then
    ⟨x, by rw [rat_div_self (Rat.ne_of_gt x.1.pos)]; exact ⟨⟨1, 0, by rw [Rat.pow_zero]; grind⟩, h⟩⟩
  else if h' : IsDecimal (x.1.factor / y.1.factor) then
    ⟨y, ⟨h', by rw [rat_div_self (Rat.ne_of_gt y.1.pos)]; exact ⟨1, 0, by rw [Rat.pow_zero]; grind⟩⟩⟩
  else
    let g := gcdFactor x.1.factor y.1.factor
    have hg := gcdFactor_div x.1.pos y.1.pos
    ⟨⟨QUnit'.ofFactor k g hg.1, rfl⟩, by
      obtain ⟨-, ⟨m, hm⟩, ⟨m', hm'⟩⟩ := hg
      exact ⟨by simp only [QUnit'.ofFactor_factor]; rw [hm]; exact_mod_cast IsDecimal.int m,
             by simp only [QUnit'.ofFactor_factor]; rw [hm']; exact_mod_cast IsDecimal.int m'⟩⟩

/-- Two quantities' values as amounts in their common unit. -/
theorem common_in (x : Quantity k κ₁) (y : Quantity k κ₂) :
    IsDecimal (x.value / (common x.qunit y.qunit).1.1.factor) ∧
    IsDecimal (y.value / (common x.qunit y.qunit).1.1.factor) :=
  ⟨isDecimal_in x _ (common x.qunit y.qunit).2.1, isDecimal_in y _ (common x.qunit y.qunit).2.2⟩

/-! ## Arithmetic -/

theorem isDecimal_add_in {x y : Rat} {f : Rat} (hx : IsDecimal (x / f)) (hy : IsDecimal (y / f)) :
    IsDecimal ((x + y) / f) := by
  have : (x + y) / f = x / f + y / f := by grind
  rw [this]; exact hx.add hy

theorem isDecimal_neg_in {x f : Rat} (hx : IsDecimal (x / f)) : IsDecimal (-x / f) := by
  have : -x / f = -(x / f) := by grind
  rw [this]; exact hx.neg

/-- Unboxed `Int64`/`Int32` addition directly into `Quantity.mkSmall` (1 single 28-byte heap allocation,
zero `Decimal` allocs, zero `adopt`, zero `Rat`, zero `lean_once`, zero `lean_int64_mod`). Shared by `add` and `sub`. -/
@[inline] private def addSmallCore (u : QUnit k)
    (m1 : Int64) (e1 : Int32) (h1 : InSmall m1.toInt e1.toInt) (hz1 : m1 = 0 → e1 = 0) (hnt1 : m1 ≠ 0 → m1.toInt % 10 ≠ 0)
    (m2 : Int64) (e2 : Int32) (h2 : InSmall m2.toInt e2.toInt) (hz2 : m2 = 0 → e2 = 0) (hnt2 : m2 ≠ 0 → m2.toInt % 10 ≠ 0) :
    Quantity k κ :=
  if he : e1 = e2 then
    let s := m1 + m2
    if hs0 : s = Decimal.i64Zero then
      .mkSmall u.1 Decimal.i64Zero Decimal.i32Zero u.2 (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if hfit : smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
      if hnt : Decimal.notDiv10 s = true then
        .mkSmall u.1 s e1 u.2
          ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2, h1.2.2.1, h1.2.2.2⟩
          (fun h0 => absurd h0 hs0) (fun _ => Decimal.notDiv10_spec hnt hfit.1)
      else
        let neg : Bool := s < Decimal.i64Zero
        let a : UInt64 := if neg then (-s).toUInt64 else s.toUInt64
        have ha_eq : (if neg then -(a.toNat : Int) else (a.toNat : Int)) = s.toInt ∧ a.toNat ≤ 4000000000000000000 := by
          have hlo : -(4000000000000000000 : Int) ≤ s.toInt := Int64.le_iff_toInt_le.mp hfit.1
          have hhi : s.toInt ≤ 4000000000000000000 := Int64.le_iff_toInt_le.mp hfit.2
          dsimp only [a, neg]; split
          · rename_i hn
            have hlt0 : s.toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
            have hns : (-s).toInt = -s.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
            have := Decimal.int64_toUInt64_toNat_of_nonneg (-s) (by omega); omega
          · rename_i hn
            have hge0 : 0 ≤ s.toInt := by
              have : ¬(s < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
              have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
            have := Decimal.int64_toUInt64_toNat_of_nonneg s hge0; omega
        have hne : a.toNat ≠ 0 := by
          intro hz
          have hsz : s.toInt = 0 := by rw [← ha_eq.1, hz]; split <;> omega
          exact hs0 (Int64.toInt_inj.mp (by rw [Decimal.i64Zero_eq, Int64.toInt_zero]; exact hsz))
        mkSmallStripLoop u neg a e1 ha_eq.2 hne ⟨h1.2.2.1, h1.2.2.2⟩
    else
      ofDecimal (Decimal.normalize (m1.toInt + m2.toInt) e1.toInt) u
  else if hm1 : m1 = Decimal.i64Zero then
    .mkSmall u.1 m2 e2 u.2 h2 hz2 hnt2
  else if hm2 : m2 = Decimal.i64Zero then
    .mkSmall u.1 m1 e1 u.2 h1 hz1 hnt1
  else if hgt : e2 < e1 then
    let diff := e1 - e2
    if hfit : diff ≤ Decimal.i32Nine ∧ smallNegMulLim64 ≤ m1 ∧ m1 ≤ smallMulLim64 then
      let s := m1 * Decimal.pow10_64_i32 diff + m2
      if hbd : smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
        have hs_mod : s.toInt % 10 ≠ 0 := by
          have hlt : e2.toInt < e1.toInt := Int32.lt_iff_toInt_lt.mp hgt
          have hsub : diff.toInt = e1.toInt - e2.toInt := by
            dsimp only [diff]; rw [Int32.toInt_sub]
            exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
          have hdiff_le : diff.toInt ≤ 9 := Int32.le_iff_toInt_le.mp hfit.1
          have hp : (Decimal.pow10_64_i32 diff).toInt = ((10 ^ diff.toInt.toNat : Nat) : Int) :=
            Decimal.pow10_64_i32_toInt _ (by omega) hdiff_le
          have hpb : -(2000000000 : Int) ≤ (Decimal.pow10_64_i32 diff).toInt ∧ (Decimal.pow10_64_i32 diff).toInt ≤ 2000000000 := by
            rw [hp]
            have h10 : 10 ^ diff.toInt.toNat ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
            have h10_0 : 0 ≤ ((10 ^ diff.toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
            omega
          have hmulb := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.2.1, Int64.le_iff_toInt_le.mp hfit.2.2⟩ hpb
          rw [hp] at hmulb
          have hm1p : (m1 * Decimal.pow10_64_i32 diff).toInt = m1.toInt * ((10 ^ diff.toInt.toNat : Nat) : Int) := by
            rw [Int64.toInt_mul, hp]; exact bmod64_eq (by omega) (by omega)
          have hs : s.toInt = m1.toInt * ((10 ^ diff.toInt.toNat : Nat) : Int) + m2.toInt := by
            dsimp only [s]; rw [Int64.toInt_add, hm1p]
            exact bmod64_eq (by unfold InSmall smallMLim at h2; omega) (by unfold InSmall smallMLim at h2; omega)
          have hd10 : (10 : Int) ∣ ((10 ^ diff.toInt.toNat : Nat) : Int) := by
            have hk : diff.toInt.toNat = (diff.toInt.toNat - 1) + 1 := by omega
            rw [hk, Nat.pow_succ]; exact ⟨((10 ^ (diff.toInt.toNat - 1) : Nat) : Int), by push_cast; omega⟩
          obtain ⟨t, ht⟩ := hd10
          have hm2nt : m2.toInt % 10 ≠ 0 := hnt2 (by simpa [Decimal.i64Zero_eq] using hm2)
          have hm1t : m1.toInt * (10 * t) = 10 * (m1.toInt * t) := by grind
          rw [hs, ht, hm1t]; omega
        .mkSmall u.1 s e2 u.2
          ⟨Int64.le_iff_toInt_le.mp hbd.1, Int64.le_iff_toInt_le.mp hbd.2, h2.2.2.1, h2.2.2.2⟩
          (fun h0 => absurd (by rw [h0]; rfl) hs_mod) (fun _ => hs_mod)
      else
        ofDecimal (Decimal.normalize (m1.toInt * Decimal.intPow10 (e1.toInt - e2.toInt).toNat + m2.toInt) e2.toInt) u
    else
      ofDecimal (Decimal.normalize (m1.toInt * Decimal.intPow10 (e1.toInt - e2.toInt).toNat + m2.toInt) e2.toInt) u
  else
    let diff := e2 - e1
    if hfit : diff ≤ Decimal.i32Nine ∧ smallNegMulLim64 ≤ m2 ∧ m2 ≤ smallMulLim64 then
      let s := m1 + m2 * Decimal.pow10_64_i32 diff
      if hbd : smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
        have hs_mod : s.toInt % 10 ≠ 0 := by
          have hlt : e1.toInt < e2.toInt := by
            have hle : e1.toInt ≤ e2.toInt := Int32.le_iff_toInt_le.mp (Int32.not_lt.mp hgt)
            have hne : e1.toInt ≠ e2.toInt := fun h => he (Int32.toInt_inj.mp h)
            omega
          have hsub : diff.toInt = e2.toInt - e1.toInt := by
            dsimp only [diff]; rw [Int32.toInt_sub]
            exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
          have hdiff_le : diff.toInt ≤ 9 := Int32.le_iff_toInt_le.mp hfit.1
          have hp : (Decimal.pow10_64_i32 diff).toInt = ((10 ^ diff.toInt.toNat : Nat) : Int) :=
            Decimal.pow10_64_i32_toInt _ (by omega) hdiff_le
          have hpb : -(2000000000 : Int) ≤ (Decimal.pow10_64_i32 diff).toInt ∧ (Decimal.pow10_64_i32 diff).toInt ≤ 2000000000 := by
            rw [hp]
            have h10 : 10 ^ diff.toInt.toNat ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
            have h10_0 : 0 ≤ ((10 ^ diff.toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
            omega
          have hmulb := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.2.1, Int64.le_iff_toInt_le.mp hfit.2.2⟩ hpb
          rw [hp] at hmulb
          have hm2p : (m2 * Decimal.pow10_64_i32 diff).toInt = m2.toInt * ((10 ^ diff.toInt.toNat : Nat) : Int) := by
            rw [Int64.toInt_mul, hp]; exact bmod64_eq (by omega) (by omega)
          have hs : s.toInt = m1.toInt + m2.toInt * ((10 ^ diff.toInt.toNat : Nat) : Int) := by
            dsimp only [s]; rw [Int64.toInt_add, hm2p]
            exact bmod64_eq (by unfold InSmall smallMLim at h1; omega) (by unfold InSmall smallMLim at h1; omega)
          have hd10 : (10 : Int) ∣ ((10 ^ diff.toInt.toNat : Nat) : Int) := by
            have hk : diff.toInt.toNat = (diff.toInt.toNat - 1) + 1 := by omega
            rw [hk, Nat.pow_succ]; exact ⟨((10 ^ (diff.toInt.toNat - 1) : Nat) : Int), by push_cast; omega⟩
          obtain ⟨t, ht⟩ := hd10
          have hm1nt : m1.toInt % 10 ≠ 0 := hnt1 (by simpa [Decimal.i64Zero_eq] using hm1)
          have hm2t : m2.toInt * (10 * t) = 10 * (m2.toInt * t) := by grind
          rw [hs, ht, hm2t]; omega
        .mkSmall u.1 s e1 u.2
          ⟨Int64.le_iff_toInt_le.mp hbd.1, Int64.le_iff_toInt_le.mp hbd.2, h1.2.2.1, h1.2.2.2⟩
          (fun h0 => absurd (by rw [h0]; rfl) hs_mod) (fun _ => hs_mod)
      else
        ofDecimal (Decimal.normalize (m1.toInt + m2.toInt * Decimal.intPow10 (e2.toInt - e1.toInt).toNat) e1.toInt) u
    else
      ofDecimal (Decimal.normalize (m1.toInt + m2.toInt * Decimal.intPow10 (e2.toInt - e1.toInt).toNat) e1.toInt) u

private theorem value_addSmallCore (u : QUnit k)
    (m1 : Int64) (e1 : Int32) (h1 : InSmall m1.toInt e1.toInt) (hz1 : m1 = 0 → e1 = 0) (hnt1 : m1 ≠ 0 → m1.toInt % 10 ≠ 0)
    (m2 : Int64) (e2 : Int32) (h2 : InSmall m2.toInt e2.toInt) (hz2 : m2 = 0 → e2 = 0) (hnt2 : m2 ≠ 0 → m2.toInt % 10 ≠ 0) :
    (addSmallCore u m1 e1 h1 hz1 hnt1 m2 e2 h2 hz2 hnt2 : Quantity k κ).value =
    ((m1.toInt : Rat) * (10 : Rat) ^ e1.toInt + (m2.toInt : Rat) * (10 : Rat) ^ e2.toInt) * u.1.factor := by
  unfold addSmallCore
  split
  · rename_i he
    have hs : (m1 + m2).toInt = m1.toInt + m2.toInt := by
      rw [Int64.toInt_add]
      exact bmod64_eq (by unfold InSmall smallMLim at h1 h2; omega) (by unfold InSmall smallMLim at h1 h2; omega)
    dsimp only
    split
    · rename_i hs0
      have hsum0 : m1.toInt + m2.toInt = 0 := by rw [← hs, hs0]; rfl
      simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, he, Decimal.i64Zero_eq]
      have : (m1.toInt : Rat) + (m2.toInt : Rat) = 0 := by exact_mod_cast hsum0
      push_cast; grind
    · split
      · rename_i hfit
        split
        · simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, he, hs]; push_cast; grind
        · rw [value_mkSmallStripLoop]
          have hlo : -(4000000000000000000 : Int) ≤ (m1 + m2).toInt := Int64.le_iff_toInt_le.mp hfit.1
          have hhi : (m1 + m2).toInt ≤ 4000000000000000000 := Int64.le_iff_toInt_le.mp hfit.2
          have ha_eq : (if decide (m1 + m2 < Decimal.i64Zero) then -((if decide (m1 + m2 < Decimal.i64Zero) then (-(m1 + m2)).toUInt64 else (m1 + m2).toUInt64).toNat : Int)
              else ((if decide (m1 + m2 < Decimal.i64Zero) then (-(m1 + m2)).toUInt64 else (m1 + m2).toUInt64).toNat : Int)) = (m1 + m2).toInt := by
            split
            · rename_i hn
              have hlt0 : (m1 + m2).toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
              have hns : (-(m1 + m2)).toInt = -(m1 + m2).toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
              have := Decimal.int64_toUInt64_toNat_of_nonneg (-(m1 + m2)) (by omega); omega
            · rename_i hn
              have hge0 : 0 ≤ (m1 + m2).toInt := by
                have : ¬(m1 + m2 < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
                have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
              have := Decimal.int64_toUInt64_toNat_of_nonneg (m1 + m2) hge0; omega
          rw [ha_eq, hs, he]; push_cast; grind
      · simp only [value_ofDecimal, Decimal.val_normalize, he]; push_cast; grind
  · rename_i he
    split
    · rename_i hm1; simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hm1, Decimal.i64Zero_eq]; push_cast; grind
    · split
      · rename_i hm2; simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hm2, Decimal.i64Zero_eq]; push_cast; grind
      · split
        · rename_i hgt
          have hlt : e2.toInt < e1.toInt := Int32.lt_iff_toInt_lt.mp hgt
          have hsub : (e1 - e2).toInt = e1.toInt - e2.toInt := by
            rw [Int32.toInt_sub]; exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
          have he1_eq : e1.toInt = e2.toInt + ((e1.toInt - e2.toInt).toNat : Int) := by omega
          dsimp only
          split
          · rename_i hfit
            have hdiff_le : (e1 - e2).toInt ≤ 9 := Int32.le_iff_toInt_le.mp hfit.1
            have hp : (Decimal.pow10_64_i32 (e1 - e2)).toInt = ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) :=
              Decimal.pow10_64_i32_toInt _ (by omega) hdiff_le
            have hpb : -(2000000000 : Int) ≤ (Decimal.pow10_64_i32 (e1 - e2)).toInt ∧
                (Decimal.pow10_64_i32 (e1 - e2)).toInt ≤ 2000000000 := by
              rw [hp]
              have h10 : 10 ^ (e1 - e2).toInt.toNat ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
              have h10_0 : 0 ≤ ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
              omega
            have hmulb := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.2.1, Int64.le_iff_toInt_le.mp hfit.2.2⟩ hpb
            rw [hp] at hmulb
            have hm1p : (m1 * Decimal.pow10_64_i32 (e1 - e2)).toInt = m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_mul, hp]; exact bmod64_eq (by omega) (by omega)
            have hs : (m1 * Decimal.pow10_64_i32 (e1 - e2) + m2).toInt =
                m1.toInt * ((10 ^ (e1 - e2).toInt.toNat : Nat) : Int) + m2.toInt := by
              rw [Int64.toInt_add, hm1p]; exact bmod64_eq (by unfold InSmall smallMLim at h2; omega) (by unfold InSmall smallMLim at h2; omega)
            have he1_eq' : e1.toInt = e2.toInt + ((e1 - e2).toInt.toNat : Int) := by omega
            split
            · simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hs]
              rw [he1_eq', ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
            · simp only [value_ofDecimal, Decimal.val_normalize, Decimal.intPow10_eq]
              rw [he1_eq, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
          · simp only [value_ofDecimal, Decimal.val_normalize, Decimal.intPow10_eq]
            rw [he1_eq, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
        · rename_i hgt
          have hlt : e1.toInt < e2.toInt := by
            have hle : e1.toInt ≤ e2.toInt := Int32.le_iff_toInt_le.mp (Int32.not_lt.mp hgt)
            have hne : e1.toInt ≠ e2.toInt := fun h => he (Int32.toInt_inj.mp h)
            omega
          have hsub : (e2 - e1).toInt = e2.toInt - e1.toInt := by
            rw [Int32.toInt_sub]; exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
          have he2_eq : e2.toInt = e1.toInt + ((e2.toInt - e1.toInt).toNat : Int) := by omega
          dsimp only
          split
          · rename_i hfit
            have hdiff_le : (e2 - e1).toInt ≤ 9 := Int32.le_iff_toInt_le.mp hfit.1
            have hp : (Decimal.pow10_64_i32 (e2 - e1)).toInt = ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) :=
              Decimal.pow10_64_i32_toInt _ (by omega) hdiff_le
            have hpb : -(2000000000 : Int) ≤ (Decimal.pow10_64_i32 (e2 - e1)).toInt ∧
                (Decimal.pow10_64_i32 (e2 - e1)).toInt ≤ 2000000000 := by
              rw [hp]
              have h10 : 10 ^ (e2 - e1).toInt.toNat ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
              have h10_0 : 0 ≤ ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) := Int.natCast_nonneg _
              omega
            have hmulb := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hfit.2.1, Int64.le_iff_toInt_le.mp hfit.2.2⟩ hpb
            rw [hp] at hmulb
            have hm2p : (m2 * Decimal.pow10_64_i32 (e2 - e1)).toInt = m2.toInt * ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_mul, hp]; exact bmod64_eq (by omega) (by omega)
            have hs : (m1 + m2 * Decimal.pow10_64_i32 (e2 - e1)).toInt =
                m1.toInt + m2.toInt * ((10 ^ (e2 - e1).toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_add, hm2p]; exact bmod64_eq (by unfold InSmall smallMLim at h1; omega) (by unfold InSmall smallMLim at h1; omega)
            have he2_eq' : e2.toInt = e1.toInt + ((e2 - e1).toInt.toNat : Int) := by omega
            split
            · simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hs]
              rw [he2_eq', ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
            · simp only [value_ofDecimal, Decimal.val_normalize, Decimal.intPow10_eq]
              rw [he2_eq, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind
          · simp only [value_ofDecimal, Decimal.val_normalize, Decimal.intPow10_eq]
            rw [he2_eq, ten_zpow_add, Rat.zpow_natCast]; push_cast; grind

/-- **Sum**, exact, in the common unit (single-alloc unboxed `mkSmall` + `QUnit'.pow10` fast path). -/
@[no_expose] def add (x y : @& Quantity k κ) : Quantity k κ :=
  match x, y with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uy my ey _ h2 hz2 hnt2 =>
    if ux.pow10 ≠ notPow10 ∧ uy.pow10 ≠ notPow10 then
      if ux.pow10 = uy.pow10 then
        addSmallCore ⟨ux, hdx⟩ mx ex h1 hz1 hnt1 my ey h2 hz2 hnt2
      else if hmy0 : my = Decimal.i64Zero then
        x
      else
        let shift : Int32 := uy.pow10.toInt32 - ux.pow10.toInt32
        let ey' : Int32 := ey + shift
        if hok : smallNegELim32 ≤ ey' ∧ ey' ≤ smallELim32 then
          addSmallCore ⟨ux, hdx⟩ mx ex h1 hz1 hnt1 my ey'
            ⟨h2.1, h2.2.1, Int32.le_iff_toInt_le.mp hok.1, Int32.le_iff_toInt_le.mp hok.2⟩
            (fun hm => absurd hm hmy0) hnt2
        else
          ofDecimal (x.amount + y.amount.scalePow10 shift.toInt) ⟨ux, hdx⟩
    else if ux.factor = uy.factor then
      addSmallCore ⟨ux, hdx⟩ mx ex h1 hz1 hnt1 my ey h2 hz2 hnt2
    else
      ofValue (common x.qunit y.qunit).1 (x.value + y.value) (isDecimal_add_in (common_in x y).1 (common_in x y).2)
  | _, _ =>
    if x.unit.factor = y.unit.factor then ofDecimal (x.amount + y.amount) x.qunit
    else ofValue (common x.qunit y.qunit).1 (x.value + y.value) (isDecimal_add_in (common_in x y).1 (common_in x y).2)

@[no_expose] def neg (x : Quantity k κ) : Quantity k κ :=
  match x with
  | .mkSmall u m e hdim hins hze hnt =>
    have hneg : (-m).toInt = -m.toInt := by
      rw [Int64.toInt_neg]; exact bmod64_eq (by unfold InSmall smallMLim at hins; omega) (by unfold InSmall smallMLim at hins; omega)
    .mkSmall u (-m) e hdim
      (by rw [hneg]; unfold InSmall smallMLim at hins ⊢; omega)
      (fun h0 => hze (Int64.toInt_inj.mp (by have := congrArg Int64.toInt h0; rw [hneg, Int64.toInt_zero] at this; rw [Int64.toInt_zero]; omega)))
      (fun h0 => by rw [hneg]; have := hnt (fun h1 => h0 (Int64.toInt_inj.mp (by rw [hneg, h1]; rfl))); omega)
  | .mkBig u m e hdim hout hze hnt =>
    .mkBig u (-m) e hdim
      (fun h => hout (by unfold InSmall smallMLim at h ⊢; omega))
      (fun h => hze (by omega))
      (fun h hmod => hnt (by omega) (by omega))

/-- **Difference**, exact, in the common unit (single-alloc unboxed `mkSmall` + `QUnit'.pow10` fast path). -/
@[no_expose] def sub (x y : @& Quantity k κ) : Quantity k κ :=
  match x, y with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uy my ey _ h2 hz2 hnt2 =>
    have hneg : (-my).toInt = -my.toInt := by
      rw [Int64.toInt_neg]; exact bmod64_eq (by unfold InSmall smallMLim at h2; omega) (by unfold InSmall smallMLim at h2; omega)
    have h2n : InSmall (-my).toInt ey.toInt := by rw [hneg]; unfold InSmall smallMLim at h2 ⊢; omega
    have hz2n : -my = 0 → ey = 0 := fun h0 => hz2 (Int64.toInt_inj.mp (by have := congrArg Int64.toInt h0; rw [hneg, Int64.toInt_zero] at this; rw [Int64.toInt_zero]; omega))
    have hnt2n : -my ≠ 0 → (-my).toInt % 10 ≠ 0 := fun h0 => by rw [hneg]; have := hnt2 (fun h1 => h0 (Int64.toInt_inj.mp (by rw [hneg, h1]; rfl))); omega
    if ux.pow10 ≠ notPow10 ∧ uy.pow10 ≠ notPow10 then
      if ux.pow10 = uy.pow10 then
        addSmallCore ⟨ux, hdx⟩ mx ex h1 hz1 hnt1 (-my) ey h2n hz2n hnt2n
      else if hmy0 : my = 0 then
        x
      else
        let shift : Int32 := uy.pow10.toInt32 - ux.pow10.toInt32
        let ey' : Int32 := ey + shift
        if hok : smallNegELim32 ≤ ey' ∧ ey' ≤ smallELim32 then
          addSmallCore ⟨ux, hdx⟩ mx ex h1 hz1 hnt1 (-my) ey'
            ⟨h2n.1, h2n.2.1, Int32.le_iff_toInt_le.mp hok.1, Int32.le_iff_toInt_le.mp hok.2⟩
            (fun hm => absurd (Int64.toInt_inj.mp (by have := congrArg Int64.toInt hm; rw [hneg, Int64.toInt_zero] at this; rw [Int64.toInt_zero]; omega)) hmy0) hnt2n
        else
          ofDecimal (x.amount - y.amount.scalePow10 shift.toInt) ⟨ux, hdx⟩
    else if ux.factor = uy.factor then
      addSmallCore ⟨ux, hdx⟩ mx ex h1 hz1 hnt1 (-my) ey h2n hz2n hnt2n
    else
      ofValue (common x.qunit y.qunit).1 (x.value - y.value) (by
        rw [Rat.sub_eq_add_neg]; exact isDecimal_add_in (common_in x y).1 (isDecimal_neg_in (common_in x y).2))
  | _, _ =>
    if x.unit.factor = y.unit.factor then ofDecimal (x.amount - y.amount) x.qunit
    else ofValue (common x.qunit y.qunit).1 (x.value - y.value) (by
      rw [Rat.sub_eq_add_neg]; exact isDecimal_add_in (common_in x y).1 (isDecimal_neg_in (common_in x y).2))

instance : Add (Quantity k κ) := ⟨add⟩
instance : Neg (Quantity k κ) := ⟨neg⟩
instance : Sub (Quantity k κ) := ⟨sub⟩

@[simp] theorem value_add (x y : Quantity k κ) : (x + y).value = x.value + y.value := by
  change (add x y).value = _
  match x with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1 =>
    match y with
    | .mkSmall uy my ey hdy h2 hz2 hnt2 =>
      simp only [add]
      split
      · rename_i hp
        have ⟨hfux, hlo1, hhi1⟩ := ux.pow10_spec hp.1
        have ⟨hfuy, hlo2, hhi2⟩ := uy.pow10_spec hp.2
        split
        · rename_i hpEq
          rw [value_addSmallCore]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfux, hfuy, hpEq]
          grind
        · split
          · rename_i hmy0
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hmy0, Decimal.i64Zero_eq]; push_cast; grind
          · have hsh : (uy.pow10.toInt32 - ux.pow10.toInt32).toInt = uy.pow10.toInt - ux.pow10.toInt := by
              rw [Int32.toInt_sub, int8_toInt32_toInt, int8_toInt32_toInt]
              exact bmod32_eq (by omega) (by omega)
            have hpow : (10 : Rat) ^ (uy.pow10.toInt - ux.pow10.toInt) * (10 : Rat) ^ ux.pow10.toInt = (10 : Rat) ^ uy.pow10.toInt := by
              rw [← ten_zpow_add]; congr 1; omega
            split
            · erw [value_addSmallCore]
              have hey' : (ey + (uy.pow10.toInt32 - ux.pow10.toInt32)).toInt = ey.toInt + (uy.pow10.toInt - ux.pow10.toInt) := by
                rw [Int32.toInt_add, hsh]; unfold InSmall smallELim at h2
                exact bmod32_eq (by omega) (by omega)
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfux, hfuy, hey', ten_zpow_add]
              grind
            · rw [value_ofDecimal, Decimal.val_add, Decimal.val_scalePow10, hsh]
              simp only [value, unit, amount, hfux, hfuy]
              grind
      · split
        · rename_i _ hEq
          rw [value_addSmallCore]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hEq]
          grind
        · exact value_ofValue ..
    | .mkBig .. =>
      simp only [add]; split
      · rename_i h; rw [value_ofDecimal, Decimal.val_add]; simp only [value, qunit, h]; grind
      · exact value_ofValue ..
  | .mkBig .. =>
    simp only [add]; split
    · rename_i h; rw [value_ofDecimal, Decimal.val_add]; simp only [value, qunit, h]; grind
    · exact value_ofValue ..

@[simp] theorem value_neg (x : Quantity k κ) : (-x).value = -x.value := by
  change (neg x).value = -x.value
  match x with
  | .mkSmall u m e hdim hins hze hnt =>
    simp only [neg, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp]
    have hneg : (-m).toInt = -m.toInt := by
      rw [Int64.toInt_neg]; exact bmod64_eq (by unfold InSmall smallMLim at hins; omega) (by unfold InSmall smallMLim at hins; omega)
    rw [hneg]; push_cast; grind
  | .mkBig u m e hdim hout hze hnt =>
    simp only [neg, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp]; push_cast; grind

@[simp] theorem value_sub (x y : Quantity k κ) : (x - y).value = x.value - y.value := by
  change (sub x y).value = _
  match x with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1 =>
    match y with
    | .mkSmall uy my ey hdy h2 hz2 hnt2 =>
      have hneg : (-my).toInt = -my.toInt := by
        rw [Int64.toInt_neg]; exact bmod64_eq (by unfold InSmall smallMLim at h2; omega) (by unfold InSmall smallMLim at h2; omega)
      simp only [sub]
      split
      · rename_i hp
        have ⟨hfux, hlo1, hhi1⟩ := ux.pow10_spec hp.1
        have ⟨hfuy, hlo2, hhi2⟩ := uy.pow10_spec hp.2
        split
        · rename_i hpEq
          rw [value_addSmallCore]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfux, hfuy, hpEq, hneg]
          push_cast; grind
        · split
          · rename_i hmy0
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hmy0]; push_cast; grind
          · have hsh : (uy.pow10.toInt32 - ux.pow10.toInt32).toInt = uy.pow10.toInt - ux.pow10.toInt := by
              rw [Int32.toInt_sub, int8_toInt32_toInt, int8_toInt32_toInt]
              exact bmod32_eq (by omega) (by omega)
            have hpow : (10 : Rat) ^ (uy.pow10.toInt - ux.pow10.toInt) * (10 : Rat) ^ ux.pow10.toInt = (10 : Rat) ^ uy.pow10.toInt := by
              rw [← ten_zpow_add]; congr 1; omega
            split
            · erw [value_addSmallCore]
              have hey' : (ey + (uy.pow10.toInt32 - ux.pow10.toInt32)).toInt = ey.toInt + (uy.pow10.toInt - ux.pow10.toInt) := by
                rw [Int32.toInt_add, hsh]; unfold InSmall smallELim at h2
                exact bmod32_eq (by omega) (by omega)
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hfux, hfuy, hneg, hey', ten_zpow_add]
              push_cast; grind
            · rw [value_ofDecimal, Decimal.val_sub, Decimal.val_scalePow10, hsh]
              simp only [value, unit, amount, hfux, hfuy]
              grind
      · split
        · rename_i _ hEq
          rw [value_addSmallCore]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hEq, hneg]
          push_cast; grind
        · exact value_ofValue ..
    | .mkBig .. =>
      simp only [sub]; split
      · rename_i h; rw [value_ofDecimal, Decimal.val_sub]; simp only [value, qunit, h]; grind
      · exact value_ofValue ..
  | .mkBig .. =>
    simp only [sub]; split
    · rename_i h; rw [value_ofDecimal, Decimal.val_sub]; simp only [value, qunit, h]; grind
    · exact value_ofValue ..

/-- **The sum's laws**, up to equivalence (units may differ): commutative, associative, with zero and opposites. -/
theorem add_comm (x y : Quantity k κ) : equiv (x + y) (y + x) := by simp [equiv]; grind
theorem add_assoc (x y z : Quantity k κ) : equiv (x + y + z) (x + (y + z)) := by simp [equiv]; grind
theorem add_neg (x : Quantity k κ) : (x + -x).value = 0 := by rw [value_add, value_neg]; grind

/-- A zero of a unit. -/
def zero (u : QUnit k) : Quantity k κ := (make 0 u).adopt
@[simp] theorem value_zero (u : QUnit k) : (zero u : Quantity k κ).value = 0 := by simp [zero] <;> grind
theorem add_zero (x : Quantity k κ) (u : QUnit k) : equiv (x + zero u) x := by simp [equiv, Rat.add_zero]

/-- Absolute value (zero-`Rat`). -/
def abs (x : Quantity k κ) : Quantity k κ := if x.amount.mantissa < 0 then -x else x
/-- The sign of a quantity: `-1`, `0` or `1` (zero-`Rat`). -/
def sign (x : Quantity k κ) : Int := if x.amount.mantissa < 0 then -1 else if x.amount.mantissa = 0 then 0 else 1
def isZero (x : Quantity k κ) : Bool := x.amount.mantissa == 0
def isPositive (x : Quantity k κ) : Bool := 0 < x.amount.mantissa
def isNegative (x : Quantity k κ) : Bool := x.amount.mantissa < 0

theorem value_abs (x : Quantity k κ) : (abs x).value = Rat.abs x.value := by
  have hf := x.unit.pos
  unfold abs; split
  · rename_i hm
    have h : x.amount.val < 0 := (Decimal.val_lt_zero_iff x.amount).mpr hm
    rw [value_neg]
    have : x.value ≤ 0 := by
      simp only [value]; have := Rat.mul_lt_mul_of_pos_right h hf; rw [Rat.zero_mul] at this; grind
    rw [Rat.abs_of_nonpos this]
  · rename_i hm
    have h : 0 ≤ x.amount.val := Rat.not_lt.1 (fun hlt => hm ((Decimal.val_lt_zero_iff x.amount).mp hlt))
    have : 0 ≤ x.value := by
      simp only [value]
      rcases Rat.le_iff_lt_or_eq.1 h with h | h
      · have := Rat.mul_lt_mul_of_pos_right h hf; rw [Rat.zero_mul] at this; grind
      · rw [← h]; grind
    rw [Rat.abs_of_nonneg this]

/-- **Product**: dimensions multiply, units multiply, exact (single-alloc unboxed `mkSmall` fast path). -/
@[no_expose] def mul (x : @& Quantity a κ₁) (y : @& Quantity b κ₂) : Quantity (a.mul b) :=
  match x, y with
  | .mkSmall ux mx ex hdx h1 _ _, .mkSmall uy my ey hdy h2 _ _ =>
    let u : QUnit' := ux.mul uy
    have hdu : u.dimension = a.mul b := by simp only [u, QUnit'.mul_dimension, hdx, hdy]
    if hm0 : mx = Decimal.i64Zero ∨ my = Decimal.i64Zero then
      .mkSmall u Decimal.i64Zero Decimal.i32Zero hdu (by decide) (fun _ => rfl) (fun h0 => absurd rfl h0)
    else if hmul : smallNegMulLim64 ≤ mx ∧ mx ≤ smallMulLim64 ∧ smallNegMulLim64 ≤ my ∧ my ≤ smallMulLim64 then
      let p := mx * my
      let pe := ex + ey
      have hpe : pe.toInt = ex.toInt + ey.toInt := by
        dsimp only [pe]; rw [Int32.toInt_add]
        exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
      have hprod := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hmul.1, Int64.le_iff_toInt_le.mp hmul.2.1⟩
                                  ⟨Int64.le_iff_toInt_le.mp hmul.2.2.1, Int64.le_iff_toInt_le.mp hmul.2.2.2⟩
      have hp : p.toInt = mx.toInt * my.toInt := by
        dsimp only [p]; rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
      if hok : p ≠ Decimal.i64Zero ∧ smallNegELim32 ≤ pe ∧ pe ≤ smallELim32 then
        if hnt : Decimal.notDiv10 p = true then
          .mkSmall u p pe hdu
            ⟨by rw [hp]; exact hprod.1, by rw [hp]; exact hprod.2,
             Int32.le_iff_toInt_le.mp hok.2.1, Int32.le_iff_toInt_le.mp hok.2.2⟩
            (fun h0 => absurd h0 hok.1) (fun _ => Decimal.notDiv10_spec hnt (Int64.le_iff_toInt_le.mpr (by rw [hp]; exact hprod.1)))
        else
          let neg : Bool := p < Decimal.i64Zero
          let a : UInt64 := if neg then (-p).toUInt64 else p.toUInt64
          have ha_eq : (if neg then -(a.toNat : Int) else (a.toNat : Int)) = p.toInt ∧ a.toNat ≤ 4000000000000000000 := by
            have hlo : -(4000000000000000000 : Int) ≤ p.toInt := by rw [hp]; exact hprod.1
            have hhi : p.toInt ≤ 4000000000000000000 := by rw [hp]; exact hprod.2
            dsimp only [a, neg]; split
            · rename_i hn
              have hlt0 : p.toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
              have hnp : (-p).toInt = -p.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
              have := Decimal.int64_toUInt64_toNat_of_nonneg (-p) (by omega); omega
            · rename_i hn
              have hge0 : 0 ≤ p.toInt := by
                have : ¬(p < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
                have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
              have := Decimal.int64_toUInt64_toNat_of_nonneg p hge0; omega
          have hne : a.toNat ≠ 0 := by
            intro hz
            have hpz : p.toInt = 0 := by rw [← ha_eq.1, hz]; split <;> omega
            exact hok.1 (Int64.toInt_inj.mp (by rw [Decimal.i64Zero_eq, Int64.toInt_zero]; exact hpz))
          mkSmallStripLoop ⟨u, hdu⟩ neg a pe ha_eq.2 hne ⟨Int32.le_iff_toInt_le.mp hok.2.1, Int32.le_iff_toInt_le.mp hok.2.2⟩
      else
        ofDecimal (Decimal.normalize (mx.toInt * my.toInt) (ex.toInt + ey.toInt)) ⟨u, hdu⟩
    else
      ofDecimal (Decimal.normalize (mx.toInt * my.toInt) (ex.toInt + ey.toInt)) ⟨u, hdu⟩
  | _, _ =>
    ofDecimal (x.amount * y.amount) ⟨x.unit.mul y.unit, by simp [x.dimension_eq, y.dimension_eq]⟩

@[simp] theorem value_mul (x : Quantity a κ₁) (y : Quantity b κ₂) : (mul x y).value = x.value * y.value := by
  match x with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1 =>
    match y with
    | .mkSmall uy my ey hdy h2 hz2 hnt2 =>
      simp only [mul]
      split
      · rename_i hm0
        rcases hm0 with h0 | h0 <;> (simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, h0, Decimal.i64Zero_eq]; push_cast; grind)
      · split
        · rename_i _ hmul
          have hpe : (ex + ey).toInt = ex.toInt + ey.toInt := by
            rw [Int32.toInt_add]
            exact bmod32_eq (by unfold InSmall smallELim at h1 h2; omega) (by unfold InSmall smallELim at h1 h2; omega)
          have hprod := Decimal.mul_bound_2e9 ⟨Int64.le_iff_toInt_le.mp hmul.1, Int64.le_iff_toInt_le.mp hmul.2.1⟩
                                      ⟨Int64.le_iff_toInt_le.mp hmul.2.2.1, Int64.le_iff_toInt_le.mp hmul.2.2.2⟩
          have hp : (mx * my).toInt = mx.toInt * my.toInt := by
            rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
          split
          · split
            · simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hp, hpe, QUnit'.mul_factor, ten_zpow_add]
              push_cast; grind
            · rw [value_mkSmallStripLoop]
              have hlo : -(4000000000000000000 : Int) ≤ (mx * my).toInt := by rw [hp]; exact hprod.1
              have hhi : (mx * my).toInt ≤ 4000000000000000000 := by rw [hp]; exact hprod.2
              have ha_eq : (if decide (mx * my < Decimal.i64Zero) then -((if decide (mx * my < Decimal.i64Zero) then (-(mx * my)).toUInt64 else (mx * my).toUInt64).toNat : Int)
                  else ((if decide (mx * my < Decimal.i64Zero) then (-(mx * my)).toUInt64 else (mx * my).toUInt64).toNat : Int)) = (mx * my).toInt := by
                split
                · rename_i hn
                  have hlt0 : (mx * my).toInt < 0 := Int64.lt_iff_toInt_lt.mp (of_decide_eq_true hn)
                  have hnp : (-(mx * my)).toInt = -(mx * my).toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
                  have := Decimal.int64_toUInt64_toNat_of_nonneg (-(mx * my)) (by omega); omega
                · rename_i hn
                  have hge0 : 0 ≤ (mx * my).toInt := by
                    have : ¬(mx * my < Decimal.i64Zero) := fun hc => hn (decide_eq_true hc)
                    have := mt Int64.lt_iff_toInt_lt.mpr this; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
                  have := Decimal.int64_toUInt64_toNat_of_nonneg (mx * my) hge0; omega
              rw [ha_eq, hp, hpe]
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.mul_factor, ten_zpow_add]
              push_cast; grind
          · rw [value_ofDecimal, Decimal.val_normalize]
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.mul_factor, ten_zpow_add]
            push_cast; grind
        · rw [value_ofDecimal, Decimal.val_normalize]
          simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.mul_factor, ten_zpow_add]
          push_cast; grind
    | .mkBig .. =>
      unfold mul; rw [value_ofDecimal, Decimal.val_mul]; simp only [value, QUnit'.mul_factor]; grind
  | .mkBig .. =>
    unfold mul; rw [value_ofDecimal, Decimal.val_mul]; simp only [value, QUnit'.mul_factor]; grind

private def divMinM64 : Int64 := -200000000
private def divMaxM64 : Int64 := 200000000
private def divMinY64 : Int64 := 1
private def divMaxY64 : Int64 := 1000
private def divMinE32 : Int32 := -500000000
private def divMaxE32 : Int32 := 500000000
private def zeroPow8 : Int8 := 0

private theorem divMinM64_eq : divMinM64.toInt = -200000000 := by decide
private theorem divMaxM64_eq : divMaxM64.toInt = 200000000 := by decide
private theorem divMinY64_eq : divMinY64.toInt = 1 := by decide
private theorem divMaxY64_eq : divMaxY64.toInt = 1000 := by decide
private theorem divMinE32_eq : divMinE32.toInt = -500000000 := by decide
private theorem divMaxE32_eq : divMaxE32.toInt = 500000000 := by decide
private theorem zeroPow8_eq : zeroPow8 = 0 := rfl

private theorem uint64_toInt64_toInt (x : UInt64) (hx : x.toNat < 9223372036854775808) :
    x.toInt64.toInt = (x.toNat : Int) := by
  have h1 : x.toInt64.toBitVec = x.toBitVec := rfl
  rw [Int64.toInt, h1, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toBitVec.toNat < 2 ^ 64 := by
    have : x.toBitVec.toNat = x.toNat := rfl
    omega
  simp only [hlt, ↓reduceIte]; rfl

private theorem uint64_toInt32_toInt (x : UInt64) (hx : x.toNat < 2147483648) :
    x.toUInt32.toInt32.toInt = (x.toNat : Int) := by
  have hnat : x.toUInt32.toNat = x.toNat := by
    rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : x.toUInt32.toInt32.toBitVec = x.toUInt32.toBitVec := rfl
  rw [Int32.toInt, h1, BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toUInt32.toBitVec.toNat < 2 ^ 32 := by
    have : x.toUInt32.toBitVec.toNat = x.toUInt32.toNat := rfl
    omega
  simp only [hlt, ↓reduceIte]
  exact congrArg Int.ofNat hnat

private def absInt64ToUInt64 (m : Int64) : UInt64 :=
  if m < Decimal.i64Zero then (-m).toUInt64 else m.toUInt64

private theorem absInt64ToUInt64_toNat (m : Int64) (hlo : -4000000000000000000 ≤ m.toInt) :
    (absInt64ToUInt64 m).toNat = m.toInt.natAbs := by
  unfold absInt64ToUInt64; split
  · rename_i hn
    have hlt0 : m.toInt < 0 := Int64.lt_iff_toInt_lt.mp hn
    have hnm : (-m).toInt = -m.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
    have := Decimal.int64_toUInt64_toNat_of_nonneg (-m) (by omega); omega
  · rename_i hn
    have hge0 : 0 ≤ m.toInt := by
      have := mt Int64.lt_iff_toInt_lt.mpr hn; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
    have := Decimal.int64_toUInt64_toNat_of_nonneg m hge0; omega

@[inline] private def divIfNe1U64 (x g : UInt64) : UInt64 := if g == 1 then x else x / g
@[inline] private def divIfNe1I64 (x : Int64) (g : UInt64) : Int64 := if g == 1 then x else x / g.toInt64

/-- Unboxed `UInt64` Euclidean GCD (zero `Nat` conversion, zero heap allocation). -/
private def gcdU64 (a b : UInt64) : UInt64 :=
  if b = 0 then a
  else gcdU64 b (a % b)
termination_by b.toNat
decreasing_by
  rename_i hb
  have hbn : b.toNat ≠ 0 := fun hz => hb (UInt64.toNat_inj.mp (by simpa using hz))
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero hbn)

private theorem gcdU64_toNat (a b : UInt64) : (gcdU64 a b).toNat = Nat.gcd a.toNat b.toNat := by
  unfold gcdU64
  split
  · rename_i hb
    subst hb; simp
  · rename_i hb
    have hbn : b.toNat ≠ 0 := fun hz => hb (UInt64.toNat_inj.mp (by simpa using hz))
    rw [gcdU64_toNat b (a % b), UInt64.toNat_mod]
    conv => rhs; rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
termination_by b.toNat
decreasing_by
  rename_i hb
  have hbn : b.toNat ≠ 0 := fun hz => hb (UInt64.toNat_inj.mp (by simpa using hz))
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero hbn)

/-- Fast unboxed GCD specialized for the common prime denominators `3` and `7` (magic-multiply `%` instead of Euclidean `udiv` loop). -/
@[inline] private def gcdSmallDen64 (a b : UInt64) : UInt64 :=
  if b == 3 then if a % 3 == 0 then 3 else 1
  else if b == 7 then if a % 7 == 0 then 7 else 1
  else gcdU64 a b

private theorem nat_gcd_three (n : Nat) : Nat.gcd n 3 = if n % 3 = 0 then 3 else 1 := by
  have h : Nat.gcd n 3 = Nat.gcd 3 (n % 3) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [h]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  match hm : n % 3 with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | k + 3 => omega

private theorem nat_gcd_seven (n : Nat) : Nat.gcd n 7 = if n % 7 = 0 then 7 else 1 := by
  have h : Nat.gcd n 7 = Nat.gcd 7 (n % 7) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [h]
  have hlt : n % 7 < 7 := Nat.mod_lt n (by decide)
  match hm : n % 7 with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | 5 => simp
  | 6 => simp
  | k + 7 => omega

private theorem gcdSmallDen64_toNat (a b : UInt64) : (gcdSmallDen64 a b).toNat = Nat.gcd a.toNat b.toNat := by
  unfold gcdSmallDen64
  split
  · rename_i hb3
    have hb : b.toNat = 3 := by rw [beq_iff_eq.mp hb3]; decide
    rw [hb, nat_gcd_three]
    split
    · rename_i hm0
      have h0 : a.toNat % 3 = 0 := by
        have := congrArg UInt64.toNat (beq_iff_eq.mp hm0); rw [UInt64.toNat_mod] at this; exact this
      simp [h0]
    · rename_i hm0
      have h0 : a.toNat % 3 ≠ 0 := fun hz => hm0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod]; exact hz)))
      simp [h0]
  · split
    · rename_i _ hb7
      have hb : b.toNat = 7 := by rw [beq_iff_eq.mp hb7]; decide
      rw [hb, nat_gcd_seven]
      split
      · rename_i hm0
        have h0 : a.toNat % 7 = 0 := by
          have := congrArg UInt64.toNat (beq_iff_eq.mp hm0); rw [UInt64.toNat_mod] at this; exact this
        simp [h0]
      · rename_i hm0
        have h0 : a.toNat % 7 ≠ 0 := fun hz => hm0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod]; exact hz)))
        simp [h0]
    · exact gcdU64_toNat a b

/-- Unboxed `UInt64` factor-of-2/5 stripper packed into a single `UInt64`:
`rem = p % 1024`, `shift = (p / 1024) % 16`, `mul = p / 16384`. Zero heap allocations, zero `Nat`. -/
private def splitSmallDen64Loop (d mul shift : UInt64) (fuel : Nat) : UInt64 :=
  match fuel with
  | 0 => d + shift * 1024 + mul * 16384
  | fuel + 1 =>
    if d % 10 == 0 then splitSmallDen64Loop (d / 10) mul (shift + 1) fuel
    else if d % 2 == 0 then splitSmallDen64Loop (d / 2) (mul * 5) (shift + 1) fuel
    else if d % 5 == 0 then splitSmallDen64Loop (d / 5) (mul * 2) (shift + 1) fuel
    else d + shift * 1024 + mul * 16384

private theorem pack_unpack (d mul shift : UInt64) (hd : d.toNat ≤ 1000) (hsh : shift.toNat ≤ 10)
    (hmul : mul.toNat ≤ 9765625) :
    let p := d + shift * 1024 + mul * 16384
    (p % 1024).toNat = d.toNat ∧ ((p / 1024) % 16).toNat = shift.toNat ∧ (p / 16384).toNat = mul.toNat := by
  have hp : (d + shift * 1024 + mul * 16384).toNat = d.toNat + shift.toNat * 1024 + mul.toNat * 16384 := by
    have h1 : (shift * 1024).toNat = shift.toNat * 1024 := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change shift.toNat * 1024 < 2 ^ 64; omega)
    have h2 : (d + shift * 1024).toNat = d.toNat + shift.toNat * 1024 := by
      rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by change d.toNat + shift.toNat * 1024 < 2 ^ 64; omega)
    have h3 : (mul * 16384).toNat = mul.toNat * 16384 := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change mul.toNat * 16384 < 2 ^ 64; omega)
    rw [UInt64.toNat_add, h2, h3]
    exact Nat.mod_eq_of_lt (by change d.toNat + shift.toNat * 1024 + mul.toNat * 16384 < 2 ^ 64; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [UInt64.toNat_mod, hp]; change (d.toNat + shift.toNat * 1024 + mul.toNat * 16384) % 1024 = d.toNat; omega
  · rw [UInt64.toNat_mod, UInt64.toNat_div, hp]
    change ((d.toNat + shift.toNat * 1024 + mul.toNat * 16384) / 1024) % 16 = shift.toNat; omega
  · rw [UInt64.toNat_div, hp]
    change (d.toNat + shift.toNat * 1024 + mul.toNat * 16384) / 16384 = mul.toNat; omega

private theorem splitSmallDen64Loop_spec (D : Nat) (d mul shift : UInt64) (fuel : Nat)
    (hd0 : 0 < d.toNat) (hd : d.toNat ≤ 1000) (hsh : shift.toNat + fuel ≤ 10)
    (hmul : mul.toNat ≤ 5 ^ shift.toNat)
    (hinv : D * mul.toNat = 10 ^ shift.toNat * d.toNat) :
    let p := splitSmallDen64Loop d mul shift fuel
    let rem := (p % 1024).toNat
    let sh := ((p / 1024) % 16).toNat
    let ml := (p / 16384).toNat
    D * ml = 10 ^ sh * rem ∧ 0 < rem ∧ rem ≤ d.toNat ∧ sh ≤ 10 ∧ ml ≤ 9765625 := by
  induction fuel generalizing d mul shift with
  | zero =>
    unfold splitSmallDen64Loop
    have h5_10 : 5 ^ shift.toNat ≤ 9765625 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : shift.toNat ≤ 10)) (by decide)
    have hu := pack_unpack d mul shift hd (by omega) (by omega)
    exact ⟨by rw [hu.1, hu.2.1, hu.2.2]; exact hinv,
      by rw [hu.1]; exact hd0, by rw [hu.1]; exact Nat.le_refl _,
      by rw [hu.2.1]; omega, by rw [hu.2.2]; omega⟩
  | succ fuel ih =>
    unfold splitSmallDen64Loop
    have h5_10 : 5 ^ shift.toNat ≤ 9765625 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : shift.toNat ≤ 10)) (by decide)
    split
    · rename_i h10
      have h10' : d.toNat % 10 = 0 := by
        have := beq_iff_eq.mp h10
        have := congrArg UInt64.toNat this
        rw [UInt64.toNat_mod] at this; exact this
      have hd' : (d / 10).toNat = d.toNat / 10 := UInt64.toNat_div d 10
      have hsh' : (shift + 1).toNat = shift.toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change shift.toNat + 1 < 2 ^ 64; omega)
      have hmul_le : mul.toNat ≤ 5 ^ (shift + 1).toNat := by
        rw [hsh', Nat.pow_succ]; omega
      have hinv' : D * mul.toNat = 10 ^ (shift + 1).toNat * (d / 10).toNat := by
        rw [hsh', hd', Nat.pow_succ]
        have hdm : d.toNat / 10 * 10 = d.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h10')
        grind
      have hrec := ih (d / 10) mul (shift + 1) (by omega) (by omega) (by omega) hmul_le hinv'
      exact ⟨hrec.1, hrec.2.1, Nat.le_trans hrec.2.2.1 (by omega), hrec.2.2.2.1, hrec.2.2.2.2⟩
    · split
      · rename_i _ h2
        have h2' : d.toNat % 2 = 0 := by
          have := beq_iff_eq.mp h2
          have := congrArg UInt64.toNat this
          rw [UInt64.toNat_mod] at this; exact this
        have hd' : (d / 2).toNat = d.toNat / 2 := UInt64.toNat_div d 2
        have hsh' : (shift + 1).toNat = shift.toNat + 1 := by
          rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change shift.toNat + 1 < 2 ^ 64; omega)
        have hm5_lt : mul.toNat * 5 ≤ 5 ^ (shift.toNat + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 5 hmul
        have h5_le : 5 ^ (shift.toNat + 1) ≤ 9765625 :=
          Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : shift.toNat + 1 ≤ 10)) (by decide)
        have hmul' : (mul * 5).toNat = mul.toNat * 5 := by
          rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change mul.toNat * 5 < 2 ^ 64; omega)
        have hinv' : D * (mul * 5).toNat = 10 ^ (shift + 1).toNat * (d / 2).toNat := by
          rw [hmul', hsh', hd', Nat.pow_succ]
          have hdm : d.toNat / 2 * 2 = d.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2')
          grind
        have hrec := ih (d / 2) (mul * 5) (shift + 1) (by omega) (by omega) (by omega) (by rw [hmul', hsh']; exact hm5_lt) hinv'
        exact ⟨hrec.1, hrec.2.1, Nat.le_trans hrec.2.2.1 (by omega), hrec.2.2.2.1, hrec.2.2.2.2⟩
      · split
        · rename_i _ _ h5
          have h5' : d.toNat % 5 = 0 := by
            have := beq_iff_eq.mp h5
            have := congrArg UInt64.toNat this
            rw [UInt64.toNat_mod] at this; exact this
          have hd' : (d / 5).toNat = d.toNat / 5 := UInt64.toNat_div d 5
          have hsh' : (shift + 1).toNat = shift.toNat + 1 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change shift.toNat + 1 < 2 ^ 64; omega)
          have hm2_lt : mul.toNat * 2 ≤ 5 ^ (shift.toNat + 1) := by
            rw [Nat.pow_succ]; exact Nat.le_trans (Nat.mul_le_mul_left mul.toNat (by decide : 2 ≤ 5)) (Nat.mul_le_mul_right 5 hmul)
          have h5_le : 5 ^ (shift.toNat + 1) ≤ 9765625 :=
            Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : shift.toNat + 1 ≤ 10)) (by decide)
          have hmul' : (mul * 2).toNat = mul.toNat * 2 := by
            rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change mul.toNat * 2 < 2 ^ 64; omega)
          have hinv' : D * (mul * 2).toNat = 10 ^ (shift + 1).toNat * (d / 5).toNat := by
            rw [hmul', hsh', hd', Nat.pow_succ]
            have hdm : d.toNat / 5 * 5 = d.toNat := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h5')
            grind
          have hrec := ih (d / 5) (mul * 2) (shift + 1) (by omega) (by omega) (by omega) (by rw [hmul', hsh']; exact hm2_lt) hinv'
          exact ⟨hrec.1, hrec.2.1, Nat.le_trans hrec.2.2.1 (by omega), hrec.2.2.2.1, hrec.2.2.2.2⟩
        · have hu := pack_unpack d mul shift hd (by omega) (by omega)
          exact ⟨by rw [hu.1, hu.2.1, hu.2.2]; exact hinv,
            by rw [hu.1]; exact hd0, by rw [hu.1]; exact Nat.le_refl _,
            by rw [hu.2.1]; omega, by rw [hu.2.2]; omega⟩

private def splitSmallDen64 (d : UInt64) : UInt64 :=
  match d with
  | 1 => 16385
  | 2 => 82945
  | 3 => 16387
  | 4 => 411649
  | 5 => 33793
  | 6 => 82947
  | 7 => 16391
  | 8 => 2051073
  | 9 => 16393
  | 10 => 17409
  | _ => splitSmallDen64Loop d 1 0 10

private theorem splitSmallDen64_eq (d : UInt64) : splitSmallDen64 d = splitSmallDen64Loop d 1 0 10 := by
  unfold splitSmallDen64
  split <;> rfl

private theorem splitSmallDen64_spec (d : UInt64) (hd0 : 0 < d.toNat) (hd : d.toNat ≤ 1000) :
    let p := splitSmallDen64 d
    let rem := (p % 1024).toNat
    let sh := ((p / 1024) % 16).toNat
    let ml := (p / 16384).toNat
    d.toNat * ml = 10 ^ sh * rem ∧ 0 < rem ∧ rem ≤ d.toNat ∧ sh ≤ 10 ∧ ml ≤ 9765625 := by
  rw [splitSmallDen64_eq]
  exact splitSmallDen64Loop_spec d.toNat d 1 0 10 hd0 hd (by decide) (by decide) (by simp)

private theorem int64_val_zero_iff (m : Int64) (e : Int32) :
    (m.toInt : Rat) * (10 : Rat) ^ e.toInt = 0 ↔ m = Decimal.i64Zero := by
  have h10 : (10 : Rat) ^ e.toInt ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide : (0 : Rat) < 10))
  constructor
  · intro h
    rcases Rat.mul_eq_zero.1 h with hm | h0
    · have hmi : m.toInt = 0 := by exact_mod_cast hm
      exact Int64.toInt_inj.mp (by rw [hmi, Decimal.i64Zero_eq]; decide)
    · exact absurd h0 h10
  · intro h; rw [h, Decimal.i64Zero_eq]; simp

/-- **Exact quotient**: dimensions divide, units divide, and the quotient of the amounts is split by `split` into a decimal
amount and a factor of the unit, from its value alone: `1 km ÷ 4 h` is `0.25 km/h`, `1 km ÷ 3 min` is `1 km/min×1/3`
(exactly `20 km/h`). Only a zero divisor has no quotient (`divide_divisionByZero`, `divide_ok`). -/
@[no_expose] def divide (x : @& Quantity a κ₁) (y : @& Quantity b κ₂) : Outcome (Quantity (a.div b)) :=
  match x, y with
  | .mkSmall ux mx ex hdx _ _ _, .mkSmall uy my ey hdy _ _ _ =>
    if my = Decimal.i64Zero then .error .divisionByZero
    else if hcond : divMinM64 ≤ mx ∧ mx ≤ divMaxM64 ∧
        divMinY64 ≤ my ∧ my ≤ divMaxY64 ∧
        divMinE32 ≤ ex ∧ ex ≤ divMaxE32 ∧
        divMinE32 ≤ ey ∧ ey ≤ divMaxE32 then
      let p : UInt64 := splitSmallDen64 my.toUInt64
      let rem : UInt64 := p % 1024
      let shift : UInt64 := (p / 1024) % 16
      let mul : UInt64 := p / 16384
      let ne : Int32 := ex - ey - shift.toUInt32.toInt32
      let kDiv : Dimension := ux.dimension.div uy.dimension
      have hdk : kDiv = a.div b := by simp [kDiv, hdx, hdy]
      if hrem1 : rem = 1 then
        let num' : Int64 := mx * mul.toInt64
        if hpow : ux.pow10 = zeroPow8 ∧ uy.pow10 = zeroPow8 then
          let uOut : QUnit' := ⟨kDiv, 1, by decide, 0, 1, by decide, by decide⟩
          .ok (makeSmallFast num' ne ⟨uOut, hdk⟩)
        else
          let uDiv : QUnit' := ux.div uy
          .ok (makeSmallFast num' ne ⟨uDiv, by simp [uDiv, QUnit'.div_dimension, hdx, hdy]⟩)
      else
        let mxAbs : UInt64 := absInt64ToUInt64 mx
        let g : UInt64 := gcdSmallDen64 mxAbs rem
        let rem' : UInt64 := divIfNe1U64 rem g
        let mx' : Int64 := divIfNe1I64 mx g
        let num' : Int64 := mx' * mul.toInt64
        if hrem'1 : rem' = 1 then
          if hpow : ux.pow10 = zeroPow8 ∧ uy.pow10 = zeroPow8 then
            let uOut : QUnit' := ⟨kDiv, 1, by decide, 0, 1, by decide, by decide⟩
            .ok (makeSmallFast num' ne ⟨uOut, hdk⟩)
          else
            let uDiv : QUnit' := ux.div uy
            .ok (makeSmallFast num' ne ⟨uDiv, by simp [uDiv, QUnit'.div_dimension, hdx, hdy]⟩)
        else if hfast : ux.pow10 = zeroPow8 ∧ uy.pow10 = zeroPow8 ∧ (1 : UInt64) < rem' ∧ rem' % 10 ≠ 0 then
          .ok (makeSmallFast num' ne ⟨QUnit'.ofInvNat kDiv rem'.toNat (show 1 < rem'.toNat from hfast.2.2.1)
            (fun hz => hfast.2.2.2 (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod]; exact hz))),
            by rw [QUnit'.ofInvNat_dimension, hdk]⟩)
        else
          let hpos : (0 : Rat) < (1 : Rat) / (rem'.toNat : Rat) := by
            have hmy1 : 1 ≤ my.toInt := by have := Int64.le_iff_toInt_le.mp hcond.2.2.1; rw [divMinY64_eq] at this; exact this
            have hmy2 : my.toInt ≤ 1000 := by have := Int64.le_iff_toInt_le.mp hcond.2.2.2.1; rw [divMaxY64_eq] at this; exact this
            have hmyu : my.toUInt64.toNat = my.toInt.toNat := by
              have := Decimal.int64_toUInt64_toNat_of_nonneg my (by omega); omega
            have hs := splitSmallDen64_spec my.toUInt64 (by omega) (by omega)
            have hrem'pos : 0 < rem'.toNat := by
              dsimp only [rem', divIfNe1U64]; split
              · exact hs.2.1
              · rw [UInt64.toNat_div, gcdSmallDen64_toNat]
                exact Nat.div_pos (Nat.le_of_dvd hs.2.1 (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hs.2.1)
            rw [Rat.div_def]; exact Rat.mul_pos (by decide) (Rat.inv_pos.2 (by exact_mod_cast hrem'pos))
          let uDiv : QUnit' := ux.div uy
          .ok (makeSmallFast num' ne ⟨uDiv.times ⟨(1 : Rat) / (rem'.toNat : Rat), hpos⟩,
            by simp [QUnit'.times, uDiv, QUnit'.div_dimension, hdx, hdy]⟩)
    else
      let s := split (x.amount.val / y.amount.val)
      .ok (make s.1 ⟨(x.unit.div y.unit).times s.2,
        by simp [QUnit'.times, QUnit'.div_dimension, x.dimension_eq, y.dimension_eq]⟩)
  | _, _ =>
    if y.amount.val = 0 then .error .divisionByZero else
    let s := split (x.amount.val / y.amount.val)
    .ok (make s.1 ⟨(x.unit.div y.unit).times s.2,
      by simp [QUnit'.times, QUnit'.div_dimension, x.dimension_eq, y.dimension_eq]⟩)

theorem value_zero_iff (y : Quantity b κ₂) : y.value = 0 ↔ y.amount.val = 0 := by
  have hf := Rat.ne_of_gt y.unit.pos
  simp only [value]; constructor
  · intro h; rcases Rat.mul_eq_zero.1 h with h | h; exact h; exact absurd h hf
  · intro h; rw [h]; grind

private theorem int64_div_exact (a : Int64) (g : Nat) (hg1 : 1 ≤ g) (hg2 : g ≤ 1000)
    (ha : -200000000 ≤ a.toInt ∧ a.toInt ≤ 200000000) (hdvd : g ∣ a.toInt.natAbs) :
    (a / Int64.ofInt (g : Int)).toInt * (g : Int) = a.toInt ∧
    -200000000 ≤ (a / Int64.ofInt (g : Int)).toInt ∧ (a / Int64.ofInt (g : Int)).toInt ≤ 200000000 := by
  have hg64 : (Int64.ofInt (g : Int)).toInt = (g : Int) := by
    rw [Int64.toInt_ofInt]; exact bmod64_eq (by omega) (by omega)
  have hb := int_tdiv_bounds a.toInt (g : Int) (by omega) (by omega) (by omega)
  have hq : (a / Int64.ofInt (g : Int)).toInt = a.toInt.tdiv (g : Int) := by
    rw [Int64.toInt_div, hg64]; exact bmod64_eq (by omega) (by omega)
  have hmod0 : a.toInt.tmod (g : Int) = 0 := by
    have hnat : a.toInt.natAbs % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
    by_cases h0 : 0 ≤ a.toInt
    · rw [Int.tmod_eq_emod_of_nonneg h0]
      have ha_nat : a.toInt = (a.toInt.natAbs : Int) := by omega
      rw [ha_nat]; exact_mod_cast hnat
    · have hpos : 0 ≤ -a.toInt := by omega
      have h1 := Int.tmod_eq_emod_of_nonneg hpos (b := (g : Int))
      rw [Int.neg_tmod] at h1
      have ha_nat : -a.toInt = (a.toInt.natAbs : Int) := by omega
      rw [ha_nat] at h1
      have h2 : ((a.toInt.natAbs : Int) % (g : Int)) = 0 := by exact_mod_cast hnat
      omega
  have hmul : (g : Int) * a.toInt.tdiv (g : Int) + a.toInt.tmod (g : Int) = a.toInt := Int.mul_tdiv_add_tmod a.toInt (g : Int)
  rw [hmod0, Int.add_zero] at hmul
  have hle : -200000000 ≤ a.toInt.tdiv (g : Int) ∧ a.toInt.tdiv (g : Int) ≤ 200000000 := by
    by_cases h0 : 0 ≤ a.toInt.tdiv (g : Int)
    · have : 1 * a.toInt.tdiv (g : Int) ≤ (g : Int) * a.toInt.tdiv (g : Int) := Int.mul_le_mul_of_nonneg_right (by omega) h0
      omega
    · have : (g : Int) * a.toInt.tdiv (g : Int) ≤ 1 * a.toInt.tdiv (g : Int) := Int.mul_le_mul_of_nonpos_right (by omega) (by omega)
      omega
  rw [hq]; exact ⟨by rw [Int.mul_comm]; exact hmul, hle.1, hle.2⟩

private theorem divide_fallback_value {x : Quantity a κ₁} {y : Quantity b κ₂} (hy : y.amount.val ≠ 0) :
    (make (split (x.amount.val / y.amount.val)).1
      ⟨(x.unit.div y.unit).times (split (x.amount.val / y.amount.val)).2,
       by simp [QUnit'.times, QUnit'.div_dimension, x.dimension_eq, y.dimension_eq]⟩ : Quantity (a.div b)).value * y.value = x.value := by
  have hs := split_val (x.amount.val / y.amount.val)
  have := Rat.ne_of_gt y.unit.pos
  simp only [value, make_unit, make_amount, QUnit'.times, QUnit'.div_factor, QUnit'.ofFactor_factor]
  generalize split (x.amount.val / y.amount.val) = p at *
  obtain ⟨d, f⟩ := p
  simp only at hs ⊢
  have : d.val * f.1 * y.amount.val = x.amount.val := by rw [hs]; grind
  grind

theorem divide_value {x : Quantity a κ₁} {y : Quantity b κ₂} {r} (h : divide x y = .ok r) :
    r.value * y.value = x.value := by
  match x, y with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uy my ey hdy h2 hz2 hnt2 =>
    simp only [divide] at h
    split at h
    · cases h
    · rename_i hmy0
      split at h
      · rename_i hcond
        have hmx1 : -(200000000 : Int) ≤ mx.toInt := by have := Int64.le_iff_toInt_le.mp hcond.1; rw [divMinM64_eq] at this; exact this
        have hmx2 : mx.toInt ≤ 200000000 := by have := Int64.le_iff_toInt_le.mp hcond.2.1; rw [divMaxM64_eq] at this; exact this
        have hmy1 : 1 ≤ my.toInt := by have := Int64.le_iff_toInt_le.mp hcond.2.2.1; rw [divMinY64_eq] at this; exact this
        have hmy2 : my.toInt ≤ 1000 := by have := Int64.le_iff_toInt_le.mp hcond.2.2.2.1; rw [divMaxY64_eq] at this; exact this
        have hex1 : -(500000000 : Int) ≤ ex.toInt := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.1; rw [divMinE32_eq] at this; exact this
        have hex2 : ex.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.1; rw [divMaxE32_eq] at this; exact this
        have hey1 : -(500000000 : Int) ≤ ey.toInt := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.2.1; rw [divMinE32_eq] at this; exact this
        have hey2 : ey.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.2.2; rw [divMaxE32_eq] at this; exact this
        have hmyu : (my.toUInt64.toNat : Int) = my.toInt := Decimal.int64_toUInt64_toNat_of_nonneg my (by omega)
        let p := splitSmallDen64 my.toUInt64
        let rem := p % 1024
        let shift := (p / 1024) % 16
        let mul := p / 16384
        have hsd : my.toUInt64.toNat * mul.toNat = 10 ^ shift.toNat * rem.toNat ∧
            0 < rem.toNat ∧ rem.toNat ≤ my.toUInt64.toNat ∧ shift.toNat ≤ 10 ∧ mul.toNat ≤ 9765625 :=
          splitSmallDen64_spec my.toUInt64 (by omega) (by omega)
        obtain ⟨hpow_eq, hrem_pos, hrem_le, hsh_le, hmul_le⟩ := hsd
        have hmul64 : mul.toInt64.toInt = (mul.toNat : Int) := uint64_toInt64_toInt mul (by omega)
        have hsh32 : shift.toUInt32.toInt32.toInt = (shift.toNat : Int) := uint64_toInt32_toInt shift (by omega)
        have hexey : (ex - ey).toInt = ex.toInt - ey.toInt := by
          rw [Int32.toInt_sub]; exact bmod32_eq (by omega) (by omega)
        have hne : (ex - ey - shift.toUInt32.toInt32).toInt = ex.toInt - ey.toInt - (shift.toNat : Int) := by
          rw [Int32.toInt_sub, hexey, hsh32]; exact bmod32_eq (by omega) (by omega)
        have huy_ne : uy.factor ≠ 0 := Rat.ne_of_gt uy.pos
        have hpow_rat : (my.toInt : Rat) * (mul.toNat : Rat) = (10 : Rat) ^ (shift.toNat : Int) * (rem.toNat : Rat) := by
          have h1 : ((my.toUInt64.toNat * mul.toNat : Nat) : Rat) = ((10 ^ shift.toNat * rem.toNat : Nat) : Rat) := by exact_mod_cast hpow_eq
          have h2 : (my.toUInt64.toNat : Rat) = (my.toInt : Rat) := by exact_mod_cast hmyu
          push_cast at h1; rw [h2, ← Rat.zpow_natCast] at h1; exact h1
        have h10e : (10 : Rat) ^ (ex.toInt - ey.toInt - (shift.toNat : Int)) * (10 : Rat) ^ ey.toInt * (10 : Rat) ^ (shift.toNat : Int) = (10 : Rat) ^ ex.toInt := by
          rw [← ten_zpow_add, ← ten_zpow_add]; congr 1; omega
        split at h
        · rename_i hrem1
          have hrem1n : rem.toNat = 1 := by dsimp only [rem, p]; rw [hrem1]; decide
          have hprod_b := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ mx.toInt ∧ mx.toInt ≤ 2000000000 by omega)
            (show -(2000000000 : Int) ≤ (mul.toNat : Int) ∧ (mul.toNat : Int) ≤ 2000000000 by omega)
          have hnum : (mx * mul.toInt64).toInt = mx.toInt * (mul.toNat : Int) := by
            rw [Int64.toInt_mul, hmul64]; exact bmod64_eq (by omega) (by omega)
          rw [hrem1n] at hpow_rat; push_cast at hpow_rat
          split at h
          · rename_i hpow
            simp only [Except.ok.injEq] at h; subst h
            have hux1 : ux.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hpow.1
            have huy1 : uy.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hpow.2
            rw [makeSmallFast_value, hnum, hne]
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hux1, huy1]
            push_cast; grind
          · simp only [Except.ok.injEq] at h; subst h
            rw [makeSmallFast_value, hnum, hne]
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.div_factor]
            push_cast; grind
        · rename_i _
          let mxAbs : UInt64 := absInt64ToUInt64 mx
          have hmxAbs : mxAbs.toNat = mx.toInt.natAbs := absInt64ToUInt64_toNat mx (by omega)
          let g : UInt64 := gcdSmallDen64 mxAbs rem
          have hg_nat : g.toNat = Nat.gcd mx.toInt.natAbs rem.toNat := by
            dsimp only [g]; rw [gcdSmallDen64_toNat, hmxAbs]
          have hg_pos : 0 < g.toNat := by rw [hg_nat]; exact Nat.gcd_pos_of_pos_right _ hrem_pos
          have hg_le : g.toNat ≤ 1000 := by rw [hg_nat]; exact Nat.le_trans (Nat.gcd_le_right _ hrem_pos) (by omega)
          let rem' : UInt64 := divIfNe1U64 rem g
          let mx' : Int64 := divIfNe1I64 mx g
          have hrem'_mul : rem'.toNat * g.toNat = rem.toNat := by
            dsimp only [rem', divIfNe1U64]; split
            · rename_i hg1
              have : g.toNat = 1 := by rw [beq_iff_eq.mp hg1]; decide
              rw [this]; omega
            · rw [UInt64.toNat_div, hg_nat]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
          have hmx'_div : mx'.toInt * (g.toNat : Int) = mx.toInt ∧ -200000000 ≤ mx'.toInt ∧ mx'.toInt ≤ 200000000 := by
            dsimp only [mx', divIfNe1I64]; split
            · rename_i hg1
              have : g.toNat = 1 := by rw [beq_iff_eq.mp hg1]; decide
              rw [this]; omega
            · have hg64 : g.toInt64 = Int64.ofInt (g.toNat : Int) := by
                apply Int64.toInt_inj.mp
                rw [uint64_toInt64_toInt g (by omega), Int64.toInt_ofInt]
                exact (bmod64_eq (by omega) (by omega)).symm
              rw [hg64]
              exact int64_div_exact mx g.toNat hg_pos hg_le ⟨hmx1, hmx2⟩ (by rw [hg_nat]; exact Nat.gcd_dvd_left _ _)
          have hprod_b := Decimal.mul_bound_2e9
            (show -(2000000000 : Int) ≤ mx'.toInt ∧ mx'.toInt ≤ 2000000000 by omega)
            (show -(2000000000 : Int) ≤ (mul.toNat : Int) ∧ (mul.toNat : Int) ≤ 2000000000 by omega)
          have hnum : (mx' * mul.toInt64).toInt = mx'.toInt * (mul.toNat : Int) := by
            rw [Int64.toInt_mul, hmul64]; exact bmod64_eq (by omega) (by omega)
          have hrem_rat : (rem'.toNat : Rat) * (g.toNat : Rat) = (rem.toNat : Rat) := by exact_mod_cast hrem'_mul
          have hmx_rat : (mx'.toInt : Rat) * (g.toNat : Rat) = (mx.toInt : Rat) := by exact_mod_cast hmx'_div.1
          have hrem'_pos : 0 < rem'.toNat :=
            Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.zero_mul] at hrem'_mul; omega)
          have hrem'_ne : (rem'.toNat : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrem'_pos)
          split at h
          · rename_i hrem'1
            have hrem'1n : rem'.toNat = 1 := by dsimp only [rem', g, mxAbs, rem, p]; rw [hrem'1]; decide
            rw [hrem'1n] at hrem_rat; push_cast at hrem_rat
            split at h
            · rename_i hpow
              simp only [Except.ok.injEq] at h; subst h
              have hux1 : ux.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hpow.1
              have huy1 : uy.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hpow.2
              rw [makeSmallFast_value, hnum, hne]
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hux1, huy1]
              push_cast; grind
            · simp only [Except.ok.injEq] at h; subst h
              rw [makeSmallFast_value, hnum, hne]
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.div_factor]
              push_cast; grind
          · split at h
            · rename_i _ hfast
              simp only [Except.ok.injEq] at h; subst h
              have hux1 : ux.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hfast.1
              have huy1 : uy.factor = 1 := QUnit'.factor_eq_one_of_pow10_zero hfast.2.1
              rw [makeSmallFast_value, hnum, hne]
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.ofInvNat_factor, hux1, huy1]
              push_cast; grind
            · simp only [Except.ok.injEq] at h; subst h
              rw [makeSmallFast_value, hnum, hne]
              simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, QUnit'.times, QUnit'.ofFactor_factor, QUnit'.div_factor]
              push_cast; grind
      · simp only [Except.ok.injEq] at h; subst h
        exact divide_fallback_value (fun hz => hmy0 ((int64_val_zero_iff my ey).mp hz))
  | .mkSmall .., .mkBig .. | .mkBig .., .mkSmall .. | .mkBig .., .mkBig .. =>
    simp only [divide] at h
    split at h
    · cases h
    · rename_i hy; simp only [Except.ok.injEq] at h; subst h; exact divide_fallback_value hy

theorem divide_divisionByZero {x : Quantity a κ₁} {y : Quantity b κ₂} :
    divide x y = .error .divisionByZero ↔ y.value = 0 := by
  rw [value_zero_iff]
  match x, y with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uy my ey hdy h2 hz2 hnt2 =>
    simp only [divide]
    show (if my = Decimal.i64Zero then _ else _) = _ ↔ (my.toInt : Rat) * (10 : Rat) ^ ey.toInt = 0
    rw [int64_val_zero_iff]
    split
    · rename_i h0; simp [h0]
    · rename_i hne
      split
      · repeat (first | (simp [Decimal.i64Zero]; exact hne) | split)
      · simp only [reduceCtorEq, false_iff]; exact hne
  | .mkSmall .., .mkBig .. | .mkBig .., .mkSmall .. | .mkBig .., .mkBig .. =>
    simp only [divide]; split <;> simp_all

/-- **A quotient for every divisor but zero**: no other reason. -/
theorem divide_ok {x : Quantity a κ₁} {y : Quantity b κ₂} (h : y.value ≠ 0) : ∃ r, divide x y = .ok r := by
  rw [Ne, value_zero_iff] at h
  match x, y with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uy my ey hdy h2 hz2 hnt2 =>
    have hne : my ≠ Decimal.i64Zero := fun hz => h ((int64_val_zero_iff my ey).mpr hz)
    simp only [divide, hne, ↓reduceIte]
    split
    · repeat (first | exact ⟨_, rfl⟩ | split)
    · exact ⟨_, rfl⟩
  | .mkSmall .., .mkBig .. | .mkBig .., .mkSmall .. | .mkBig .., .mkBig .. =>
    simp only [divide, h, ↓reduceIte]; exact ⟨_, rfl⟩

/-- An integer power with no bound on its size: see `pow`. -/
def powWithin (x : Quantity k κ) : (n : Int) → Outcome (Quantity (k.zpow n))
  | .ofNat m => .ok (make (x.amount.npow m) ⟨x.unit.pow (.ofNat m), by simp [QUnit'.pow, x.dimension_eq]⟩)
  | .negSucc m =>
    if x.amount.val = 0 then .error .divisionByZero else
    let s := split (x.amount.val ^ (m + 1))⁻¹
    .ok (make s.1 ⟨(x.unit.pow (.negSucc m)).times s.2, by simp [QUnit'.times, QUnit'.pow, x.dimension_eq]⟩)

theorem powWithin_value {x : Quantity k κ} {n : Int} {r} (h : x.powWithin n = .ok r) : r.value = x.value ^ n := by
  unfold powWithin at h
  split at h
  · rename_i m
    simp only [Except.ok.injEq] at h; subst h
    simp only [value, make_amount, make_unit, Decimal.val_npow, QUnit'.pow, QUnit'.ofFactor_factor]
    rw [Int.ofNat_eq_natCast, Rat.zpow_natCast, Rat.zpow_natCast, rat_mul_pow]
  · rename_i m
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h
      have hs := split_val (x.amount.val ^ (m + 1))⁻¹
      rw [value_make]; simp only [QUnit'.times, QUnit'.pow, QUnit'.ofFactor_factor, value]
      have e : ∀ q : Rat, q ^ Int.negSucc m = (q ^ (m + 1))⁻¹ := fun q => by
        rw [show Int.negSucc m = -((m + 1 : Nat) : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast]
      generalize split (x.amount.val ^ (m + 1))⁻¹ = p at *
      obtain ⟨d, f⟩ := p
      simp only at hs ⊢
      rw [e, e, rat_mul_pow, Rat.inv_mul_rev, ← hs]; grind

/-- The bits of a rational, bounded above: its numerator's and its denominator's. -/
def ratBits (r : Rat) : Nat := r.num.natAbs.log2 + 1 + r.den.log2 + 1

/-- **The largest power computed**, in bits of amount and unit factor raised: `2^22`, over a million digits. -/
def maxPowerBits : Nat := 2 ^ 22

/-- **The value-normal form**: the value as `split` writes it, a decimal amount in the dimension's base unit times the
factor with no finite decimal; a function of the value alone (`normalForm_value`). -/
def normalForm (x : Quantity k κ) : Quantity k κ :=
  (make (split x.value).1 (⟨QUnit'.ofFactor k (split x.value).2.1 (split x.value).2.2, rfl⟩ : QUnit k)).adopt

theorem normalForm_value (x : Quantity k κ) : x.normalForm.value = x.value := by
  simp only [normalForm, value_adopt, value_make, QUnit'.ofFactor_factor]
  exact split_val x.value

/-- The bits a power by `n` computes, from the amount and the factor. -/
def powerCost (x : Quantity k κ) (n : Int) : Nat := (ratBits x.amount.val + ratBits x.unit.factor) * n.natAbs

/-- **Integer power**: dimensions and units raised; for a negative power, the reciprocal must exist (`divisionByZero`
for zero), what has no finite decimal going into the unit's factor as for `divide`. `outOfRange` when the
value-normal form raised would pass `maxPowerBits` (`(2 m).pow 10^11` panicked): a bound on the value, so equal
values have the same powers; computed from the quantity as it is when that is within the bound too, else from its
value-normal form. -/
def pow (x : Quantity k κ) (n : Int) : Outcome (Quantity (k.zpow n)) :=
  if x.normalForm.powerCost n > maxPowerBits then .error .outOfRange
  else if x.powerCost n > maxPowerBits then x.normalForm.powWithin n
  else x.powWithin n

theorem pow_value {x : Quantity k κ} {n : Int} {r} (h : x.pow n = .ok r) : r.value = x.value ^ n := by
  unfold pow at h; split at h
  · cases h
  · split at h
    · rw [powWithin_value h, normalForm_value]
    · exact powWithin_value h

theorem powWithin_ne_outOfRange (x : Quantity k κ) (n : Int) : x.powWithin n ≠ .error .outOfRange := by
  unfold powWithin; split
  · simp
  · split <;> simp

/-- **A power's fate is the value's**: equal values are both raised or both `outOfRange`. -/
theorem pow_outOfRange_iff {x : Quantity k κ} {n : Int} :
    x.pow n = .error .outOfRange ↔ x.normalForm.powerCost n > maxPowerBits := by
  unfold pow; split
  · simp_all
  · rename_i h; simp only [h, iff_false]; split
    · exact powWithin_ne_outOfRange _ _
    · exact powWithin_ne_outOfRange _ _

/-! ## Factors -/

/-- Times an integer. -/
def timesInt (x : Quantity k κ) (n : Int) : Quantity k κ := (make (x.amount * Decimal.ofInt n) x.qunit).adopt
/-- Times a decimal. -/
def timesDecimal (x : Quantity k κ) (d : Decimal) : Quantity k κ := (make (x.amount * d) x.qunit).adopt

@[simp] theorem value_timesDecimal (x : Quantity k κ) (d : Decimal) : (x.timesDecimal d).value = x.value * d.val := by
  simp [timesDecimal, value]; grind
@[simp] theorem value_timesInt (x : Quantity k κ) (n : Int) : (x.timesInt n).value = x.value * n := by
  simp [timesInt, value]; grind

/-- The shortest decimal reading back as a finite float (`0.1` for the float nearest `0.1`), or `outOfDomain` for
`NaN` and infinities. -/
def decimalOfFloat (f : Float) : Outcome Decimal :=
  if !f.isFinite then .error .outOfDomain else
  if f == 0 then .ok (Decimal.make 0 0) else
  -- the float's exact value, `mi · 2^(e-53)`
  let (m, e) := f.frExp
  let mi : Int := let t := (m * 9007199254740992.0).abs.toUInt64.toNat; if m < 0 then -(t : Int) else t
  let v : Rat := (mi : Rat) * (2 : Rat) ^ (e - 53)
  -- the integer nearest `v · 10^q`, read back as a float by the (correctly rounded) scientific reader
  let near (q : Int) : Int := roundRat (v * (10 : Rat) ^ q) .halfEven
  let back (n q : Int) : Float :=
    let y := if q ≥ 0 then Float.ofScientific n.natAbs true q.toNat
      else Float.ofScientific (n.natAbs * 10 ^ (-q).toNat) false 0
    if n < 0 then -y else y
  -- from one digit before the magnitude, scales increasing: the first that reads back is the shortest
  let start : Int := -((Float.floor (Float.log10 f.abs)).toInt64.toInt) - 1
  let rec go (q : Int) (fuel : Nat) : Decimal :=
    match fuel with
    | 0 => Decimal.make (near q) (-q)
    | fuel + 1 => let n := near q; if back n q == f then Decimal.make n (-q) else go (q + 1) fuel
  .ok (go start 20)

/-- Times a float, read as its shortest decimal: `outOfDomain` for `NaN` and infinities. -/
def timesFloat (x : Quantity k κ) (f : Float) : Outcome (Quantity k κ) := (decimalOfFloat f).map x.timesDecimal

/-- **A ratio** of two quantities of a dimension, a plain number: exact, else why not. -/
private def strip25Rem (d : UInt64) (fuel : Nat) : UInt64 :=
  match fuel with
  | 0 => d
  | fuel + 1 =>
    if d % 2 == 0 then strip25Rem (d / 2) fuel
    else if d % 5 == 0 then strip25Rem (d / 5) fuel
    else d

private def u64Thousand : UInt64 := 1000
private theorem u64Thousand_eq : u64Thousand.toNat = 1000 := by decide

private def decimalOfSmallFast (m : Int64) (e : Int32) : Decimal :=
  if hm : m = Decimal.i64Zero then
    (0 : Decimal)
  else if hok : smallNegMLim64 ≤ m ∧ m ≤ smallMLim64 ∧ smallNegELim32 ≤ e ∧ e ≤ smallELim32 then
    if hnt : Decimal.notDiv10 m = true then
      Decimal.small m e
        ⟨Int64.le_iff_toInt_le.mp hok.1, Int64.le_iff_toInt_le.mp hok.2.1,
         Int32.le_iff_toInt_le.mp hok.2.2.1, Int32.le_iff_toInt_le.mp hok.2.2.2⟩
        (fun h0 => absurd h0 hm)
        (fun _ => Decimal.notDiv10_spec hnt hok.1)
    else Decimal.make m.toInt e.toInt
  else Decimal.make m.toInt e.toInt

private theorem decimalOfSmallFast_val (m : Int64) (e : Int32) :
    (decimalOfSmallFast m e).val = (m.toInt : Rat) * (10 : Rat) ^ e.toInt := by
  unfold decimalOfSmallFast; split
  · rename_i hm; subst hm; simp [Decimal.val_zero, Decimal.i64Zero_eq]
  · split
    · split
      · rfl
      · exact Decimal.val_make ..
    · exact Decimal.val_make ..

@[no_expose] def ratio (x y : @& Quantity k κ) : Outcome Decimal :=
  match x, y with
  | .mkSmall ux mx ex _ _ _ _, .mkSmall uy my ey _ _ _ _ =>
    if my = Decimal.i64Zero then .error .divisionByZero
    else if ux.pow10 ≠ notPow10 ∧ uy.pow10 ≠ notPow10 ∧
        divMinM64 ≤ mx ∧ mx ≤ divMaxM64 ∧
        divMinM64 ≤ my ∧ my ≤ divMaxM64 ∧
        divMinE32 ≤ ex ∧ ex ≤ divMaxE32 ∧
        divMinE32 ≤ ey ∧ ey ≤ divMaxE32 then
      let myAbs : UInt64 := absInt64ToUInt64 my
      let mxAbs : UInt64 := absInt64ToUInt64 mx
      if myAbs ≤ u64Thousand then
        let p : UInt64 := splitSmallDen64 myAbs
        let rem : UInt64 := p % 1024
        if rem == 1 || mxAbs % rem == 0 then
          let shift : UInt64 := (p / 1024) % 16
          let mul : UInt64 := p / 16384
          let mxS : Int64 := if my < Decimal.i64Zero then -mx else mx
          let mx' : Int64 := divIfNe1I64 mxS rem
          let num' : Int64 := mx' * mul.toInt64
          let ne32 : Int32 := ex - ey + (ux.pow10.toInt32 - uy.pow10.toInt32) - shift.toUInt32.toInt32
          .ok (decimalOfSmallFast num' ne32)
        else
          .error .nonTerminating
      else
        let rem0 : UInt64 := strip25Rem myAbs 28
        if rem0 ≠ 1 && mxAbs % rem0 != 0 then
          .error .nonTerminating
        else
          Decimal.ofRat (x.value / y.value)
    else
      Decimal.ofRat (x.value / y.value)
  | _, _ =>
    if y.value = 0 then .error .divisionByZero else Decimal.ofRat (x.value / y.value)

theorem ratio_value {x y : Quantity k κ} {r} (h : ratio x y = .ok r) : r.val * y.value = x.value := by
  match x, y with
  | .mkSmall ux mx ex hdx h1 hz1 hnt1, .mkSmall uy my ey hdy h2 hz2 hnt2 =>
    simp only [ratio] at h
    split at h
    · cases h
    · rename_i hmy0
      have hyne : (Quantity.mkSmall uy my ey hdy h2 hz2 hnt2 : Quantity k κ).value ≠ 0 :=
        fun hz => hmy0 ((int64_val_zero_iff my ey).mp ((value_zero_iff _).mp hz))
      split at h
      · rename_i hcond
        split at h
        · rename_i hle1000
          have hux := ux.pow10_spec hcond.1
          have huy := uy.pow10_spec hcond.2.1
          have hmx1 : -(200000000 : Int) ≤ mx.toInt := by have := Int64.le_iff_toInt_le.mp hcond.2.2.1; rw [divMinM64_eq] at this; exact this
          have hmx2 : mx.toInt ≤ 200000000 := by have := Int64.le_iff_toInt_le.mp hcond.2.2.2.1; rw [divMaxM64_eq] at this; exact this
          have hmy1 : -(200000000 : Int) ≤ my.toInt := by have := Int64.le_iff_toInt_le.mp hcond.2.2.2.2.1; rw [divMinM64_eq] at this; exact this
          have hmy2 : my.toInt ≤ 200000000 := by have := Int64.le_iff_toInt_le.mp hcond.2.2.2.2.2.1; rw [divMaxM64_eq] at this; exact this
          have hex1 : -(500000000 : Int) ≤ ex.toInt := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.2.1; rw [divMinE32_eq] at this; exact this
          have hex2 : ex.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.2.2.1; rw [divMaxE32_eq] at this; exact this
          have hey1 : -(500000000 : Int) ≤ ey.toInt := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.2.2.2.1; rw [divMinE32_eq] at this; exact this
          have hey2 : ey.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp hcond.2.2.2.2.2.2.2.2.2; rw [divMaxE32_eq] at this; exact this
          have hmy_ne0 : my.toInt ≠ 0 := fun hz => hmy0 (Int64.toInt_inj.mp (by rw [hz, Decimal.i64Zero_eq]; decide))
          have hmyAbs : (absInt64ToUInt64 my).toNat = my.toInt.natAbs := absInt64ToUInt64_toNat my (by omega)
          have hmxAbs : (absInt64ToUInt64 mx).toNat = mx.toInt.natAbs := absInt64ToUInt64_toNat mx (by omega)
          have hle1000' : (absInt64ToUInt64 my).toNat ≤ 1000 := by
            have := UInt64.le_iff_toNat_le.mp hle1000; rw [u64Thousand_eq] at this; exact this
          let p := splitSmallDen64 (absInt64ToUInt64 my)
          let rem := p % 1024
          let shift := (p / 1024) % 16
          let mul := p / 16384
          have hsd : (absInt64ToUInt64 my).toNat * mul.toNat = 10 ^ shift.toNat * rem.toNat ∧
              0 < rem.toNat ∧ rem.toNat ≤ (absInt64ToUInt64 my).toNat ∧ shift.toNat ≤ 10 ∧ mul.toNat ≤ 9765625 :=
            splitSmallDen64_spec (absInt64ToUInt64 my) (by omega) (by omega)
          obtain ⟨hpow_eq, hrem_pos, hrem_le, hsh_le, hmul_le⟩ := hsd
          split at h
          · rename_i hdiv_cond
            simp only [Except.ok.injEq] at h; subst h
            let mxS : Int64 := if my < Decimal.i64Zero then -mx else mx
            have hmxS_eq : mxS.toInt * (absInt64ToUInt64 my).toNat = mx.toInt * my.toInt ∧
                -200000000 ≤ mxS.toInt ∧ mxS.toInt ≤ 200000000 ∧ mxS.toInt.natAbs = mx.toInt.natAbs := by
              dsimp only [mxS]; split
              · rename_i hlt
                have hlt0 : my.toInt < 0 := Int64.lt_iff_toInt_lt.mp hlt
                have hnm : (-mx).toInt = -mx.toInt := by rw [Int64.toInt_neg]; exact bmod64_eq (by omega) (by omega)
                have hmya : ((absInt64ToUInt64 my).toNat : Int) = -my.toInt := by omega
                rw [hnm, hmya]; refine ⟨by grind, by omega, by omega, by omega⟩
              · rename_i hge
                have hge0 : 0 ≤ my.toInt := by
                  have := mt Int64.lt_iff_toInt_lt.mpr hge; rw [Decimal.i64Zero_eq, Int64.toInt_zero] at this; omega
                have hmya : ((absInt64ToUInt64 my).toNat : Int) = my.toInt := by omega
                rw [hmya]; refine ⟨by grind, by omega, by omega, by omega⟩
            have hdvd : rem.toNat ∣ mxS.toInt.natAbs := by
              simp only [Bool.or_eq_true, beq_iff_eq] at hdiv_cond
              rcases hdiv_cond with h1 | hmod
              · have : rem.toNat = 1 := by dsimp only [rem, p]; rw [h1]; decide
                rw [this]; exact Nat.one_dvd _
              · have hmod' : (absInt64ToUInt64 mx % rem).toNat = 0 := by
                  dsimp only [rem, p]; rw [hmod]; decide
                rw [UInt64.toNat_mod, hmxAbs, ← hmxS_eq.2.2.2] at hmod'
                exact Nat.dvd_of_mod_eq_zero hmod'
            have hmx'_div : (divIfNe1I64 mxS rem).toInt * (rem.toNat : Int) = mxS.toInt ∧
                -200000000 ≤ (divIfNe1I64 mxS rem).toInt ∧ (divIfNe1I64 mxS rem).toInt ≤ 200000000 := by
              dsimp only [divIfNe1I64]; split
              · rename_i hr1
                have : rem.toNat = 1 := by rw [beq_iff_eq.mp hr1]; decide
                rw [this]; omega
              · have hr64 : rem.toInt64 = Int64.ofInt (rem.toNat : Int) := by
                  apply Int64.toInt_inj.mp
                  rw [uint64_toInt64_toInt rem (by omega), Int64.toInt_ofInt]
                  exact (bmod64_eq (by omega) (by omega)).symm
                rw [hr64]
                exact int64_div_exact mxS rem.toNat hrem_pos (by omega) ⟨hmxS_eq.2.1, hmxS_eq.2.2.1⟩ hdvd
            have hmul64 : mul.toInt64.toInt = (mul.toNat : Int) := uint64_toInt64_toInt mul (by omega)
            have hprod_b := Decimal.mul_bound_2e9
              (show -(2000000000 : Int) ≤ (divIfNe1I64 mxS rem).toInt ∧ (divIfNe1I64 mxS rem).toInt ≤ 2000000000 by omega)
              (show -(2000000000 : Int) ≤ (mul.toNat : Int) ∧ (mul.toNat : Int) ≤ 2000000000 by omega)
            have hnum : (divIfNe1I64 mxS rem * mul.toInt64).toInt = (divIfNe1I64 mxS rem).toInt * (mul.toNat : Int) := by
              rw [Int64.toInt_mul, hmul64]; exact bmod64_eq (by omega) (by omega)
            have hsh32 : shift.toUInt32.toInt32.toInt = (shift.toNat : Int) := uint64_toInt32_toInt shift (by omega)
            have hux32 : ux.pow10.toInt32.toInt = ux.pow10.toInt := Int8.toInt_toInt32 ux.pow10
            have huy32 : uy.pow10.toInt32.toInt = uy.pow10.toInt := Int8.toInt_toInt32 uy.pow10
            have hdp32 : (ux.pow10.toInt32 - uy.pow10.toInt32).toInt = ux.pow10.toInt - uy.pow10.toInt := by
              rw [Int32.toInt_sub, hux32, huy32]; exact bmod32_eq (by omega) (by omega)
            have hde32 : (ex - ey).toInt = ex.toInt - ey.toInt := by
              rw [Int32.toInt_sub]; exact bmod32_eq (by omega) (by omega)
            have hsum32 : (ex - ey + (ux.pow10.toInt32 - uy.pow10.toInt32)).toInt =
                ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) := by
              rw [Int32.toInt_add, hde32, hdp32]; exact bmod32_eq (by omega) (by omega)
            have hne32 : (ex - ey + (ux.pow10.toInt32 - uy.pow10.toInt32) - shift.toUInt32.toInt32).toInt =
                ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) - (shift.toNat : Int) := by
              rw [Int32.toInt_sub, hsum32, hsh32]; exact bmod32_eq (by omega) (by omega)
            rw [decimalOfSmallFast_val, hne32, hnum]
            simp only [value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, hux.1, huy.1]
            have hpow_rat : ((absInt64ToUInt64 my).toNat : Rat) * (mul.toNat : Rat) = (10 : Rat) ^ (shift.toNat : Int) * (rem.toNat : Rat) := by
              have h1 : (((absInt64ToUInt64 my).toNat * mul.toNat : Nat) : Rat) = ((10 ^ shift.toNat * rem.toNat : Nat) : Rat) := by exact_mod_cast hpow_eq
              push_cast at h1; rw [← Rat.zpow_natCast] at h1; exact h1
            have hmxS_rat : (mxS.toInt : Rat) * ((absInt64ToUInt64 my).toNat : Rat) = (mx.toInt : Rat) * (my.toInt : Rat) := by
              exact_mod_cast hmxS_eq.1
            have hmx'_rat : ((divIfNe1I64 mxS rem).toInt : Rat) * (rem.toNat : Rat) = (mxS.toInt : Rat) := by
              exact_mod_cast hmx'_div.1
            have h10e : (10 : Rat) ^ (ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) - (shift.toNat : Int)) *
                (10 : Rat) ^ ey.toInt * (10 : Rat) ^ uy.pow10.toInt * (10 : Rat) ^ (shift.toNat : Int) =
                (10 : Rat) ^ ex.toInt * (10 : Rat) ^ ux.pow10.toInt := by
              rw [← ten_zpow_add, ← ten_zpow_add, ← ten_zpow_add, ← ten_zpow_add]; congr 1; omega
            have hmya_ne : ((absInt64ToUInt64 my).toNat : Rat) ≠ 0 := by exact_mod_cast (show (absInt64ToUInt64 my).toNat ≠ 0 by omega)
            have hrem_ne : (rem.toNat : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrem_pos)
            have h10sh_ne : (10 : Rat) ^ (shift.toNat : Int) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide : (0 : Rat) < 10))
            have hprod_rat : ((divIfNe1I64 mxS rem).toInt : Rat) * (mul.toNat : Rat) * (my.toInt : Rat) =
                (mx.toInt : Rat) * (10 : Rat) ^ (shift.toNat : Int) := by
              have hmul1 : ((divIfNe1I64 mxS rem).toInt : Rat) * (mul.toNat : Rat) * (my.toInt : Rat) *
                  ((absInt64ToUInt64 my).toNat : Rat) * (rem.toNat : Rat) =
                  (mx.toInt : Rat) * (10 : Rat) ^ (shift.toNat : Int) *
                  ((absInt64ToUInt64 my).toNat : Rat) * (rem.toNat : Rat) := by
                have h1 : ((divIfNe1I64 mxS rem).toInt : Rat) * (rem.toNat : Rat) = (mxS.toInt : Rat) := hmx'_rat
                have h2 : (mxS.toInt : Rat) * ((absInt64ToUInt64 my).toNat : Rat) = (mx.toInt : Rat) * (my.toInt : Rat) := hmxS_rat
                have h3 : ((absInt64ToUInt64 my).toNat : Rat) * (mul.toNat : Rat) = (10 : Rat) ^ (shift.toNat : Int) * (rem.toNat : Rat) := hpow_rat
                calc ((divIfNe1I64 mxS rem).toInt : Rat) * (mul.toNat : Rat) * (my.toInt : Rat) *
                      ((absInt64ToUInt64 my).toNat : Rat) * (rem.toNat : Rat)
                    = (((divIfNe1I64 mxS rem).toInt : Rat) * (rem.toNat : Rat)) *
                      (((absInt64ToUInt64 my).toNat : Rat) * (mul.toNat : Rat)) * (my.toInt : Rat) := by grind
                  _ = (mxS.toInt : Rat) * ((10 : Rat) ^ (shift.toNat : Int) * (rem.toNat : Rat)) * (my.toInt : Rat) := by rw [h1, h3]
                  _ = ((mxS.toInt : Rat) * (my.toInt : Rat)) * (10 : Rat) ^ (shift.toNat : Int) * (rem.toNat : Rat) := by grind
                  _ = (mx.toInt : Rat) * (10 : Rat) ^ (shift.toNat : Int) * ((absInt64ToUInt64 my).toNat : Rat) * (rem.toNat : Rat) := by
                      have hmy_sq : (mxS.toInt : Rat) * (my.toInt : Rat) = (mx.toInt : Rat) * ((absInt64ToUInt64 my).toNat : Rat) := by
                        have hsq : (my.toInt : Rat) * (my.toInt : Rat) = ((absInt64ToUInt64 my).toNat : Rat) * ((absInt64ToUInt64 my).toNat : Rat) := by
                          have : my.toInt * my.toInt = ((absInt64ToUInt64 my).toNat : Int) * ((absInt64ToUInt64 my).toNat : Int) := by
                            rw [hmyAbs]; exact (Int.natAbs_mul_self).symm
                          exact_mod_cast this
                        have hmy_r_ne : (my.toInt : Rat) ≠ 0 := by exact_mod_cast hmy_ne0
                        have h4 := congrArg (· * (my.toInt : Rat)) h2
                        grind
                      rw [hmy_sq]; grind
              grind
            push_cast
            calc (((divIfNe1I64 mxS rem).toInt : Rat) * (mul.toNat : Rat)) *
                  (10 : Rat) ^ (ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) - (shift.toNat : Int)) *
                  ((my.toInt : Rat) * (10 : Rat) ^ ey.toInt * (10 : Rat) ^ uy.pow10.toInt)
                = (((divIfNe1I64 mxS rem).toInt : Rat) * (mul.toNat : Rat) * (my.toInt : Rat)) *
                  ((10 : Rat) ^ (ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) - (shift.toNat : Int)) *
                   (10 : Rat) ^ ey.toInt * (10 : Rat) ^ uy.pow10.toInt) := by grind
              _ = ((mx.toInt : Rat) * (10 : Rat) ^ (shift.toNat : Int)) *
                  ((10 : Rat) ^ (ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) - (shift.toNat : Int)) *
                   (10 : Rat) ^ ey.toInt * (10 : Rat) ^ uy.pow10.toInt) := by rw [hprod_rat]
              _ = (mx.toInt : Rat) *
                  ((10 : Rat) ^ (ex.toInt - ey.toInt + (ux.pow10.toInt - uy.pow10.toInt) - (shift.toNat : Int)) *
                   (10 : Rat) ^ ey.toInt * (10 : Rat) ^ uy.pow10.toInt * (10 : Rat) ^ (shift.toNat : Int)) := by grind
              _ = (mx.toInt : Rat) * ((10 : Rat) ^ ex.toInt * (10 : Rat) ^ ux.pow10.toInt) := by rw [h10e]
              _ = (mx.toInt : Rat) * (10 : Rat) ^ ex.toInt * (10 : Rat) ^ ux.pow10.toInt := by grind
          · cases h
        · split at h
          · cases h
          · have hr := Decimal.ofRat_ok_val h; rw [hr]; grind
      · have hr := Decimal.ofRat_ok_val h; rw [hr]; grind
  | .mkSmall .., .mkBig .. | .mkBig .., .mkSmall .. | .mkBig .., .mkBig .. =>
    simp only [ratio] at h; split at h
    · cases h
    · rename_i hy; have hr := Decimal.ofRat_ok_val h; rw [hr]; grind

/-- A ratio rounded to `scale` decimals. -/
def ratioRounded (x y : Quantity k κ) (scale : Nat) (mode : RoundingMode) : Outcome Decimal :=
  if scale > maxScale then .error .outOfRange else
  if y.value = 0 then .error .divisionByZero else
  if mode = .unnecessary ∧ (x.value / y.value * (10 : Rat) ^ scale).den ≠ 1 then .error .inexact else
  .ok (Decimal.make (roundRat (x.value / y.value * (10 : Rat) ^ scale) mode) (-(scale : Int)))

/-- **A quotient rounded** to `scale` decimals of a unit `u` of its dimension, by `mode`: the exact quotient rounded,
so equal values have equal results (`1 km ÷ 3 m` and `1000 m ÷ 3 m` alike); a rounding has a unit, given, not the
operands' units divided. `divisionByZero`, `outOfRange` past `maxScale`, `inexact` for a rounding `unnecessary`
that would change it. -/
def divideRounded (x : Quantity a κ₁) (y : Quantity b κ₂) (u : QUnit (a.div b)) (scale : Nat) (mode : RoundingMode) :
    Outcome (Quantity (a.div b)) :=
  if scale > maxScale then .error .outOfRange else
  if y.value = 0 then .error .divisionByZero else
  let t := x.value / y.value / u.1.factor * (10 : Rat) ^ scale
  if mode = .unnecessary ∧ t.den ≠ 1 then .error .inexact else
  .ok (make (Decimal.make (roundRat t mode) (-(scale : Int))) u)

/-- **Equal within a tolerance**: `|x - y| ≤ tolerance`; `outOfDomain` for a negative tolerance. -/
def equalsWithin (x y tolerance : Quantity k κ) : Outcome Bool :=
  if tolerance.value < 0 then .error .outOfDomain else .ok (decide (Rat.abs (x.value - y.value) ≤ tolerance.value))

/-- How a relative tolerance is measured (Knuth, *TAOCP* 4.2.2): against the larger magnitude (`approximately`) or the
smaller (`essentially`). -/
inductive Relation where
  | approximately | essentially
  deriving DecidableEq, Repr, Inhabited

/-- **Equal within a relative rate** (Knuth, *TAOCP* 4.2.2): `|x - y| ≤ rate·max(|x|, |y|)` approximately,
`rate·min(|x|, |y|)` essentially; `outOfDomain` for a negative rate. -/
def equalsWithinRelative (x y : Quantity k κ) (rate : Decimal) (relation : Relation := .approximately) : Outcome Bool :=
  if rate.val < 0 then .error .outOfDomain else
  let a := Rat.abs x.value
  let b := Rat.abs y.value
  let ref := match relation with
    | .approximately => if a ≤ b then b else a
    | .essentially => if a ≤ b then a else b
  .ok (decide (Rat.abs (x.value - y.value) ≤ rate.val * ref))

/-- Tail-recursive fallback loop for `sumArrayIn` when unit/exponent changes or `Int64` overflows. -/
private def sumArraySlowLoop (xs : @& Array (Quantity k κ)) (i : Nat) (acc : Quantity k κ) : Quantity k κ :=
  if h : i < xs.size then
    sumArraySlowLoop xs (i + 1) (acc + xs[i])
  else
    acc
termination_by xs.size - i

private theorem sumArraySlowLoop_value (xs : Array (Quantity k κ)) (i : Nat) (acc : Quantity k κ) :
    (sumArraySlowLoop xs i acc).value = acc.value + ((xs.toList.drop i).map value).sum := by
  unfold sumArraySlowLoop; split
  · rename_i hi
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    rw [sumArraySlowLoop_value xs (i + 1) (acc + xs[i]), value_add, hdrop]
    simp only [List.map_cons, List.sum_cons]; grind
  · rename_i hge
    have hdrop : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    rw [hdrop]; simp [Rat.add_zero]
termination_by xs.size - i

/-- Fast unboxed `Int64` tail-recursive sum loop for arrays of homogeneous `.mkSmall` quantities (zero intermediate heap allocs,
handling normalized trailing-zero exponent shifts `eq ≠ e0` in-register). -/
@[no_expose] private def sumArrayInLoop (u : QUnit k) (xs : @& Array (Quantity k κ)) (i : Nat)
    (e0 : Int32) (acc : Int64) : Quantity k κ :=
  if h : i < xs.size then
    match xs[i] with
    | .mkSmall uq mq eq _ _ _ _ =>
      if uq.pow10 == u.1.pow10 && u.1.pow10 != notPow10 then
        if eq == e0 then
          let s := acc + mq
          if smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
            sumArrayInLoop u xs (i + 1) e0 s
          else
            let cur : Quantity k κ := (make (Decimal.make (acc.toInt + mq.toInt) e0.toInt) u).adopt
            sumArraySlowLoop xs (i + 1) cur
        else if i32MinE ≤ e0 ∧ e0 ≤ i32MaxE ∧ i32MinE ≤ eq ∧ eq ≤ i32MaxE then
          let diff := eq - e0
          if Decimal.i32Zero < diff ∧ diff ≤ i32Pos9 ∧ divMinM64 ≤ mq ∧ mq ≤ divMaxM64 then
            let p : Int64 := (pow10U64Q diff.toInt.toNat).toInt64
            let s := acc + mq * p
            if smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
              sumArrayInLoop u xs (i + 1) e0 s
            else
              let cur : Quantity k κ := (makeSmallFast acc e0 u).adopt + xs[i]
              sumArraySlowLoop xs (i + 1) cur
          else if diff < Decimal.i32Zero ∧ -diff ≤ i32Pos9 ∧ divMinM64 ≤ acc ∧ acc ≤ divMaxM64 then
            let p : Int64 := (pow10U64Q (-diff).toInt.toNat).toInt64
            let s := acc * p + mq
            if smallNegMLim64 ≤ s ∧ s ≤ smallMLim64 then
              sumArrayInLoop u xs (i + 1) eq s
            else
              let cur : Quantity k κ := (makeSmallFast acc e0 u).adopt + xs[i]
              sumArraySlowLoop xs (i + 1) cur
          else
            let cur : Quantity k κ := (makeSmallFast acc e0 u).adopt + xs[i]
            sumArraySlowLoop xs (i + 1) cur
        else
          let cur : Quantity k κ := (makeSmallFast acc e0 u).adopt + xs[i]
          sumArraySlowLoop xs (i + 1) cur
      else
        let cur : Quantity k κ := (makeSmallFast acc e0 u).adopt + xs[i]
        sumArraySlowLoop xs (i + 1) cur
    | .mkBig .. =>
      let cur : Quantity k κ := (makeSmallFast acc e0 u).adopt + xs[i]
      sumArraySlowLoop xs (i + 1) cur
  else
    (makeSmallFast acc e0 u).adopt
termination_by xs.size - i

private theorem sumArrayInLoop_value (u : QUnit k) (xs : Array (Quantity k κ)) (i : Nat)
    (e0 : Int32) (acc : Int64) (hacc : -4000000000000000000 ≤ acc.toInt ∧ acc.toInt ≤ 4000000000000000000) :
    (sumArrayInLoop u xs i e0 acc).value =
      (acc.toInt : Rat) * (10 : Rat) ^ e0.toInt * u.1.factor + ((xs.toList.drop i).map value).sum := by
  unfold sumArrayInLoop
  split
  · rename_i hi
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    match hxi : xs[i] with
    | .mkSmall uq mq eq hdx h1 hz1 hnt1 =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        obtain ⟨hpEq, hpNe⟩ := hcond
        have huf : uq.factor = u.1.factor := by
          have ⟨h1f, _, _⟩ := uq.pow10_spec (by rw [hpEq]; exact hpNe)
          have ⟨h2f, _, _⟩ := u.1.pow10_spec hpNe
          rw [h1f, h2f, hpEq]
        have hmq_b : -4000000000000000000 ≤ mq.toInt ∧ mq.toInt ≤ 4000000000000000000 := ⟨h1.1, h1.2.1⟩
        split
        · rename_i heqEq
          have heqEq' : eq = e0 := beq_iff_eq.mp heqEq
          have hsum_eq : (acc + mq).toInt = acc.toInt + mq.toInt := by
            rw [Int64.toInt_add]; exact bmod64_eq (by omega) (by omega)
          split
          · rename_i hfit
            have hfit' : -4000000000000000000 ≤ (acc + mq).toInt ∧ (acc + mq).toInt ≤ 4000000000000000000 :=
              ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2⟩
            rw [sumArrayInLoop_value u xs (i + 1) e0 (acc + mq) hfit', hsum_eq, hdrop]
            simp only [List.map_cons, List.sum_cons, hxi, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huf, heqEq']
            push_cast; grind
          · rw [sumArraySlowLoop_value, value_adopt, value_make, Decimal.val_make, hdrop]
            simp only [List.map_cons, List.sum_cons, hxi, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huf, heqEq']
            push_cast; grind
        · split
          · rename_i _ heb
            have he01 : -(500000000 : Int) ≤ e0.toInt := by have := Int32.le_iff_toInt_le.mp heb.1; rw [i32MinE_eq] at this; exact this
            have he02 : e0.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp heb.2.1; rw [i32MaxE_eq] at this; exact this
            have heq1 : -(500000000 : Int) ≤ eq.toInt := by have := Int32.le_iff_toInt_le.mp heb.2.2.1; rw [i32MinE_eq] at this; exact this
            have heq2 : eq.toInt ≤ 500000000 := by have := Int32.le_iff_toInt_le.mp heb.2.2.2; rw [i32MaxE_eq] at this; exact this
            have hdiff : (eq - e0).toInt = eq.toInt - e0.toInt := by
              rw [Int32.toInt_sub]; exact bmod32_eq (by omega) (by omega)
            split
            · rename_i hpos
              have hd1 : 0 < (eq - e0).toInt := by have := Int32.lt_iff_toInt_lt.mp hpos.1; rw [Decimal.i32Zero_eq, Int32.toInt_zero] at this; exact this
              have hd2 : (eq - e0).toInt ≤ 9 := by have := Int32.le_iff_toInt_le.mp hpos.2.1; rw [i32Pos9_eq] at this; exact this
              have hmq1 : -(200000000 : Int) ≤ mq.toInt := by have := Int64.le_iff_toInt_le.mp hpos.2.2.1; rw [divMinM64_eq] at this; exact this
              have hmq2 : mq.toInt ≤ 200000000 := by have := Int64.le_iff_toInt_le.mp hpos.2.2.2; rw [divMaxM64_eq] at this; exact this
              have hk1 : 1 ≤ (eq - e0).toInt.toNat := by omega
              have hk2 : (eq - e0).toInt.toNat ≤ 9 := by omega
              have ⟨hp_eq, hp_b1, _⟩ := pow10U64Q_toInt64 _ hk1 (by omega)
              have hp_le9_nat : (10 : Nat) ^ (eq - e0).toInt.toNat ≤ 1000000000 :=
                Nat.le_trans (Nat.pow_le_pow_right (by decide) hk2) (by decide)
              have hp_le9 : ((pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt ≤ 1000000000 := by
                rw [hp_eq, show (10 : Int) ^ (eq - e0).toInt.toNat = (((10 : Nat) ^ (eq - e0).toInt.toNat : Nat) : Int) from rfl]
                exact Int.ofNat_le.mpr hp_le9_nat
              have hprod_b := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ mq.toInt ∧ mq.toInt ≤ 2000000000 by omega)
                (show -(2000000000 : Int) ≤ ((pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt ∧
                  ((pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt ≤ 2000000000 by omega)
              have hmqp : (mq * (pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt =
                  mq.toInt * ((pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt := by
                rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
              have hs_eq : (acc + mq * (pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt =
                  acc.toInt + mq.toInt * ((pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt := by
                rw [Int64.toInt_add, hmqp]; exact bmod64_eq (by omega) (by omega)
              split
              · rename_i hfit
                have hfit' : -4000000000000000000 ≤ (acc + mq * (pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt ∧
                    (acc + mq * (pow10U64Q (eq - e0).toInt.toNat).toInt64).toInt ≤ 4000000000000000000 :=
                  ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2⟩
                rw [sumArrayInLoop_value u xs (i + 1) e0 _ hfit', hs_eq, hp_eq, hdrop]
                simp only [List.map_cons, List.sum_cons, hxi, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huf]
                have h10k : (10 : Rat) ^ (eq - e0).toInt.toNat = (10 : Rat) ^ (eq.toInt - e0.toInt) := by
                  rw [← Rat.zpow_natCast, show ((eq - e0).toInt.toNat : Int) = eq.toInt - e0.toInt by omega]
                have h10add : (10 : Rat) ^ (eq.toInt - e0.toInt) * (10 : Rat) ^ e0.toInt = (10 : Rat) ^ eq.toInt := by
                  rw [← ten_zpow_add]; congr 1; omega
                push_cast; rw [h10k]; grind
              · rw [sumArraySlowLoop_value, value_add, value_adopt, makeSmallFast_value, hdrop]
                simp only [List.map_cons, List.sum_cons, hxi]; grind
            · split
              · rename_i _ hneg
                have hd1 : (eq - e0).toInt < 0 := by have := Int32.lt_iff_toInt_lt.mp hneg.1; rw [Decimal.i32Zero_eq, Int32.toInt_zero] at this; exact this
                have hnd_eq : (-(eq - e0)).toInt = e0.toInt - eq.toInt := by
                  rw [Int32.toInt_neg, hdiff, show -(eq.toInt - e0.toInt) = e0.toInt - eq.toInt by omega]
                  exact bmod32_eq (by omega) (by omega)
                have hd2 : (-(eq - e0)).toInt ≤ 9 := by have := Int32.le_iff_toInt_le.mp hneg.2.1; rw [i32Pos9_eq] at this; exact this
                have hacc1 : -(200000000 : Int) ≤ acc.toInt := by have := Int64.le_iff_toInt_le.mp hneg.2.2.1; rw [divMinM64_eq] at this; exact this
                have hacc2 : acc.toInt ≤ 200000000 := by have := Int64.le_iff_toInt_le.mp hneg.2.2.2; rw [divMaxM64_eq] at this; exact this
                have hk1 : 1 ≤ (-(eq - e0)).toInt.toNat := by omega
                have hk2 : (-(eq - e0)).toInt.toNat ≤ 9 := by omega
                have ⟨hp_eq, hp_b1, _⟩ := pow10U64Q_toInt64 _ hk1 (by omega)
                have hp_le9_nat : (10 : Nat) ^ (-(eq - e0)).toInt.toNat ≤ 1000000000 :=
                  Nat.le_trans (Nat.pow_le_pow_right (by decide) hk2) (by decide)
                have hp_le9 : ((pow10U64Q (-(eq - e0)).toInt.toNat).toInt64).toInt ≤ 1000000000 := by
                  rw [hp_eq, show (10 : Int) ^ (-(eq - e0)).toInt.toNat = (((10 : Nat) ^ (-(eq - e0)).toInt.toNat : Nat) : Int) from rfl]
                  exact Int.ofNat_le.mpr hp_le9_nat
                have hprod_b := Decimal.mul_bound_2e9 (show -(2000000000 : Int) ≤ acc.toInt ∧ acc.toInt ≤ 2000000000 by omega)
                  (show -(2000000000 : Int) ≤ ((pow10U64Q (-(eq - e0)).toInt.toNat).toInt64).toInt ∧
                    ((pow10U64Q (-(eq - e0)).toInt.toNat).toInt64).toInt ≤ 2000000000 by omega)
                have haccp : (acc * (pow10U64Q (-(eq - e0)).toInt.toNat).toInt64).toInt =
                    acc.toInt * ((pow10U64Q (-(eq - e0)).toInt.toNat).toInt64).toInt := by
                  rw [Int64.toInt_mul]; exact bmod64_eq (by omega) (by omega)
                have hs_eq : (acc * (pow10U64Q (-(eq - e0)).toInt.toNat).toInt64 + mq).toInt =
                    acc.toInt * ((pow10U64Q (-(eq - e0)).toInt.toNat).toInt64).toInt + mq.toInt := by
                  rw [Int64.toInt_add, haccp]; exact bmod64_eq (by omega) (by omega)
                split
                · rename_i hfit
                  have hfit' : -4000000000000000000 ≤ (acc * (pow10U64Q (-(eq - e0)).toInt.toNat).toInt64 + mq).toInt ∧
                      (acc * (pow10U64Q (-(eq - e0)).toInt.toNat).toInt64 + mq).toInt ≤ 4000000000000000000 :=
                    ⟨Int64.le_iff_toInt_le.mp hfit.1, Int64.le_iff_toInt_le.mp hfit.2⟩
                  rw [sumArrayInLoop_value u xs (i + 1) eq _ hfit', hs_eq, hp_eq, hdrop]
                  simp only [List.map_cons, List.sum_cons, hxi, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huf]
                  have h10k : (10 : Rat) ^ (-(eq - e0)).toInt.toNat = (10 : Rat) ^ (e0.toInt - eq.toInt) := by
                    rw [← Rat.zpow_natCast, show ((-(eq - e0)).toInt.toNat : Int) = e0.toInt - eq.toInt by omega]
                  have h10add : (10 : Rat) ^ (e0.toInt - eq.toInt) * (10 : Rat) ^ eq.toInt = (10 : Rat) ^ e0.toInt := by
                    rw [← ten_zpow_add]; congr 1; omega
                  push_cast; rw [h10k]; grind
                · rw [sumArraySlowLoop_value, value_add, value_adopt, makeSmallFast_value, hdrop]
                  simp only [List.map_cons, List.sum_cons, hxi]; grind
              · rw [sumArraySlowLoop_value, value_add, value_adopt, makeSmallFast_value, hdrop]
                simp only [List.map_cons, List.sum_cons, hxi]; grind
          · rw [sumArraySlowLoop_value, value_add, value_adopt, makeSmallFast_value, hdrop]
            simp only [List.map_cons, List.sum_cons, hxi]; grind
      · rw [sumArraySlowLoop_value, value_add, value_adopt, makeSmallFast_value, hdrop]
        simp only [List.map_cons, List.sum_cons, hxi]; grind
    | .mkBig .. =>
      dsimp only
      rw [sumArraySlowLoop_value, value_add, value_adopt, makeSmallFast_value, hdrop]
      simp only [List.map_cons, List.sum_cons, hxi]; grind
  · rename_i hge
    have hdrop : xs.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    rw [value_adopt, makeSmallFast_value, hdrop]; simp [Rat.add_zero]
termination_by xs.size - i

/-- **Fast exact sum of an array of quantities in a unit**: accumulates unboxed `Int64` mantissas in a single pass
for homogeneous `.mkSmall` arrays with zero intermediate allocations, falling back to `Quantity.add` on overflow or unit/scale change. -/
@[no_expose] def sumArrayIn (u : QUnit k) (xs : @& Array (Quantity k κ)) : Quantity k κ :=
  if h : 0 < xs.size then
    match xs[0] with
    | .mkSmall uq mq eq _ _ _ _ =>
      if uq.pow10 == u.1.pow10 && u.1.pow10 != notPow10 then
        sumArrayInLoop u xs 1 eq mq
      else
        sumArraySlowLoop xs 0 (make 0 u).adopt
    | .mkBig .. => sumArraySlowLoop xs 0 (make 0 u).adopt
  else
    (make 0 u).adopt

theorem sumArrayIn_value (u : QUnit k) (xs : Array (Quantity k κ)) :
    (sumArrayIn u xs).value = (xs.toList.map value).sum := by
  unfold sumArrayIn
  split
  · rename_i hpos
    have hdrop0 : xs.toList = xs[0] :: xs.toList.drop 1 := by
      have := List.drop_eq_getElem_cons (l := xs.toList) (i := 0) (by simpa using hpos)
      simpa using this
    match hx0 : xs[0] with
    | .mkSmall uq mq eq hdx h1 hz1 hnt1 =>
      dsimp only; split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        have huf : uq.factor = u.1.factor := by
          have ⟨h1f, _, _⟩ := uq.pow10_spec (by rw [hcond.1]; exact hcond.2)
          have ⟨h2f, _, _⟩ := u.1.pow10_spec hcond.2
          rw [h1f, h2f, hcond.1]
        rw [sumArrayInLoop_value u xs 1 eq mq ⟨h1.1, h1.2.1⟩]
        conv => rhs; rw [hdrop0]
        simp only [List.map_cons, List.sum_cons, hx0, value, unit, amount, Decimal.val, Decimal.mantissa, Decimal.exp, huf]
      · rw [sumArraySlowLoop_value, value_adopt, value_make]; simp [Rat.zero_add]
    | .mkBig .. =>
      rw [sumArraySlowLoop_value, value_adopt, value_make]; simp [Rat.zero_add]
  · rename_i h0
    have hnil : xs.toList = [] := Array.toList_eq_nil_iff.mpr (Array.eq_empty_of_size_eq_zero (by omega))
    simp [hnil, value_adopt, value_make]

end Quantity

end Quantity
