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
def QUnit'.times (u : QUnit') (f : {f : Rat // 0 < f}) : QUnit' := ⟨u.dimension, u.factor * f.1, Rat.mul_pos u.pos f.2⟩

/-- **A quantity**: an exact decimal amount in a unit of dimension `k`, of the kind `κ` when it names one (VIM 1.2:
an absorbed dose and a dose equivalent are both `J/kg`, a torque and an energy both `N·m`). The kind is in the type:
two kinds do not add, subtract, compare or round together (that does not compile), one of no kind takes the other's
(`adopt`, a coercion), a product or a quotient has none. Not part of the value, and nothing at run time.

The constructor is private: a quantity is made by `make` (of no kind), given a kind by `asKind` or by adoption, and
changed by the operations, which keep its kind, or by `map`, which cannot change it. Crossing from one kind to another
is `forget`, then `asKind`, never a relabelling. -/
structure Quantity (k : Dimension) (κ : Option String := none) where
  private mk ::
  unit : QUnit'
  amount : Decimal
  dimension_eq : unit.dimension = k

namespace Quantity

variable {k a b : Dimension} {κ κ' κ₁ κ₂ : Option String}

/-- **The value**: the quantity in its dimension's base unit, exactly. -/
def value (q : Quantity k κ) : Rat := q.amount.val * q.unit.factor

/-- A quantity of an amount in a unit. -/
@[no_expose] def make (amount : Decimal) (u : QUnit k) : Quantity k := ⟨u.1, amount, u.2⟩

@[simp] theorem make_unit (d : Decimal) (u : QUnit k) : (make d u).unit = u.1 := by unfold make; rfl
@[simp] theorem make_amount (d : Decimal) (u : QUnit k) : (make d u).amount = d := by unfold make; rfl

@[simp] theorem value_make (d : Decimal) (u : QUnit k) : (make d u).value = d.val * u.1.factor := by unfold make; rfl

/-- **A quantity of no kind as one of any kind** (VIM 1.2: one of no kind takes the other's); the coercion below. -/
@[no_expose] def adopt (q : Quantity k) : Quantity k κ := ⟨q.unit, q.amount, q.dimension_eq⟩

@[simp] theorem adopt_unit (q : Quantity k) : (q.adopt : Quantity k κ).unit = q.unit := by unfold adopt; rfl
@[simp] theorem adopt_amount (q : Quantity k) : (q.adopt : Quantity k κ).amount = q.amount := by unfold adopt; rfl

@[simp] theorem value_adopt (q : Quantity k) : (q.adopt : Quantity k κ).value = q.value := by unfold adopt; rfl

/-- **Drops the kind**: the same value, of no kind. Crossing from one kind to another is explicit: `forget`, then
`asKind`. -/
@[no_expose] def forget (q : Quantity k κ) : Quantity k := ⟨q.unit, q.amount, q.dimension_eq⟩

@[simp] theorem forget_unit (q : Quantity k κ) : q.forget.unit = q.unit := by unfold forget; rfl
@[simp] theorem forget_amount (q : Quantity k κ) : q.forget.amount = q.amount := by unfold forget; rfl

@[simp] theorem value_forget (q : Quantity k κ) : q.forget.value = q.value := by unfold forget; rfl


/-- **The range of an amount's power of ten** a quantity is made with: past it, `make?` refuses (`outOfRange`), as a
value of a million digits is not computed with in useful time. -/
def maxExponent : Nat := 100000

/-- A quantity of `m × 10^e` in a unit: `outOfRange` when a non-zero amount's power of ten is past `maxExponent`. -/
def make? (m : Int) (e : Int) (u : QUnit k) : Outcome (Quantity k) :=
  if m = 0 then .ok (make 0 u) else if e.natAbs > maxExponent then .error .outOfRange else .ok (make (Decimal.make m e) u)

/-- The unit of a quantity, its dimension in the type. -/
def qunit (q : Quantity k κ) : QUnit k := ⟨q.unit, q.dimension_eq⟩

@[simp] theorem qunit_val (q : Quantity k κ) : q.qunit.1 = q.unit := rfl
@[simp] theorem qunit_make (d : Decimal) (u : QUnit k) : (make d u).qunit = u := by unfold make; rfl

/-- **A quantity of a value in a unit**, when the value has a decimal amount there (proved by `h`). -/
def ofValue (u : QUnit k) (v : Rat) (h : IsDecimal (v / u.1.factor)) : Quantity k κ :=
  if h1 : u.1.factor = 1 then
    (make (Decimal.ofRatExact v (by
      rw [h1] at h
      have hv : v / 1 = v := by grind
      rw [hv] at h
      exact h)) u).adopt
  else
    (make (Decimal.ofRatExact (v / u.1.factor) h) u).adopt

@[simp] theorem unit_ofValue (u : QUnit k) (v : Rat) (h) : (ofValue u v h : Quantity k κ).unit = u.1 := by
  unfold ofValue; split <;> simp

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
  · rename_i h1; simp only [value_adopt, value_make, h1, Rat.mul_one, Decimal.val_ofRatExact]
  · simp only [value_adopt, value_make, Decimal.val_ofRatExact]; grind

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
/-- Comparison by value (zero-`Rat` fast paths when units match or one is base with integer/metric factor). -/
def compareValue (x y : Quantity k κ) : Ordering :=
  if x.unit.factor = y.unit.factor then
    x.amount.cmp y.amount
  else if y.unit.factor = 1 && x.unit.factor.den = 1 then
    let f := x.unit.factor.num
    let xInY := if f = 1000 then x.amount.scalePow10Small 3
      else if f = 100 then x.amount.scalePow10Small 2
      else if f = 10 then x.amount.scalePow10Small 1
      else if f = 1000000 then x.amount.scalePow10Small 6
      else x.amount.mulSmallInt f
    xInY.cmp y.amount
  else if x.unit.factor = 1 && y.unit.factor.den = 1 then
    let f := y.unit.factor.num
    let yInX := if f = 1000 then y.amount.scalePow10Small 3
      else if f = 100 then y.amount.scalePow10Small 2
      else if f = 10 then y.amount.scalePow10Small 1
      else if f = 1000000 then y.amount.scalePow10Small 6
      else y.amount.mulSmallInt f
    x.amount.cmp yInX
  else
    let xv := x.value
    let yv := y.value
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

/-- **Exact conversion** into a unit of the dimension: `nonTerminating` when the amount there has no finite decimal. -/
def convert (q : Quantity k κ) (u : QUnit k) : Outcome (Quantity k κ) :=
  if q.unit.factor = u.1.factor then
    .ok (make q.amount u).adopt
  else if u.1.factor = 1 then
    if q.unit.factor.den = 1 then
      let f := q.unit.factor.num
      let amt := if f = 1000 then q.amount.scalePow10Small 3
        else if f = 100 then q.amount.scalePow10Small 2
        else if f = 10 then q.amount.scalePow10Small 1
        else if f = 1000000 then q.amount.scalePow10Small 6
        else q.amount.mulSmallInt f
      .ok (make amt u).adopt
    else
      let r := q.value
      if h : IsDecimal r then .ok (make (Decimal.ofRatExact r h) u).adopt else .error .nonTerminating
  else
    let r := q.value / u.1.factor
    if h : IsDecimal r then .ok (make (Decimal.ofRatExact r h) u).adopt else .error .nonTerminating

theorem convert_value {q r : Quantity k κ} {u : QUnit k} (h : q.convert u = .ok r) : r.value = q.value ∧ r.unit = u.1 := by
  unfold convert at h
  split at h
  · rename_i hEq; simp only [Except.ok.injEq] at h; subst h
    exact ⟨by simp [value, hEq], by simp⟩
  · split at h
    · rename_i h1
      split at h
      · rename_i hDec
        simp only [Except.ok.injEq] at h; subst h
        have heq := rat_eq_num_div_den q.unit.factor
        have hf : q.unit.factor = (q.unit.factor.num : Rat) := by rw [hDec] at heq; grind
        refine ⟨?_, by simp⟩
        simp only [value, adopt_amount, adopt_unit, make_amount, make_unit, h1, Rat.mul_one]
        split
        · rename_i h1000; rw [Decimal.val_scalePow10Small, hf, h1000]; rfl
        · split
          · rename_i h100; rw [Decimal.val_scalePow10Small, hf, h100]; rfl
          · split
            · rename_i h10; rw [Decimal.val_scalePow10Small, hf, h10]; rfl
            · split
              · rename_i h1e6; rw [Decimal.val_scalePow10Small, hf, h1e6]; rfl
              · rw [Decimal.val_mulSmallInt, ← hf]
      · dsimp only at h; split at h
        · simp only [Except.ok.injEq] at h; subst h; exact ⟨by simp [value, h1], by simp⟩
        · simp at h
    · dsimp only at h; split at h
      · simp only [Except.ok.injEq] at h; subst h
        have hpos := Rat.ne_of_gt u.1.pos
        exact ⟨by simp [value]; grind, by simp⟩
      · simp at h

/-- A conversion keeps the kind. -/
theorem convert_kind {q r : Quantity k κ} {u : QUnit k} (_h : q.convert u = .ok r) : r.kind = q.kind := by
  rfl

/-- `nonTerminating` is honest: no amount in the unit has the quantity's value. -/
theorem convert_nonTerminating {q : Quantity k κ} {u : QUnit k} (h : q.convert u = .error .nonTerminating) :
    ∀ d : Decimal, (make d u).value ≠ q.value := by
  unfold convert at h
  split at h
  · simp at h
  · split at h
    · rename_i h1
      split at h
      · simp at h
      · dsimp only at h; split at h
        · simp at h
        · rename_i hn; intro d hd; apply hn
          have : q.value = d.val := by rw [← hd]; simp only [value_make, h1, Rat.mul_one]
          rw [this]; exact d.isDecimal
    · dsimp only at h; split at h
      · simp at h
      · rename_i hn; intro d hd; apply hn
        have := Rat.ne_of_gt u.1.pos
        have : q.value / u.1.factor = d.val := by rw [← hd]; simp only [value_make]; grind
        rw [this]; exact d.isDecimal

/-- **The most decimals a rounding takes**: `10^6`, as many digits as an exact result may have. A scale is a plain
number, so past it a short call would build a number of millions of digits (`convertRounded` to
`10^11` decimals panicked); the rounding is refused (`outOfRange`). -/
def maxScale : Nat := 1000000

/-- Converts into a unit, rounding the amount to `scale` decimals by `mode`, with no bound on `scale`: see
`convertRounded`. -/
def convertRoundedWithin (q : Quantity k κ) (u : QUnit k) (scale : Nat) (mode : RoundingMode) : Quantity k κ :=
  (make (Decimal.make (roundRat (q.value / u.1.factor * (10 : Rat) ^ scale) mode) (-(scale : Int))) u).adopt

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
  simp only [convertRoundedWithin, value_adopt, value_make, Decimal.val_make]
  rw [Rat.zpow_neg, Rat.zpow_natCast]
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
    ⟨⟨⟨k, g, hg.1⟩, rfl⟩, by
      obtain ⟨-, ⟨m, hm⟩, ⟨m', hm'⟩⟩ := hg
      exact ⟨by simp only; rw [hm]; exact_mod_cast IsDecimal.int m, by simp only; rw [hm']; exact_mod_cast IsDecimal.int m'⟩⟩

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

/-- **Sum**, exact, in the common unit (zero-`Rat` fast paths for same-unit and common metric/integer mixed units). -/
def add (x y : Quantity k κ) : Quantity k κ :=
  if x.unit.factor = y.unit.factor then (make (x.amount + y.amount) x.qunit).adopt
  else if y.unit.factor = 1 && x.unit.factor.den = 1 && x.unit.factor.num = 1000 then
    (make (x.amount + y.amount.scalePow10Small (-3)) x.qunit).adopt
  else if y.unit.factor = 1 && x.unit.factor.den = 1 && x.unit.factor.num = 100 then
    (make (x.amount + y.amount.scalePow10Small (-2)) x.qunit).adopt
  else if y.unit.factor = 1 && x.unit.factor.den = 1 && x.unit.factor.num = 10 then
    (make (x.amount + y.amount.scalePow10Small (-1)) x.qunit).adopt
  else if y.unit.factor = 1 && x.unit.factor.den = 1 && x.unit.factor.num = 1000000 then
    (make (x.amount + y.amount.scalePow10Small (-6)) x.qunit).adopt
  else if x.unit.factor = 1 && y.unit.factor.den = 1 then
    let f := y.unit.factor.num
    let yInX := if f = 1000 then y.amount.scalePow10Small 3
      else if f = 100 then y.amount.scalePow10Small 2
      else if f = 10 then y.amount.scalePow10Small 1
      else if f = 1000000 then y.amount.scalePow10Small 6
      else y.amount.mulSmallInt f
    (make (x.amount + yInX) x.qunit).adopt
  else
    (ofValue (common x.qunit y.qunit).1 (x.value + y.value) (isDecimal_add_in (common_in x y).1 (common_in x y).2))

def neg (x : Quantity k κ) : Quantity k κ := (make (-x.amount) x.qunit).adopt
/-- **Difference**, exact, in the common unit. -/
def sub (x y : Quantity k κ) : Quantity k κ :=
  if x.unit.factor = y.unit.factor then (make (x.amount - y.amount) x.qunit).adopt else
  (ofValue (common x.qunit y.qunit).1 (x.value - y.value) (by
    rw [Rat.sub_eq_add_neg]; exact isDecimal_add_in (common_in x y).1 (isDecimal_neg_in (common_in x y).2)))

instance : Add (Quantity k κ) := ⟨add⟩
instance : Neg (Quantity k κ) := ⟨neg⟩
instance : Sub (Quantity k κ) := ⟨sub⟩

@[simp] theorem value_add (x y : Quantity k κ) : (x + y).value = x.value + y.value := by
  show (add x y).value = _
  unfold add; split
  · rename_i h; simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_add, h]; grind
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hy1, hxden⟩, hxnum⟩ := h
      have hxf : x.unit.factor = 1000 := by
        have heq := rat_eq_num_div_den x.unit.factor; rw [hxden, hxnum] at heq; grind
      simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_add, Decimal.val_scalePow10Small, hy1, hxf]
      have h10 : (10 : Rat) ^ (-3 : Int32).toInt * 1000 = 1 := by
        rw [show (-3 : Int32).toInt = -((3 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]; grind
      grind
    · split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hy1, hxden⟩, hxnum⟩ := h
        have hxf : x.unit.factor = 100 := by
          have heq := rat_eq_num_div_den x.unit.factor; rw [hxden, hxnum] at heq; grind
        simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_add, Decimal.val_scalePow10Small, hy1, hxf]
        have h10 : (10 : Rat) ^ (-2 : Int32).toInt * 100 = 1 := by
          rw [show (-2 : Int32).toInt = -((2 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]; grind
        grind
      · split
        · rename_i h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hy1, hxden⟩, hxnum⟩ := h
          have hxf : x.unit.factor = 10 := by
            have heq := rat_eq_num_div_den x.unit.factor; rw [hxden, hxnum] at heq; grind
          simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_add, Decimal.val_scalePow10Small, hy1, hxf]
          have h10 : (10 : Rat) ^ (-1 : Int32).toInt * 10 = 1 := by
            rw [show (-1 : Int32).toInt = -((1 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]; grind
          grind
        · split
          · rename_i h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨hy1, hxden⟩, hxnum⟩ := h
            have hxf : x.unit.factor = 1000000 := by
              have heq := rat_eq_num_div_den x.unit.factor; rw [hxden, hxnum] at heq; grind
            simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_add, Decimal.val_scalePow10Small, hy1, hxf]
            have h10 : (10 : Rat) ^ (-6 : Int32).toInt * 1000000 = 1 := by
              rw [show (-6 : Int32).toInt = -((6 : Nat) : Int) from rfl, Rat.zpow_neg, Rat.zpow_natCast]; grind
            grind
          · split
            · rename_i h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨hx1, hyden⟩ := h
              have hyf : y.unit.factor = (y.unit.factor.num : Rat) := by
                have heq := rat_eq_num_div_den y.unit.factor; rw [hyden] at heq; grind
              simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_add, hx1, Rat.mul_one]
              split
              · rename_i h1000; rw [Decimal.val_scalePow10Small, hyf, h1000]; rfl
              · split
                · rename_i h100; rw [Decimal.val_scalePow10Small, hyf, h100]; rfl
                · split
                  · rename_i h10; rw [Decimal.val_scalePow10Small, hyf, h10]; rfl
                  · split
                    · rename_i h1e6; rw [Decimal.val_scalePow10Small, hyf, h1e6]; rfl
                    · rw [Decimal.val_mulSmallInt, ← hyf]
            · exact value_ofValue ..
@[simp] theorem value_neg (x : Quantity k κ) : (-x).value = -x.value := by
  show (-x.amount).val * x.unit.factor = -(x.amount.val * x.unit.factor); simp; grind
@[simp] theorem value_sub (x y : Quantity k κ) : (x - y).value = x.value - y.value := by
  show (sub x y).value = _
  unfold sub; split
  · rename_i h; simp only [value, make_unit, make_amount, adopt_unit, adopt_amount, qunit, Decimal.val_sub, h]; grind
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

/-- **Product**: dimensions multiply, units multiply, exact. -/
def mul (x : Quantity a κ₁) (y : Quantity b κ₂) : Quantity (a.mul b) :=
  make (x.amount * y.amount) ⟨x.unit.mul y.unit, by simp [x.dimension_eq, y.dimension_eq]⟩

@[simp] theorem value_mul (x : Quantity a κ₁) (y : Quantity b κ₂) : (mul x y).value = x.value * y.value := by
  simp only [mul, make_unit, make_amount, value, QUnit'.mul_factor, Decimal.val_mul]; grind

/-- **Exact quotient**: dimensions divide, units divide, and the quotient of the amounts is split by `split` into a decimal
amount and a factor of the unit, from its value alone: `1 km ÷ 4 h` is `0.25 km/h`, `1 km ÷ 3 min` is `1 km/min×1/3`
(exactly `20 km/h`). Only a zero divisor has no quotient (`divide_divisionByZero`, `divide_ok`). -/
def divide (x : Quantity a κ₁) (y : Quantity b κ₂) : Outcome (Quantity (a.div b)) :=
  if y.amount.val = 0 then .error .divisionByZero else
  let s := split (x.amount.val / y.amount.val)
  .ok (make s.1 ⟨(x.unit.div y.unit).times s.2,
    by simp [QUnit'.times, QUnit'.div, Dimension.div, x.dimension_eq, y.dimension_eq]⟩)

theorem value_zero_iff (y : Quantity b κ₂) : y.value = 0 ↔ y.amount.val = 0 := by
  have hf := Rat.ne_of_gt y.unit.pos
  simp only [value]; constructor
  · intro h; rcases Rat.mul_eq_zero.1 h with h | h; exact h; exact absurd h hf
  · intro h; rw [h]; grind

theorem divide_value {x : Quantity a κ₁} {y : Quantity b κ₂} {r} (h : divide x y = .ok r) :
    r.value * y.value = x.value := by
  unfold divide at h
  split at h
  · cases h
  · rename_i hy
    simp only [Except.ok.injEq] at h; subst h
    have hs := split_val (x.amount.val / y.amount.val)
    have := Rat.ne_of_gt y.unit.pos
    simp only [value, make_unit, make_amount, QUnit'.times, QUnit'.div, QUnit'.mul_factor, QUnit'.inv_factor]
    generalize split (x.amount.val / y.amount.val) = p at *
    obtain ⟨d, f⟩ := p
    simp only at hs ⊢
    have : d.val * f.1 * y.amount.val = x.amount.val := by rw [hs]; grind
    grind

theorem divide_divisionByZero {x : Quantity a κ₁} {y : Quantity b κ₂} :
    divide x y = .error .divisionByZero ↔ y.value = 0 := by
  rw [value_zero_iff]; unfold divide; split <;> simp_all

/-- **A quotient for every divisor but zero**: no other reason. -/
theorem divide_ok {x : Quantity a κ₁} {y : Quantity b κ₂} (h : y.value ≠ 0) : ∃ r, divide x y = .ok r := by
  rw [Ne, value_zero_iff] at h; unfold divide; simp [h]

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
    simp only [value, make_amount, make_unit, Decimal.val_npow, QUnit'.pow]
    rw [Int.ofNat_eq_natCast, Rat.zpow_natCast, Rat.zpow_natCast, rat_mul_pow]
  · rename_i m
    split at h
    · simp at h
    · simp only [Except.ok.injEq] at h; subst h
      have hs := split_val (x.amount.val ^ (m + 1))⁻¹
      show (split (x.amount.val ^ (m + 1))⁻¹).1.val * ((x.unit.factor ^ Int.negSucc m) * (split (x.amount.val ^ (m + 1))⁻¹).2.1)
        = (x.amount.val * x.unit.factor) ^ Int.negSucc m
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
  (make (split x.value).1 (⟨⟨k, (split x.value).2.1, (split x.value).2.2⟩, rfl⟩ : QUnit k)).adopt

theorem normalForm_value (x : Quantity k κ) : x.normalForm.value = x.value := by
  show (split x.value).1.val * (split x.value).2.1 = x.value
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
def ratio (x y : Quantity k κ) : Outcome Decimal :=
  if y.value = 0 then .error .divisionByZero else Decimal.ofRat (x.value / y.value)

theorem ratio_value {x y : Quantity k κ} {r} (h : ratio x y = .ok r) : r.val * y.value = x.value := by
  unfold ratio at h; split at h
  · simp at h
  · rename_i hy
    have hr := Decimal.ofRat_ok_val h
    rw [hr]; grind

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

end Quantity

end Quantity
