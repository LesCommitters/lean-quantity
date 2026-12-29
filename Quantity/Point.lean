module

public import Quantity.Share
import all Init.Util

@[expose] public section
/-!
# Points on scales: temperatures and other affine quantities

A scale has a unit and an origin, a quantity of its dimension: the Celsius scale counts kelvins from `273.15 K`, the
Fahrenheit scale degrees of `5/9 K` from `459.67` of them. A point is an offset on a scale; its **absolute** quantity
is the offset plus the origin. Points are not quantities: two points do not add, a point and a difference do. Proved,
on absolute values (points over quantities, as positions over displacements):

- `difference p q` is the difference of their absolute quantities, whatever their scales (`value_difference`);
- a scale may have a lowest point, for a domain that has one: no point is below it (`lowest_le`); making, moving or
  converting a point below it is `outOfDomain` (the SI temperature scales have none);
- `translate` moves by a quantity (`absolute_translate`), translations compose (`translate_translate`) and the
  difference undoes them (`translate_difference`);
- conversion to another scale keeps the absolute quantity (`convert_absolute`), exactly or not at all
  (`nonTerminating`), or rounded within one step (`convertRounded_within`).
-/

namespace Quantity

/-- **A scale** of a dimension: a unit, an origin, a symbol (`°C`: kelvins from `273.15 K`), and the lowest absolute
quantity a point may have, if the domain has one (the SI temperature scales have none: negative absolute
temperatures exist in physics). -/
structure Scale (k : Dimension) where
  unit : QUnit k
  origin : Quantity k
  symbol : String
  lowest : Option (Quantity k) := none

/-- Whether a scale admits an absolute value (at least its lowest). -/
def Scale.admits (s : Scale k) (v : Rat) : Bool :=
  match s.lowest with
  | none => true
  | some l => decide (l.value ≤ v)

/-- **A point** on a scale: its offset from the scale's origin, with the proof that the scale admits it (at
least its lowest point, where it has one). -/
structure Point (k : Dimension) where
  scale : Scale k
  offset : Quantity k
  admitted : scale.admits (offset.value + scale.origin.value) = true

namespace Point

variable {k : Dimension}

open Quantity

/-- **A point of an offset on a scale**: `outOfDomain` below the scale's lowest, where it has one. -/
def ofOffset? (s : Scale k) (offset : Quantity k) : Outcome (Point k) :=
  if h : s.admits (offset.value + s.origin.value) = true then .ok ⟨s, offset, h⟩ else .error .outOfDomain

/-- A point of an amount on a scale (`30 °C`): `outOfDomain` below the scale's lowest, where it has one. -/
def make? (amount : Decimal) (s : Scale k) : Outcome (Point k) := ofOffset? s (Quantity.make amount s.unit)

/-- A point of an amount the program knows admitted (a constant): panics otherwise (a bug, not an input). -/
def make! (amount : Decimal) (s : Scale k) : Point k :=
  match make? amount s with
  | .ok p => p
  | .error _ => @panic _ ⟨⟨{ s with lowest := none }, Quantity.make amount s.unit, rfl⟩⟩
      s!"{amount} {s.symbol} is below the lowest point of its scale"

/-- **The absolute quantity** of a point: its offset plus its scale's origin (`30 °C` is `303.15 K`). -/
def absolute (p : Point k) : Quantity k := p.offset + p.scale.origin

@[simp] theorem value_absolute (p : Point k) : p.absolute.value = p.offset.value + p.scale.origin.value :=
  value_add ..

/-- **No point is below its scale's lowest.** -/
theorem lowest_le (p : Point k) {l : Quantity k} (h : p.scale.lowest = some l) : l.value ≤ p.absolute.value := by
  have := p.admitted
  simp only [Scale.admits, h, decide_eq_true_eq] at this
  rw [value_absolute]; exact this

/-- The amount of a point on its scale: `nonTerminating` when the offset has no decimal amount in the scale's unit. -/
def amount (p : Point k) : Outcome Decimal := (p.offset.convert p.scale.unit).map (·.amount)

/-- O(1) pointer-fast same-origin check for `Point.difference`. -/
@[inline] def sameOriginFast (s1 s2 : @& Scale k) : Bool :=
  withPtrEq s1 s2 (fun _ => decide (s1.origin.equiv s2.origin)) (by
    intro h; subst h; simp [Quantity.equiv])

/-- **The difference of two points**: a quantity, whatever their scales. -/
@[inline] def difference (p q : @& Point k) : Quantity k :=
  if sameOriginFast p.scale q.scale then p.offset - q.offset
  else (p.offset - q.offset) + (p.scale.origin - q.scale.origin)

@[simp] theorem value_difference (p q : Point k) :
    (difference p q).value = p.absolute.value - q.absolute.value := by
  unfold difference; split
  · rename_i hs
    have hdec : decide (p.scale.origin.equiv q.scale.origin) = true := hs
    have heq : p.scale.origin.equiv q.scale.origin := of_decide_eq_true hdec
    rw [Quantity.equiv] at heq
    simp [heq]; grind
  · simp; grind

/-- **A point moved by a quantity**: `outOfDomain` below the scale's lowest, where it has one. -/
def translate (p : Point k) (by' : Quantity k) : Outcome (Point k) := ofOffset? p.scale (p.offset + by')

theorem ofOffset_ok {s : Scale k} {o : Quantity k} {r : Point k} (h : ofOffset? s o = .ok r) :
    r.scale = s ∧ r.offset = o := by
  unfold ofOffset? at h; split at h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · cases h

theorem absolute_translate {p r : Point k} {d : Quantity k} (h : translate p d = .ok r) :
    r.absolute.value = p.absolute.value + d.value := by
  obtain ⟨h1, h2⟩ := ofOffset_ok h
  rw [value_absolute, value_absolute, h1, h2, value_add]; grind

theorem translate_translate {p r r' s : Point k} {a b : Quantity k} (h1 : translate p a = .ok r)
    (h2 : translate r b = .ok r') (h3 : translate p (a + b) = .ok s) : r'.absolute.value = s.absolute.value := by
  rw [absolute_translate h2, absolute_translate h1, absolute_translate h3, value_add]; grind

/-- Moving a point by a difference reaches the other point (never below the scale's lowest when the scales agree on
it: the other point is above it). -/
theorem translate_difference {p q r : Point k} (h : translate q (difference p q) = .ok r) :
    r.absolute.value = p.absolute.value := by
  rw [absolute_translate h, value_difference]; grind

theorem difference_self (p : Point k) : (difference p p).value = 0 := by rw [value_difference]; grind

@[inline] def sameLowest (s1 s2 : @& Scale k) : Bool :=
  match s1.lowest, s2.lowest with
  | none, _ => true
  | some _, none => false
  | some l1, some l2 =>
    withPtrEq l1 l2 (fun _ => decide (l1.equiv l2)) (by
      intro h; subst h; simp [Quantity.equiv])

private theorem admits_of_sameLowest {s1 s2 : Scale k} {v : Rat}
    (h : sameLowest s1 s2 = true) (ha : s2.admits v = true) : s1.admits v = true := by
  unfold sameLowest at h
  unfold Scale.admits at ha ⊢
  cases h1 : s1.lowest with
  | none => rfl
  | some l1 =>
    cases h2 : s2.lowest with
    | none => simp [h1, h2] at h
    | some l2 =>
      simp only [h1, h2] at h ha ⊢
      have heq : l1.equiv l2 := of_decide_eq_true h
      rw [Quantity.equiv] at heq; rw [heq]; exact ha

@[inline] def sameUnitFast (u1 u2 : @& QUnit') : Bool :=
  withPtrEq u1 u2 (fun _ => u1 == u2) (by intro h; subst h; simp)

theorem sameUnitFast_eq {u1 u2 : QUnit'} (h : sameUnitFast u1 u2 = true) : u1 = u2 := by
  have hbeq : (u1 == u2) = true := h
  exact beq_iff_eq.mp hbeq

/-- **Converts to another scale**, exactly: `nonTerminating` when the offset has no decimal amount there,
`outOfDomain` below the other scale's lowest. -/
def convert (p : @& Point k) (s : @& Scale k) : Outcome (Point k) :=
  if hlow : sameLowest s p.scale = true then
    if hsu : sameUnitFast s.origin.unit s.unit.1 = true then
      match haff : Quantity.affineConvertSmall5? p.offset p.scale.origin s.origin s.unit (sameUnitFast_eq hsu) with
      | some off =>
        .ok ⟨s, off, by
          rw [Quantity.affineConvertSmall5?_value haff]
          exact admits_of_sameLowest hlow p.admitted⟩
      | none =>
        match hconv : p.absolute.convert s.unit with
        | .error e => .error e
        | .ok absS =>
          let off := absS - s.origin
          .ok ⟨s, off, by
            have hval : off.value + s.origin.value = p.offset.value + p.scale.origin.value := by
              have hc := (convert_value hconv).1
              simp only [off, value_sub, hc, value_absolute]; grind
            rw [hval]
            exact admits_of_sameLowest hlow p.admitted⟩
    else
      match hconv : (p.absolute - s.origin).convert s.unit with
      | .error e => .error e
      | .ok off =>
        .ok ⟨s, off, by
          have hval : off.value + s.origin.value = p.offset.value + p.scale.origin.value := by
            have hc := (convert_value hconv).1
            simp only [hc, value_sub, value_absolute]; grind
          rw [hval]
          exact admits_of_sameLowest hlow p.admitted⟩
  else if s.origin.unit == s.unit.1 then
    (p.absolute.convert s.unit).bind fun absS => ofOffset? s (absS - s.origin)
  else
    ((p.absolute - s.origin).convert s.unit).bind (ofOffset? s ·)

theorem convert_absolute {p r : Point k} {s : Scale k} (h : p.convert s = .ok r) :
    r.absolute.value = p.absolute.value ∧ r.scale = s := by
  unfold convert at h
  split at h
  · split at h
    · split at h
      · rename_i off haff
        simp only [Except.ok.injEq] at h; subst h
        refine ⟨?_, rfl⟩
        simp only [value_absolute]
        exact Quantity.affineConvertSmall5?_value haff
      · split at h
        · cases h
        · rename_i absS hconv
          simp only [Except.ok.injEq] at h; subst h
          have hc := (convert_value hconv).1
          refine ⟨?_, rfl⟩
          simp only [value_absolute, value_sub, hc]; grind
    · split at h
      · cases h
      · rename_i off hconv
        simp only [Except.ok.injEq] at h; subst h
        have hc := (convert_value hconv).1
        refine ⟨?_, rfl⟩
        simp only [value_absolute, hc, value_sub]; grind
  · split at h
    · cases e : p.absolute.convert s.unit with
      | error _ => rw [e] at h; cases h
      | ok absS =>
        rw [e] at h
        obtain ⟨h1, h2⟩ := ofOffset_ok h
        have := (convert_value e).1
        refine ⟨?_, h1⟩
        rw [value_absolute, h1, h2, value_sub, this]; grind
    · cases e : (p.absolute - s.origin).convert s.unit with
      | error _ => rw [e] at h; cases h
      | ok o =>
        rw [e] at h
        obtain ⟨h1, h2⟩ := ofOffset_ok h
        have := (convert_value e).1
        refine ⟨?_, h1⟩
        rw [value_absolute, h1, h2]
        rw [this, value_sub]; grind

/-- Converts to another scale, rounding the amount to `decimals` decimals: `outOfDomain` when the rounded point
falls below the scale's lowest (`-459.67 °F` rounded to `-460 °F`). -/
def convertRounded (p : Point k) (s : Scale k) (decimals : Nat) (mode : RoundingMode) : Outcome (Point k) :=
  if decimals > Quantity.maxScale then .error .outOfRange else
  ofOffset? s ((p.absolute - s.origin).convertRoundedWithin s.unit decimals mode)

theorem convertRounded_within {p r : Point k} {s : Scale k} {decimals : Nat} {mode : RoundingMode}
    (h : p.convertRounded s decimals mode = .ok r) :
    r.absolute.value - p.absolute.value < s.unit.1.factor / (10 : Rat) ^ decimals ∧
    p.absolute.value - r.absolute.value < s.unit.1.factor / (10 : Rat) ^ decimals := by
  unfold convertRounded at h; split at h
  · cases h
  obtain ⟨h1, h2⟩ := ofOffset_ok h
  have := Quantity.convertRounded_within (p.absolute - s.origin) s.unit decimals mode
  simp only [value_absolute, value_sub] at this ⊢
  rw [h1, h2]
  constructor <;> grind

/-- Equal points: the same absolute quantity. -/
def equiv (p q : Point k) : Prop := p.absolute.value = q.absolute.value
instance (p q : Point k) : Decidable (equiv p q) := inferInstanceAs (Decidable (_ = _))
instance : BEq (Point k) := ⟨fun p q => decide (equiv p q)⟩
instance : LT (Point k) := ⟨fun p q => p.absolute.value < q.absolute.value⟩
instance : LE (Point k) := ⟨fun p q => p.absolute.value ≤ q.absolute.value⟩
instance (p q : Point k) : Decidable (p < q) := inferInstanceAs (Decidable (p.absolute.value < q.absolute.value))
instance (p q : Point k) : Decidable (p ≤ q) := inferInstanceAs (Decidable (p.absolute.value ≤ q.absolute.value))
instance : Hashable (Point k) := ⟨fun p => hash p.absolute⟩

/-- A point as text: its amount and its scale's symbol (`30 °C`), or the offset when it has no decimal amount. -/
def format (p : Point k) : String :=
  match p.amount with
  | .ok a => s!"{a} {p.scale.symbol}"
  | .error _ => s!"0 {p.scale.symbol} + {p.offset.amount} {p.offset.unit}"

instance : ToString (Point k) := ⟨format⟩

end Point

end Quantity
