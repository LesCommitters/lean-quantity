module

public import Quantity.Level
public import Quantity.Tree
public import Std.Data.HashMap

@[expose] public section
/-!
# Codecs: writing and reading quantities as text

The digit layer is proved (`digitsVal_natDigits`, `ungroup_group`, `readPlain_writePlain`): every notation reads back
the amount it writes. The full texts (units, layouts, reading options) are checked by `#guard` tables.
-/

namespace Quantity

/-! ## Digits -/

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)
def charDigit (c : Char) : Nat := c.toNat - 48

/-- The decimal digits of a natural, most significant first (`0` is `"0"`). -/
def natDigits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else natDigits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

/-- The value of a list of digits. -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun acc c => acc * 10 + charDigit c) 0

theorem digitsVal_append (a b : List Char) : digitsVal (a ++ b) = digitsVal a * 10 ^ b.length + digitsVal b := by
  unfold digitsVal
  suffices ∀ (acc : Nat) (b : List Char), b.foldl (fun acc c => acc * 10 + charDigit c) acc =
      acc * 10 ^ b.length + b.foldl (fun acc c => acc * 10 + charDigit c) 0 by
    rw [List.foldl_append, this]
  intro acc b
  induction b generalizing acc with
  | nil => simp
  | cons c b ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 10 + charDigit c), Nat.pow_succ]
    grind

theorem digitChar_spec : ∀ d, d < 10 → charDigit (digitChar d) = d ∧ (digitChar d).isDigit := by decide

theorem charDigit_digitChar {d : Nat} (h : d < 10) : charDigit (digitChar d) = d := (digitChar_spec d h).1
theorem isDigit_digitChar {d : Nat} (h : d < 10) : (digitChar d).isDigit := (digitChar_spec d h).2

/-- **Digits read back**: `natDigits` writes, `digitsVal` reads. -/
theorem digitsVal_natDigits (n : Nat) : digitsVal (natDigits n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natDigits]; split
    · rename_i h; simp [digitsVal, charDigit_digitChar h]
    · rename_i h
      rw [digitsVal_append, ih (n / 10) (by omega)]
      simp [digitsVal, charDigit_digitChar (show n % 10 < 10 by omega)] <;> omega

theorem natDigits_digits (n : Nat) : ∀ c ∈ natDigits n, c.isDigit := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natDigits]; split
    · rename_i h; simp [isDigit_digitChar h]
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · subst hc; exact isDigit_digitChar (by omega)

theorem natDigits_length {n k : Nat} (hk : 1 ≤ k) (h : n < 10 ^ k) : (natDigits n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [natDigits]; split
    · simp
    · rename_i hn
      simp only [List.length_append, List.length_singleton]
      have hk' : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at h; omega
        · omega
      have := ih hk' (show n / 10 < 10 ^ k by rw [Nat.pow_succ] at h; omega)
      omega

/-- Digits padded with zeros on the left to `k`. -/
def padDigits (k : Nat) (cs : List Char) : List Char := List.replicate (k - cs.length) '0' ++ cs

theorem digitsVal_zeros (k : Nat) : digitsVal (List.replicate k '0') = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', digitsVal_append, ih]; simp [digitsVal, charDigit]

theorem digitsVal_pad (k : Nat) (cs : List Char) : digitsVal (padDigits k cs) = digitsVal cs := by
  unfold padDigits; rw [digitsVal_append, digitsVal_zeros]; simp

theorem pad_length {k : Nat} {cs : List Char} (h : cs.length ≤ k) : (padDigits k cs).length = k := by
  simp [padDigits]; omega

/-! ## Grouping marks -/

/-- The grouping of integer digits: by three (`1,234,567`) or Indian (`12,34,567`: three, then two). -/
inductive Grouping where
  | thousands
  | indian
  deriving DecidableEq, Repr

/-- Marks inserted into reversed digits: `size` digits, then `next` at a time. -/
def markRev (g : Char) (size next : Nat) (_hs : 0 < size) (hn : 0 < next) (xs : List Char) : List Char :=
  if xs.length ≤ size then xs else xs.take size ++ g :: markRev g next next hn hn (xs.drop size)
termination_by xs.length
decreasing_by simp; omega

/-- **Digits in groups** separated by `g`. -/
def group (g : Char) (grouping : Grouping) (ds : List Char) : List Char :=
  (markRev g 3 (match grouping with | .thousands => 3 | .indian => 2) (by decide)
    (by cases grouping <;> decide) ds.reverse).reverse

theorem markRev_filter (g : Char) (size next : Nat) (hs : 0 < size) (hn : 0 < next) (xs : List Char)
    (hg : g ∉ xs) : (markRev g size next hs hn xs).filter (· != g) = xs := by
  fun_induction markRev g size next hs hn xs
  · exact List.filter_eq_self.2 (fun c hc => by simp; rintro rfl; exact hg hc)
  · rename_i sz _ xs _ ih
    have hd : g ∉ List.drop sz xs := fun h => hg (List.mem_of_mem_drop h)
    have ht : ∀ c ∈ List.take sz xs, (c != g) = true := fun c hc => by
      simp; rintro rfl; exact hg (List.mem_of_mem_take hc)
    simp only [List.filter_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_eq_self.2 ht, ih hd, List.take_append_drop]


theorem markRev_mem {g : Char} {size next : Nat} {hs : 0 < size} {hn : 0 < next} {xs : List Char} {c : Char}
    (h : c ∈ markRev g size next hs hn xs) : c ∈ xs ∨ c = g := by
  fun_induction markRev g size next hs hn xs
  · exact .inl h
  · rename_i sz _ xs _ ih
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr h
    · rcases ih h with h | h
      · exact .inl (List.mem_of_mem_drop h)
      · exact .inr h

/-- **Group marks taken out give the digits back.** -/
theorem ungroup_group (g : Char) (grouping : Grouping) (ds : List Char) (hg : g ∉ ds) :
    (group g grouping ds).filter (· != g) = ds := by
  unfold group
  rw [List.filter_reverse, markRev_filter _ _ _ _ _ _ (by simpa using hg), List.reverse_reverse]

theorem group_mem {g : Char} {grouping : Grouping} {ds : List Char} {c : Char} (h : c ∈ group g grouping ds) :
    c ∈ ds ∨ c = g := by
  unfold group at h
  rcases markRev_mem (List.mem_reverse.1 h) with h | h
  · exact .inl (List.mem_reverse.1 h)
  · exact .inr h

/-! ## Amounts -/

/-- The integer digits of an amount, grouped when the notation groups. -/
def intText (grp : Option Char) (grouping : Grouping) (q : Nat) : List Char :=
  match grp with
  | none => natDigits q
  | some g => group g grouping (natDigits q)

/-- **An amount `m / 10^e` as text**: a minus, the integer digits (grouped), the decimal mark and `e` decimals. -/
def writePlain (dec : Char) (grp : Option Char) (grouping : Grouping) (m : Int) (e : Nat) : List Char :=
  let a := m.natAbs
  (if m < 0 then ['-'] else []) ++ intText grp grouping (a / 10 ^ e) ++
    (if e = 0 then [] else dec :: padDigits e (natDigits (a % 10 ^ e)))

/-- Text cut at the first `c`: before it, and after it if it is there. -/
def cutAt (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs => if x = c then ([], some xs) else ((x :: (cutAt c xs).1), (cutAt c xs).2)

theorem cutAt_found {c : Char} {A B : List Char} (h : c ∉ A) : cutAt c (A ++ c :: B) = (A, some B) := by
  induction A with
  | nil => simp [cutAt]
  | cons a A ih =>
    simp only [List.mem_cons, not_or] at h
    simp [cutAt, Ne.symm h.1, ih h.2]

theorem cutAt_none {c : Char} {A : List Char} (h : c ∉ A) : cutAt c A = (A, none) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.mem_cons, not_or] at h
    simp [cutAt, Ne.symm h.1, ih h.2]

/-- Group marks taken out, when the notation has them. -/
def ungroupBy (grp : Option Char) (cs : List Char) : List Char :=
  match grp with
  | none => cs
  | some g => cs.filter (· != g)

/-- **An amount read**: a minus, digits with group marks, the decimal mark and digits. -/
def readBody (dec : Char) (grp : Option Char) (neg : Bool) (body : List Char) : Option Rat :=
  let cut := cutAt dec body
  let ip := ungroupBy grp cut.1
  let sign : Rat := if neg then -1 else 1
  if ip.isEmpty || !ip.all Char.isDigit then none else
  match cut.2 with
  | none => some (sign * digitsVal ip)
  | some fp =>
    if fp.isEmpty || !fp.all Char.isDigit then none
    else some (sign * ((digitsVal ip : Rat) + (digitsVal fp : Rat) / (10 : Rat) ^ fp.length))

def readPlain (dec : Char) (grp : Option Char) : List Char → Option Rat
  | '-' :: r => readBody dec grp true r
  | r => readBody dec grp false r

/-- A notation's marks are fit to read back: the decimal mark and the group mark are not digits, not the minus, and
differ. -/
def marksFit (dec : Char) (grp : Option Char) : Prop :=
  dec.isDigit = false ∧ dec ≠ '-' ∧ ∀ g, grp = some g → g.isDigit = false ∧ g ≠ '-' ∧ g ≠ dec

theorem intText_mem {grp : Option Char} {grouping : Grouping} {q : Nat} {c : Char} (h : c ∈ intText grp grouping q) :
    c.isDigit ∨ grp = some c := by
  unfold intText at h
  split at h
  · exact .inl (natDigits_digits q c h)
  · rcases group_mem h with h | h
    · exact .inl (natDigits_digits q c h)
    · subst h; exact .inr rfl

theorem intText_ungroup (grp : Option Char) (grouping : Grouping) (q : Nat) (hg : ∀ g, grp = some g → g.isDigit = false) :
    ungroupBy grp (intText grp grouping q) = natDigits q := by
  cases grp with
  | none => rfl
  | some g =>
    simp only [intText, ungroupBy]
    exact ungroup_group g grouping _ (fun h => by have := natDigits_digits q g h; simp [hg g rfl] at this)

/-- **Every notation reads back the amount it writes**: `readPlain ∘ writePlain` is the value `m / 10^e`. -/
theorem readPlain_writePlain {dec : Char} {grp : Option Char} (grouping : Grouping) (hf : marksFit dec grp) (m : Int)
    (e : Nat) : readPlain dec grp (writePlain dec grp grouping m e) = some ((m : Rat) / (10 : Rat) ^ e) := by
  obtain ⟨hd, hdm, hg⟩ := hf
  have hdI : dec ∉ intText grp grouping (m.natAbs / 10 ^ e) := fun h => by
    rcases intText_mem h with h | h
    · simp [hd] at h
    · exact (hg dec h).2.2 rfl
  have hmI : '-' ∉ intText grp grouping (m.natAbs / 10 ^ e) := fun h => by
    rcases intText_mem h with h | h
    · simp at h
    · exact (hg _ h).2.1 rfl
  generalize hT : intText grp grouping (m.natAbs / 10 ^ e) = T at hdI hmI
  have hT' := intText_ungroup grp grouping (m.natAbs / 10 ^ e) (fun g h => (hg g h).1)
  rw [hT] at hT'
  have hq : 0 < (natDigits (m.natAbs / 10 ^ e)).length := by
    rw [natDigits]; split <;> simp
  have hdig : ∀ c ∈ natDigits (m.natAbs / 10 ^ e), c.isDigit := natDigits_digits _
  have hr : m.natAbs % 10 ^ e < 10 ^ e := Nat.mod_lt _ (Nat.pow_pos (by decide))
  -- the body: integer digits, then the decimals
  have hbody : ∀ neg : Bool, readBody dec grp neg
      (T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e)))) =
      some ((if neg then -1 else 1) * (((m.natAbs / 10 ^ e : Nat) : Rat) +
        ((m.natAbs % 10 ^ e : Nat) : Rat) / (10 : Rat) ^ e)) := by
    intro neg
    unfold readBody
    split
    · rename_i he
      subst he
      simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one] at *
      simp only [List.append_nil, cutAt_none hdI, hT']
      have : ¬ ((natDigits m.natAbs).isEmpty || !(natDigits m.natAbs).all Char.isDigit) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_false]
        intro h; rcases h with h | ⟨c, hc, h⟩
        · simp [h] at hq
        · simp [hdig c hc] at h
      simp only [this]
      simp [digitsVal_natDigits, Rat.div_def, Rat.add_zero]
    · rename_i he
      simp only [cutAt_found hdI, hT']
      have hlen := pad_length (natDigits_length (show 1 ≤ e by omega) hr)
      have hpd : ∀ c ∈ padDigits e (natDigits (m.natAbs % 10 ^ e)), c.isDigit := by
        intro c hc; unfold padDigits at hc
        simp only [List.mem_append, List.mem_replicate] at hc
        rcases hc with ⟨-, rfl⟩ | hc
        · decide
        · exact natDigits_digits _ c hc
      have h1 : ¬ ((natDigits (m.natAbs / 10 ^ e)).isEmpty || !(natDigits (m.natAbs / 10 ^ e)).all Char.isDigit) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_false]
        intro h; rcases h with h | ⟨c, hc, h⟩
        · simp [h] at hq
        · simp [hdig c hc] at h
      have h2 : ¬ ((padDigits e (natDigits (m.natAbs % 10 ^ e))).isEmpty ||
          !(padDigits e (natDigits (m.natAbs % 10 ^ e))).all Char.isDigit) = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_false]
        intro h; rcases h with h | ⟨c, hc, h⟩
        · have := congrArg List.length h; rw [hlen] at this; simp at this; omega
        · simp [hpd c hc] at h
      simp only [h1, h2, hlen, digitsVal_pad, digitsVal_natDigits]
      simp
  have ha : ((m.natAbs / 10 ^ e : Nat) : Rat) + ((m.natAbs % 10 ^ e : Nat) : Rat) / (10 : Rat) ^ e =
      (m.natAbs : Rat) / (10 : Rat) ^ e := by
    have e1 : ((m.natAbs : Nat) : Rat) = ((10 ^ e * (m.natAbs / 10 ^ e) + m.natAbs % 10 ^ e : Nat) : Rat) := by
      rw [Nat.div_add_mod]
    rw [e1]; push_cast
    have := ten_pow_ne e; grind
  unfold writePlain; dsimp only; rw [hT]
  split
  · rename_i hm
    simp only [List.cons_append, List.nil_append]
    rw [readPlain, hbody true, ha]
    have : ((m.natAbs : Int) : Rat) = -(m : Rat) := by
      have : (m.natAbs : Int) = -m := by omega
      rw [this]; push_cast; rfl
    simp only [Option.some.injEq, ↓reduceIte]
    rw [show ((m.natAbs : Nat) : Rat) = ((m.natAbs : Int) : Rat) from rfl, this]; grind
  · rename_i hm
    simp only [List.nil_append]
    have hne : ∀ r, T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e))) ≠ '-' :: r := by
      intro r h
      cases T with
      | nil =>
        split at h
        · simp at h
        · simp only [List.nil_append, List.cons.injEq] at h; exact hdm h.1
      | cons c T => simp only [List.cons_append, List.cons.injEq] at h; exact hmI (by simp [h.1])
    have : readPlain dec grp (T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e)))) =
        readBody dec grp false (T ++ (if e = 0 then [] else dec :: padDigits e (natDigits (m.natAbs % 10 ^ e)))) := by
      unfold readPlain; split
      · rename_i r h; exact absurd h (hne r)
      · rfl
    rw [this, hbody false, ha]
    have : ((m.natAbs : Int) : Rat) = (m : Rat) := by
      have : (m.natAbs : Int) = m := by omega
      rw [this]
    simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
    rw [show ((m.natAbs : Nat) : Rat) = ((m.natAbs : Int) : Rat) from rfl, this]; grind


/-! ## Notations and readings -/

inductive Position where
  | after
  | before
  deriving DecidableEq, Repr

inductive Negative where
  | minus
  | parentheses
  deriving DecidableEq, Repr

/-- The unit a codec writes: as given, the base unit of the dimension, the compact one, or a chosen symbol per
dimension (keyed by the dimension's normal form). -/
inductive UnitChoice where
  | base
  | compact
  /-- per dimension (its normal form), the units it is written in: one, or a ladder chosen by magnitude (D73) -/
  | preferred (symbols : List (String × List String))
  deriving DecidableEq

/-- Decimals beyond the precision, on reading: kept, refused or rounded. -/
inductive Excess where
  | keep
  | reject
  | round
  deriving DecidableEq, Repr

/-- **How many decimals are written**: rounded to `scale` by `mode`, trailing zeros dropped down to `minimum`. -/
structure Precision where
  /-- decimals (negative: tens, hundreds); none with significant digits -/
  scale : Option Int := none
  /-- significant digits instead of a scale (quantity-spec D77): each amount's scale is its own -/
  significant : Option Nat := none
  mode : RoundingMode
  minimum : Option Nat := none
  deriving DecidableEq

/-- **What a codec reads** beyond what it writes. -/
structure Reading where
  excessDecimals : Excess := .keep
  scientific : Bool := true
  timesTen : Bool := true
  plus : Bool := true
  unicodeMinus : Bool := true
  bareFraction : Bool := true
  trailingPoint : Bool := false
  leadingZeros : Bool := true
  extraSpace : Bool := true
  attachedUnit : Bool := true
  lookalikes : Bool := true
  ungrouped : Bool := true
  unitless : Bool := true
  unitBefore : Bool := true
  parentheses : Bool := false
  anyCase : Bool := false
  compound : Bool := false
  fractions : Bool := false
  spaceProduct : Bool := false
  maximumExponent : Nat := 10000
  maximumLength : Nat := 16384
  deriving DecidableEq

/-- Reads what people type. -/
def Reading.lenient : Reading := {}
/-- Reads only what the codec writes, refusing excess decimals. -/
def Reading.strict : Reading :=
  { excessDecimals := .reject, scientific := false, timesTen := false, plus := false, unicodeMinus := false,
    bareFraction := false, leadingZeros := false, extraSpace := false, attachedUnit := false, lookalikes := false,
    ungrouped := false, unitBefore := false }

def nbsp : Char := Char.ofNat 0xA0
def nnbsp : Char := Char.ofNat 0x202F
def thinSpace : Char := Char.ofNat 0x2009
def spaceMarks : List Char := [' ', nbsp, nnbsp, thinSpace]
def groupMarks : List Char := spaceMarks ++ ['.', ',', '\'', '’']
def unitSpaces : List String := ["", " ", String.singleton nbsp, String.singleton nnbsp]
def isSpaceC (c : Char) : Bool := c == '\t' || c == '\n' || c == '\r' || spaceMarks.contains c

/-- **A notation**: marks, grouping, layout, precision, unit choice, reading. -/
structure Notation where
  decimal : Char := '.'
  group : Option Char := none
  grouping : Grouping := .thousands
  space : String := " "
  position : Position := .after
  negative : Negative := .minus
  precision : Option Precision := none
  precisionBy : List (String × Precision) := []
  unit : UnitChoice := .base
  /-- amounts with no finite decimal written as fractions, where no precision rounds them (TW24) -/
  fractions : Bool := false
  /-- the dimensions (normal forms) whose amounts are written as fractions, whatever the notation's precision -/
  fractionsBy : List String := []
  read : Reading := Reading.lenient
  deriving DecidableEq

namespace Notation
/-- `1,234,567.5` -/
def en : Notation := { group := some ',' }
/-- `1 234 567,5`, grouped with a narrow no-break space -/
def fr : Notation := { decimal := ',', group := some nnbsp }
/-- `1.234.567,5` -/
def de : Notation := { decimal := ',', group := some '.' }
/-- `1'234'567.5` -/
def ch : Notation := { group := some '\'' }
/-- `1 234 567.5`, grouped with a thin space, as the SI recommends -/
def si : Notation := { group := some thinSpace }
/-- `12,34,567.5`, Indian grouping -/
def india : Notation := { group := some ',', grouping := .indian }

/-- The precision a notation writes a dimension with. -/
def precisionFor (n : Notation) (k : Dimension) : Option Precision :=
  match n.precisionBy.lookup k.print with
  | some p => some p
  | none => if n.fractionsBy.contains k.print then none else n.precision

/-- Whether amounts of a dimension with no finite decimal are written as fractions (D79). -/
def fractionsFor (n : Notation) (k : Dimension) : Bool :=
  (n.precisionBy.lookup k.print).isNone && (n.fractionsBy.contains k.print || (n.precision.isNone && n.fractions))

/-- Whether the notation writes fractions for some dimension: then it reads them. -/
def writesFractions (n : Notation) : Bool := n.fractions || !n.fractionsBy.isEmpty

/-- The marks are fit to read back (`readPlain_writePlain`). -/
theorem marksFit_of_check {n : Notation} (hd : n.decimal = '.' ∨ n.decimal = ',')
    (hg : ∀ g, n.group = some g → g ∈ groupMarks ∧ g ≠ n.decimal) : marksFit n.decimal n.group := by
  refine ⟨by rcases hd with h | h <;> rw [h] <;> decide, by rcases hd with h | h <;> rw [h] <;> decide, ?_⟩
  intro g h
  obtain ⟨h1, h2⟩ := hg g h
  have : ∀ c ∈ groupMarks, c.isDigit = false ∧ c ≠ '-' := by decide
  exact ⟨(this g h1).1, (this g h1).2, h2⟩
end Notation

def caseCollision (v : Vocabulary) : Option String :=
  let syms := v.jargon.map (·.1)
  syms.find? fun a => syms.any fun b => a != b && a.toLower == b.toLower

/-- **Preferred units that start plainly**: none starts with a character of numbers (`numberChar`). Written next to
the amount, `1/s` would read as more of it (`5 1/s` with spaces as group marks, `51/s` with no space):
write `s^-1`. -/
def preferredPlain (n : Notation) : Bool :=
  match n.unit with
  | .preferred syms => syms.all fun x => x.2.all fun t => match t.toList.head? with | some c => !numberChar c | none => false
  | _ => true

/-- **The checks of a codec**: preferred units starting plainly first, then marks, spaces, precisions, preferred
units, case collisions. -/
def Codec.check (v : Vocabulary) (n : Notation) : Except String Unit := do
  if !preferredPlain n then throw "Invalid Codec: a preferred unit starts like a number; write `s^-1`, not `1/s`"
  let fail (m : String) : Except String Unit := throw s!"Invalid Codec: {m}"
  if n.decimal != '.' && n.decimal != ',' then fail s!"invalid decimal separator {n.decimal}"
  if let some g := n.group then
    if !groupMarks.contains g then fail s!"invalid group separator {g}"
    if g == n.decimal then fail s!"the group and decimal separators are both {g}"
  if !unitSpaces.contains n.space then fail s!"invalid space {n.space}"
  let checkPrecision (p : Precision) : Except String Unit := do
    match p.scale, p.significant with
    | some _, some _ => fail "a precision of both a scale and significant digits"
    | none, none => fail "a precision of neither a scale nor significant digits"
    | none, some 0 => fail "a precision of zero significant digits"
    | none, some _ => if p.minimum.isSome then fail "a minimum of decimals with significant digits"
    | some s, none => match p.minimum with
      | some m => if (m : Int) > s then fail s!"the minimum number of decimals {m} must be at most {s}" else pure ()
      | none => pure ()
  if let some p := n.precision then checkPrecision p
  for (key, p) in n.precisionBy do
    if key != "1" && (Dimension.parse key).map Dimension.print != some key then fail s!"invalid dimension {key} in precision"
    checkPrecision p
  if let .preferred syms := n.unit then
    for (key, ts) in syms do
      if ts.isEmpty then fail s!"no unit for {key}"
      if ts.eraseDups.length != ts.length then fail s!"a unit listed twice for {key}"
      for sym in ts do
        match v.parseUnit sym with
        | none => fail s!"unknown unit {sym}"
        | some u => if u.dimension.print != key then fail s!"{sym} is not a unit of {key}"
  for key in n.fractionsBy do
    if key != "1" && (Dimension.parse key).map Dimension.print != some key then fail s!"invalid dimension {key} in fractions"
  if n.read.anyCase then
    if let some c := caseCollision v then fail s!"units are read in any case, but {c} differs from another only by case"
  pure ()

/-- **A codec**: a vocabulary and a notation, with the proof that they pass the checks (`Codec.check`), so a codec
built by hand cannot write `1.5 m` as `155 m` (a digit for a decimal mark) or use one mark for two things. -/
structure Codec where
  vocabulary : Vocabulary
  style : Notation
  checked : (Codec.check vocabulary style).toBool = true

/-- **Every codec's preferred units start plainly**, however it was built: the proof it carries says so. -/
theorem Codec.check_preferredPlain {v : Vocabulary} {n : Notation} (h : (Codec.check v n).toBool = true) :
    preferredPlain n = true := by
  unfold Codec.check at h
  cases hp : preferredPlain n
  · simp [hp] at h; cases h
  · rfl

/-- The plain codec of no symbol: the default notation passes the checks. -/
def Codec.empty : Codec := ⟨Vocabulary.empty, {}, by decide⟩
instance : Inhabited Codec := ⟨Codec.empty⟩

/-- **A codec, checked**: marks, spaces, precisions, preferred units, case collisions. -/
def codec (v : Vocabulary) (n : Notation) : Except String Codec :=
  match h : Codec.check v n with
  | .ok _ => .ok ⟨v, n, by simp [h, Except.toBool]⟩
  | .error m => .error m

/-! ## Writing -/

/-- The text of a unit: its first symbol, symbols before dimension names. -/
def tokenOf (v : Vocabulary) (u : QUnit') : Option String :=
  let syms := v.symbolsOf u
  (syms.find? (!v.bases.contains ·)).or syms.head?

/-- The largest power of ten of a vocabulary's units. -/
def largestPower (v : Vocabulary) : Nat := v.jargon.foldl (fun a e => max a (floorLog 10 (by decide) e.2.factor).natAbs) 0

def qerr (text m : String) : String := s!"Invalid Quantity: {m} in \"{text}\""

/-! ## Reading: every parse, each with the flags it uses

A text is read with every production of the grammar, each parse keeping the reading flags it uses; the parses the
codec's reading allows decide the value. A text no parse admits, or admits only with flags the codec does not set,
is refused, and the refusal names why: the first flag that the closest parse needs, or a structural reason. Every
parse is kept, so a text with two readings of different values is refused as ambiguous rather than read by a guess
(quantity-spec D66, text.md 5). -/

/-- **A reading flag**: what a text uses beyond what the codec writes, in the order a refusal names the first. -/
inductive ReadFlag where
  | scientific | timesTen | plus | unicodeMinus | bareFraction | trailingPoint | leadingZeros | extraSpace
  | attachedUnit | lookalikes | ungrouped | unitless | unitBefore | parentheses | anyCase | compound | fractions
  | spaceProduct
  deriving DecidableEq, Repr, Inhabited

namespace ReadFlag
/-- Every flag, in the order a refusal names the first one a text needs. -/
def all : List ReadFlag :=
  [scientific, timesTen, plus, unicodeMinus, bareFraction, trailingPoint, leadingZeros, extraSpace, attachedUnit,
   lookalikes, ungrouped, unitless, unitBefore, parentheses, anyCase, compound, fractions, spaceProduct]

/-- The flag's name, as the reading options spell it. -/
def name : ReadFlag → String
  | scientific => "scientific" | timesTen => "timesTen" | plus => "plus" | unicodeMinus => "unicodeMinus"
  | bareFraction => "bareFraction" | trailingPoint => "trailingPoint" | leadingZeros => "leadingZeros"
  | extraSpace => "extraSpace" | attachedUnit => "attachedUnit" | lookalikes => "lookalikes"
  | ungrouped => "ungrouped" | unitless => "unitless" | unitBefore => "unitBefore" | parentheses => "parentheses"
  | anyCase => "anyCase" | compound => "compound" | fractions => "fractions" | spaceProduct => "spaceProduct"

/-- Whether a reading sets the flag. -/
def setIn (r : Reading) : ReadFlag → Bool
  | scientific => r.scientific | timesTen => r.timesTen | plus => r.plus | unicodeMinus => r.unicodeMinus
  | bareFraction => r.bareFraction | trailingPoint => r.trailingPoint | leadingZeros => r.leadingZeros
  | extraSpace => r.extraSpace | attachedUnit => r.attachedUnit | lookalikes => r.lookalikes
  | ungrouped => r.ungrouped | unitless => r.unitless | unitBefore => r.unitBefore | parentheses => r.parentheses
  | anyCase => r.anyCase | compound => r.compound | fractions => r.fractions | spaceProduct => r.spaceProduct
end ReadFlag

/-- **Why a text is refused**: a flag the codec's reading does not set (the first the closest parse needs), or a
reason of the text itself. -/
inductive ReadReason where
  /-- the text needs a flag the codec does not set -/
  | needs (flag : ReadFlag)
  /-- longer than the reading's maximum, or an exponent or a unit's power past its bounds -/
  | range
  | zeroDenominator
  /-- a whole part before a fraction of one or more, or of zero -/
  | improperFraction
  /-- a compound whose parts are of two dimensions, or not decreasing, or a part of one unit before or more -/
  | compoundOrder
  /-- more decimals than the codec's precision, which it rejects -/
  | excessDecimals
  | syntax
  | unknownSymbol
  /-- a unit alone -/
  | noAmount
  /-- digits of another script -/
  | digits
  /-- two parses of different values -/
  | ambiguous
  deriving DecidableEq, Repr, Inhabited

/-- The reason's name, as the specification names it (`syntax`, `unknownSymbol`, a flag's name). -/
def ReadReason.name : ReadReason → String
  | .needs f => f.name | .range => "range" | .zeroDenominator => "zeroDenominator"
  | .improperFraction => "improperFraction" | .compoundOrder => "compoundOrder" | .excessDecimals => "excessDecimals"
  | .syntax => "syntax" | .unknownSymbol => "unknownSymbol" | .noAmount => "noAmount" | .digits => "digits"
  | .ambiguous => "ambiguous"

instance : ToString ReadReason := ⟨ReadReason.name⟩

namespace Reader

/-- White space: the space separators and the tab. -/
def ws (c : Char) : Bool :=
  c.val == 0x20 || c.val == 0xA0 || c.val == 0x1680 || (0x2000 ≤ c.val && c.val ≤ 0x200A) || c.val == 0x202F ||
    c.val == 0x205F || c.val == 0x3000 || c.val == 9

def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.val.toNat && c.val.toNat ≤ hi

/-- The decimal digits (Nd) of every script, the ASCII ones included. -/
def ndRanges : List (Nat × Nat) :=
  [(0x30, 0x39), (0x660, 0x669), (0x6F0, 0x6F9), (0x7C0, 0x7C9), (0x966, 0x96F), (0x9E6, 0x9EF), (0xA66, 0xA6F),
   (0xAE6, 0xAEF), (0xB66, 0xB6F), (0xBE6, 0xBEF), (0xC66, 0xC6F), (0xCE6, 0xCEF), (0xD66, 0xD6F), (0xDE6, 0xDEF),
   (0xE50, 0xE59), (0xED0, 0xED9), (0xF20, 0xF29), (0x1040, 0x1049), (0x1090, 0x1099), (0x17E0, 0x17E9),
   (0x1810, 0x1819), (0x1946, 0x194F), (0x19D0, 0x19D9), (0x1A80, 0x1A89), (0x1A90, 0x1A99), (0x1B50, 0x1B59),
   (0x1BB0, 0x1BB9), (0x1C40, 0x1C49), (0x1C50, 0x1C59), (0xA620, 0xA629), (0xA8D0, 0xA8D9), (0xA900, 0xA909),
   (0xA9D0, 0xA9D9), (0xA9F0, 0xA9F9), (0xAA50, 0xAA59), (0xABF0, 0xABF9), (0xFF10, 0xFF19), (0x104A0, 0x104A9),
   (0x10D30, 0x10D39), (0x10D40, 0x10D49), (0x11066, 0x1106F), (0x110F0, 0x110F9), (0x11136, 0x1113F),
   (0x111D0, 0x111D9), (0x112F0, 0x112F9), (0x11450, 0x11459), (0x114D0, 0x114D9), (0x11650, 0x11659),
   (0x116C0, 0x116C9), (0x116D0, 0x116E3), (0x11730, 0x11739), (0x118E0, 0x118E9), (0x11950, 0x11959),
   (0x11BF0, 0x11BF9), (0x11C50, 0x11C59), (0x11D50, 0x11D59), (0x11DA0, 0x11DA9), (0x11DE0, 0x11DE9),
   (0x11F50, 0x11F59), (0x16130, 0x16139), (0x16A60, 0x16A69), (0x16AC0, 0x16AC9), (0x16B50, 0x16B59),
   (0x16D70, 0x16D79), (0x1CCF0, 0x1CCF9), (0x1D7CE, 0x1D7FF), (0x1E140, 0x1E149), (0x1E2F0, 0x1E2F9),
   (0x1E4F0, 0x1E4F9), (0x1E5F1, 0x1E5FA), (0x1E950, 0x1E959), (0x1FBF0, 0x1FBF9)]

/-- A digit of another script than ASCII. -/
def otherDigit (c : Char) : Bool := !c.isDigit && ndRanges.any fun (a, b) => inRange c a b

def superDigit (c : Char) : Option Nat :=
  if c.val == 0x2070 then some 0 else if c.val == 0xB9 then some 1 else if c.val == 0xB2 then some 2
  else if c.val == 0xB3 then some 3 else if inRange c 0x2074 0x2079 then some (c.val.toNat - 0x2070) else none

def superMinus (c : Char) : Bool := c.val == 0x207B

/-- A vulgar fraction: its numerator and denominator. -/
def vulgar (c : Char) : Option (Nat × Nat) :=
  match c.val.toNat with
  | 0xBC => some (1, 4) | 0xBD => some (1, 2) | 0xBE => some (3, 4) | 0x2150 => some (1, 7) | 0x2151 => some (1, 9)
  | 0x2152 => some (1, 10) | 0x2153 => some (1, 3) | 0x2154 => some (2, 3) | 0x2155 => some (1, 5)
  | 0x2156 => some (2, 5) | 0x2157 => some (3, 5) | 0x2158 => some (4, 5) | 0x2159 => some (1, 6)
  | 0x215A => some (5, 6) | 0x215B => some (1, 8) | 0x215C => some (3, 8) | 0x215D => some (5, 8)
  | 0x215E => some (7, 8) | 0x2189 => some (0, 3) | _ => none

/-- A character a symbol may hold: none of a number's, a product's or a power's. -/
def symbolChar (c : Char) : Bool :=
  !(ws c || c.isDigit || otherDigit c || (superDigit c).isSome || superMinus c || (vulgar c).isSome ||
    "+-−–.,'’()·*/^×".contains c)

/-- A letter or mark of the scripts a symbol uses: after one, digits read as a power (`m2`), never as an amount. -/
def letterChar (c : Char) : Bool :=
  c.isAlpha || c.val == 0xAA || c.val == 0xB5 || c.val == 0xBA || (inRange c 0xC0 0x24F && c.val != 0xD7 && c.val != 0xF7) ||
    inRange c 0x300 0x3FF || c.val == 0x2126 || c.val == 0x212A || c.val == 0x212B

/-- The micro sign and the Greek mu alike. -/
def micro (t : String) : String := t.map fun c => if c.val == 0xB5 then Char.ofNat 0x3BC else c

/-- A character folded for reading in any case. -/
def foldCase (c : Char) : Char :=
  if c.isUpper then c.toLower
  else if inRange c 0x391 0x3A9 then Char.ofNat (c.val.toNat + 0x20)
  else if c.val == 0xB5 then Char.ofNat 0x3BC
  else if c.val == 0x2126 then Char.ofNat 0x3C9
  else if c.val == 0x212A then 'k'
  else if c.val == 0x212B then Char.ofNat 0xE5
  else c

def pow10 (e : Int) : Rat := if e ≥ 0 then ((10 ^ e.toNat : Nat) : Rat) else 1 / ((10 ^ e.natAbs : Nat) : Rat)

/-- The power of ten in a factor: tens in its numerator less tens in its denominator. -/
def tenPart (f : Rat) : Int := Id.run do
  let mut n := f.num.natAbs
  let mut d := f.den
  let mut k : Int := 0
  for _ in [0:100000] do
    if n == 0 || n % 10 != 0 then break
    n := n / 10
    k := k + 1
  for _ in [0:100000] do
    if d % 10 != 0 then break
    d := d / 10
    k := k - 1
  k

/-- The parses from a position: where each ends, the flags it used, and what it read. -/
abbrev Alt (α : Type) := List (Nat × List ReadFlag × α)

/-- A unit read: its symbols with their powers; a symbol the vocabulary lacks is kept, its parse flagged. -/
abbrev UnitRead := List (String × Int)

/-- A quantity read: a sign, a magnitude (or why it has none), a unit (none: unitless), and the unit's text. -/
structure Part where
  neg : Bool
  mag : Except ReadReason Rat
  unit : Option (UnitRead × String)
  /-- `5 1/m` where spaces group digits: `5 1` reads as digits too. -/
  ambiguous : Bool := false

/-- What a parse knows of its codec. -/
structure Marks where
  decimal : Char
  group : Option Char
  indian : Bool
  space : Option Char
  before : Bool
  maxExp : Nat

structure Reader where
  s : Array Char
  c : Marks
  exact : Std.HashMap String String
  folded : Std.HashMap String String
  /-- whether the symbol, flagged `unknownSymbol` otherwise -/
  unknown : String → Bool := fun _ => false

namespace Reader

def n (r : Reader) : Nat := r.s.size
def at? (r : Reader) (i : Nat) : Option Char := r.s[i]?
def is (r : Reader) (i : Nat) (ch : Char) : Bool := r.at? i == some ch

/-- The end of the run of ASCII digits from `i`. -/
def run (r : Reader) (i : Nat) : Nat := Id.run do
  let mut j := i
  while (r.at? j).any Char.isDigit do j := j + 1
  j

def natOf (r : Reader) (i j : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [i:j] do v := v * 10 + (r.s[k]!.val.toNat - 48)
  v

def text (r : Reader) (i j : Nat) : String := String.ofList (r.s.extract i j).toList

/-- A group mark at `i`: the codec's (no flag), or a look-alike of it. -/
def groupAt (r : Reader) (i : Nat) : Option (List ReadFlag) := do
  let g ← r.c.group
  let ch ← r.at? i
  if ch == g then return []
  let spaceMark := g == ' ' || g.val == 0xA0 || g.val == 0x202F || g.val == 0x2009
  if (spaceMark && ws ch && ch.val != 9) || (g == '\'' && ch == '’') || (g == '’' && ch == '\'') then
    return [.lookalikes]
  none

/-- Integer digits, grouped or not: every end, with the flags used. -/
def integer (r : Reader) (i : Nat) : Alt Nat := Id.run do
  let j := r.run i
  if j == i then return []
  let len := j - i
  let lead := r.is i '0'
  let mut out : Alt Nat := [(j, (if lead && len > 1 then [.leadingZeros] else []) ++
    (if r.c.group.isSome && len > 3 then [.ungrouped] else []), r.natOf i j)]
  -- a group mark never follows a leading zero: `0,500` is no grouping of 500
  if r.c.group.isSome && len ≤ (if r.c.indian then 2 else 3) && !lead then
    -- groups of three (thousands), or of two then a last of three (indian)
    let rec go (p : Nat) (v : Nat) (fl : List ReadFlag) (fuel : Nat) : Alt Nat :=
      match fuel with
      | 0 => []
      | fuel + 1 =>
        match r.groupAt p with
        | none => []
        | some gf =>
          let q := r.run (p + 1)
          let size := q - (p + 1)
          let v' := v * 10 ^ size + r.natOf (p + 1) q
          if size == 3 then
            let here := (q, fl ++ gf, v')
            if r.c.indian then [here] else here :: go q v' (fl ++ gf) fuel
          else if size == 2 && r.c.indian then go q v' (fl ++ gf) fuel
          else []
    out := out ++ go j (r.natOf i j) [] r.n
  out

/-- Digits after the decimal mark, as a fraction. -/
def decimals (r : Reader) (i j : Nat) : Rat := (r.natOf i j : Rat) / pow10 (j - i : Nat)

/-- An exponent's digits: `-`? DIGIT+, its value and flags. -/
def exponentDigits (r : Reader) (i : Nat) (signs : Bool) : Option (Nat × List ReadFlag × Int) := do
  let (neg, k) := if signs && r.is i '-' then (true, i + 1) else if signs && r.is i '+' then (false, i + 1) else (false, i)
  let e := r.run k
  if e == k then none
  let v : Int := r.natOf k e
  some (e, if r.is k '0' && e - k > 1 then [.leadingZeros] else [], if neg then -v else v)

/-- Superscript digits, `⁻`? first. -/
def superExp (r : Reader) (i : Nat) : Option (Nat × Int) := Id.run do
  let (neg, k) := if (r.at? i).any superMinus then (true, i + 1) else (false, i)
  let mut j := k
  let mut v : Int := 0
  while (r.at? j).any (fun c => (superDigit c).isSome) do
    v := v * 10 + ((superDigit r.s[j]!).getD 0 : Nat)
    j := j + 1
  if j == k then return none
  some (j, if neg then -v else v)

/-- A value times ten to a power, the power bounded before it is computed. -/
def scaled (r : Reader) (v : Rat) (e : Int) : Except ReadReason Rat :=
  if e.natAbs > r.c.maxExp then .error .range else .ok (v * pow10 e)

/-- A decimal number, with its exponent if any. -/
def number (r : Reader) (i : Nat) : Alt (Except ReadReason Rat) := Id.run do
  let mut base : Alt Rat := []
  for (p, f, v) in r.integer i do
    base := (p, f, (v : Rat)) :: base
    if r.is p r.c.decimal then
      let q := r.run (p + 1)
      if q > p + 1 then base := (q, f, (v : Rat) + r.decimals (p + 1) q) :: base
      else base := (p + 1, f ++ [.trailingPoint], (v : Rat)) :: base
  if r.is i r.c.decimal then
    let q := r.run (i + 1)
    if q > i + 1 then base := (q, [.bareFraction], r.decimals (i + 1) q) :: base
  let mut out : Alt (Except ReadReason Rat) := []
  for (p, f, v) in base do
    out := (p, f, .ok v) :: out
    if r.is p 'e' || r.is p 'E' then
      if let some (q, g, e) := r.exponentDigits (p + 1) true then out := (q, f ++ [.scientific] ++ g, r.scaled v e) :: out
    -- `×` or `*`, then `10` and a power; white space around the sign with extraSpace (`25 × 60.5`)
    let mut x := p
    while (r.at? x).any ws do x := x + 1
    if (r.is x '×' || r.is x '*') then
      let mut t := x + 1
      while (r.at? t).any ws do t := t + 1
      let f := f ++ [.timesTen] ++ (if x > p || t > x + 1 then [.extraSpace] else [])
      if r.is t '1' && r.is (t + 1) '0' then
        if r.is (t + 2) '^' then
          if let some (q, g, e) := r.exponentDigits (t + 3) false then
            out := (q, f ++ g, r.scaled v e) :: out
          else if r.is (t + 3) '-' then
            if let some (q, g, e) := r.exponentDigits (t + 4) false then
              out := (q, f ++ g, r.scaled v (-e)) :: out
        else if let some (q, e) := r.superExp (t + 2) then out := (q, f, r.scaled v e) :: out
  out

/-- A fraction: `n/d`, a vulgar fraction, a whole part before either; zero denominators and a whole part before an
improper fraction refused. -/
def fraction (r : Reader) (i : Nat) : Alt (Except ReadReason Rat) := Id.run do
  let simple (k : Nat) : Option (Nat × Nat × Nat) := do
    let a := r.run k
    if a == k || !r.is a '/' then none
    let b := r.run (a + 1)
    if b == a + 1 then none
    some (b, r.natOf k a, r.natOf (a + 1) b)
  let fracAt (k : Nat) : Option (Nat × Nat × Nat) :=
    match simple k with
    | some x => some x
    | none => (r.at? k).bind vulgar |>.map fun (p, q) => (k + 1, p, q)
  let value (whole : Option Nat) (p q : Nat) : Except ReadReason Rat :=
    if q == 0 then .error .zeroDenominator
    else if whole.isSome && (p ≥ q || p == 0) then .error .improperFraction
    else .ok ((whole.getD 0 : Rat) + (p : Rat) / (q : Rat))
  let mut out : Alt (Except ReadReason Rat) := []
  if let some (e, p, q) := fracAt i then out := (e, [.fractions], value none p q) :: out
  let j := r.run i
  if j > i then
    let w := r.natOf i j
    for k in [j, j + 1] do
      if k == j + 1 && !(r.at? j).any ws then continue
      -- a whole part, then `n/d` or a vulgar fraction; `1 1/2` and `1½`
      if let some (e, p, q) := fracAt k then
        if k == j && (simple k).isSome then continue
        out := (e, [.fractions], value (some w) p q) :: out
  out

def magnitude (r : Reader) (i : Nat) : Alt (Except ReadReason Rat) := r.number i ++ r.fraction i

/-- An amount: a sign and a magnitude, or a magnitude in parentheses; unsigned in a compound's later parts. -/
def amount (r : Reader) (i : Nat) (signed : Bool) : Alt (Bool × Except ReadReason Rat) := Id.run do
  let plain := (r.magnitude i).map fun (p, f, v) => (p, f, (false, v))
  if !signed then return plain
  let sign : Option (List ReadFlag) := match r.at? i with
    | some '-' => some [] | some '+' => some [.plus] | some '−' => some [.unicodeMinus]
    | some '–' => some [.lookalikes] | _ => none
  let mut out := plain
  if let some sf := sign then
    out := out ++ (r.magnitude (i + 1)).map fun (p, f, v) => (p, sf ++ f, (r.at? i != some '+', v))
  if r.is i '(' then
    for (p, f, v) in r.magnitude (i + 1) do
      if r.is p ')' then out := out ++ [(p + 1, [.parentheses] ++ f, (true, v))]
  out

/-- What separates an amount and its unit. -/
def gap (r : Reader) (i : Nat) : Alt Unit := Id.run do
  let mut out : Alt Unit := []
  let own := (r.c.space.bind fun sp => if r.is i sp then some () else none).isSome
  if own then out := (i + 1, [], ()) :: out
  let mut j := i
  while (r.at? j).any ws do j := j + 1
  if j > i && !(own && j == i + 1) then out := (j, [.extraSpace], ()) :: out
  out := (i, if r.c.space.isNone then [] else [.attachedUnit], ()) :: out
  out

/-- A symbol and its power; an unknown symbol is kept, its parse marked by `none` among the flags' owner. -/
def factor (r : Reader) (i : Nat) : List (Nat × List ReadFlag × Bool × (String × Int)) := Id.run do
  let mut j := i
  while (r.at? j).any symbolChar do j := j + 1
  if j == i then return []
  let tok := micro (r.text i j)
  let (sym, f, known) := match r.exact.get? tok with
    | some s => (s, [], true)
    | none => match r.folded.get? (tok.map foldCase) with
      | some s => (s, [ReadFlag.anyCase], true)
      | none => (tok, [], false)
  if r.is j '^' then
    let k := if r.is (j + 1) '-' then j + 2 else j + 1
    let e := r.run k
    if e == k then return []
    let v : Int := r.natOf k e
    return [(e, f ++ (if r.is k '0' && e - k > 1 then [.leadingZeros] else []), known, (sym, if k == j + 2 then -v else v))]
  if let some (e, v) := r.superExp j then return [(e, f, known, (sym, v))]
  [(j, f, known, (sym, 1))]

/-- Parses of units: where each ends, the flags, whether every symbol is known, the unit. -/
abbrev UAlt := List (Nat × List ReadFlag × Bool × UnitRead)

/-- Symbols times symbols: `·`, `*`, or a space. -/
partial def product (r : Reader) (i : Nat) : UAlt :=
  (r.factor i).flatMap fun (p, f, k, x) =>
    let here : UAlt := [(p, f, k, [x])]
    let sep : Option (List ReadFlag) :=
      if r.is p '·' || r.is p '*' then some [] else if r.is p ' ' then some [.spaceProduct] else none
    match sep with
    | none => here
    | some sf => here ++ (r.product (p + 1)).map fun (q, g, k', xs) => (q, f ++ sf ++ g, k && k', x :: xs)

/-- A unit: a product, over at most one solidus a symbol or a product in parentheses. -/
def unit (r : Reader) (i : Nat) : UAlt :=
  -- `1/s`: one over a unit
  let one : UAlt := if r.is i '1' && r.is (i + 1) '/' then [(i + 1, [], true, [])] else []
  (one ++ r.product i).flatMap fun (p, f, k, xs) =>
    let inv (ys : UnitRead) := ys.map fun (s, e) => (s, -e)
    let after : UAlt :=
      if !r.is p '/' then []
      else if r.is (p + 1) '(' then
        (r.product (p + 2)).filterMap fun (q, g, k', ys) =>
          if r.is q ')' then some (q + 1, f ++ g, k && k', xs ++ inv ys) else none
      else (r.factor (p + 1)).map fun (q, g, k', y) => (q, f ++ g, k && k', xs ++ inv [y])
    if xs.isEmpty then after else (p, f, k, xs) :: after

/-- Parses of parts: where each ends, the flags, whether every symbol is known, what it read. -/
abbrev PAlt (α : Type) := List (Nat × List ReadFlag × Bool × α)

/-- A quantity: an amount and its unit after, or before, or none. -/
def quantity (r : Reader) (i : Nat) (signed : Bool) : PAlt Part := Id.run do
  let mut out : PAlt Part := []
  let spaceGroups := r.c.group.any fun g => ws g
  for (p, f, (neg, v)) in r.amount i signed do
    out := (p, f ++ [.unitless], true, ⟨neg, v, none, false⟩) :: out
    for (q, g, ()) in r.gap p do
      for (e, h, k, u) in r.unit q do
        let oneOver := r.is q '1' && q > p
        out := (e, f ++ g ++ h, k, ⟨neg, v, some (u, r.text q e), oneOver && spaceGroups⟩) :: out
  -- a unit before the amount, a sign before both; attached to the amount (`€12`) but after a letter only where the
  -- codec writes no space: `m2` and `cm3` are never 2 m and 3 cm
  let sign : Option (List ReadFlag × Bool) := if !signed then none else match r.at? i with
    | some '-' => some ([], true) | some '+' => some ([.plus], false) | some '−' => some ([.unicodeMinus], true)
    | some '–' => some ([.lookalikes], true) | _ => none
  let starts : List (Nat × List ReadFlag × Bool) := [(i, [], false)] ++ (match sign with
    | some (sf, neg) => [(i + 1, sf, neg)] | none => [])
  for (k, sf, sneg) in starts do
    for (p, f, kn, u) in r.unit k do
      for (q, g, ()) in r.gap p do
        if q == p && r.c.space.isSome && p > 0 && (r.at? (p - 1)).any letterChar then continue
        for (e, h, (neg, v)) in r.amount q (signed && k == i) do
          out := (e, sf ++ f ++ g ++ h ++ (if r.c.before then [] else [.unitBefore]), kn,
            ⟨neg || sneg, v, some (u, r.text k p), false⟩) :: out
  out

/-- A compound: an amount and its unit, then magnitudes and units after white space. -/
partial def compoundRest (r : Reader) (i : Nat) : PAlt (List Part) := Id.run do
  let mut j := i
  while (r.at? j).any ws do j := j + 1
  if j == i then return []
  let mut out : PAlt (List Part) := []
  for (p, f, (_, v)) in r.amount j false do
    for (q, g, ()) in r.gap p do
      for (e, h, k, u) in r.unit q do
        let part : Part := ⟨false, v, some (u, r.text q e), false⟩
        out := (e, f ++ g ++ h, k, [part]) :: out
        out := out ++ (r.compoundRest e).map fun (e', fl, k', ps) => (e', f ++ g ++ h ++ fl, k && k', part :: ps)
  out

def compound (r : Reader) (i : Nat) : PAlt (List Part) :=
  ((r.quantity i true).filter fun (_, _, _, x) => x.unit.isSome).flatMap fun (p, f, k, first) =>
    (r.compoundRest p).map fun (e, g, k', rest) => (e, [.compound] ++ f ++ g, k && k', first :: rest)

/-- The whole text: white space around, a quantity, a compound, or a quantity in parentheses. -/
def whole (r : Reader) : PAlt (List Part) := Id.run do
  let mut i := 0
  while (r.at? i).any ws do i := i + 1
  let lead := if i > 0 then [ReadFlag.extraSpace] else []
  let mut bodies : PAlt (List Part) := (r.quantity i true).map fun (p, f, k, x) => (p, f, k, [x])
  bodies := bodies ++ r.compound i
  if r.is i '(' then
    for (p, f, k, x) in r.quantity (i + 1) false do
      if r.is p ')' then bodies := bodies ++ [(p + 1, [.parentheses] ++ f, k, [{ x with neg := true }])]
  bodies.filterMap fun (p, f, k, x) => Id.run do
    let mut e := p
    while (r.at? e).any ws do e := e + 1
    if e != r.n then return none
    some (e, lead ++ f ++ (if e > p then [.extraSpace] else []), k, x)

end Reader
end Reader

/-- A unit read, resolved in a vocabulary: past 1000 in any power, or once combined, out of range; a power of ten
past the reading's maximum and past the vocabulary's largest out of range too. -/
def readUnitOf (v : Vocabulary) (maxExp : Nat) (u : Reader.UnitRead) : Except ReadReason QUnit' := do
  let mut w := QUnit'.one
  for (s, k) in u do
    if k.natAbs > 1000 then throw .range
    let some x := v.unit? s | throw .unknownSymbol
    w := w.mul (x.pow k)
  if w.dimension.entries.any (fun (_, e) => e > 1000 || e < -1000) then throw .range
  let t := (Reader.tenPart w.factor).natAbs
  if t > maxExp && t > v.jargon.foldl (fun m (_, x) => max m (Reader.tenPart x.factor).natAbs) maxExp then throw .range
  pure w

namespace Writer

/-- An amount rounded to `s` decimals by a mode. -/
def roundTo (a : Rat) (s : Int) (mode : RoundingMode) : Rat := (roundRat (a * Reader.pow10 s) mode : Rat) / Reader.pow10 s

/-- The power of ten of a nonzero amount's leading digit. -/
def leadingPlace (a : Rat) : Int := Id.run do
  let x := if a < 0 then -a else a
  let mut e : Int := (toString x.num.natAbs).length - (toString x.den).length
  for _ in [0:4] do
    if x < Reader.pow10 e then e := e - 1
    else if x ≥ Reader.pow10 (e + 1) then e := e + 1
  e

/-- The scale `n` significant digits of an amount are written at (D77): one less after a carry (`9.996` to three
digits is `10.0`); zero at `n − 1` decimals. -/
def significantScale (a : Rat) (n : Nat) (mode : RoundingMode) : Int :=
  if a == 0 then (n : Int) - 1 else
  let s := (n : Int) - 1 - leadingPlace a
  let r := roundTo a s mode
  if (if r < 0 then -r else r) ≥ Reader.pow10 (leadingPlace a + 1) then s - 1 else s

end Writer

/-- The amount in the unit read, after the codec's precision: kept, rejected, or rounded. -/
def excessOf (n : Notation) (k : Dimension) (a : Rat) : Except ReadReason Rat := do
  let some p := n.precisionFor k | return a
  let s : Int := match p.significant with
    | some m => Writer.significantScale a m p.mode
    | none => p.scale.getD 0
  let x := a * Reader.pow10 s
  if x.den == 1 || n.read.excessDecimals == .keep then return a
  if n.read.excessDecimals == .reject || p.mode == .unnecessary then throw .excessDecimals
  pure ((roundRat x p.mode : Rat) / Reader.pow10 s)

/-- A quantity read from a text: its dimension and its kind are known once read. -/
abbrev Decoded := Σ k, Quantity.AnyKind k

/-- A quantity read in a unit naming no kind. -/
def Decoded.ofNoKind : (Σ k, Quantity k) → Decoded | ⟨k, q⟩ => ⟨k, none, q⟩

/-- A quantity of an exact amount in a unit: the amount as it is when it has a decimal, else its numerator in the
unit divided by its denominator (`1/3 h` is one twenty minutes). -/
def quantityOf (u : QUnit') (a : Rat) : Σ k, Quantity k :=
  if h : IsDecimal a then ⟨u.dimension, Quantity.make (Decimal.ofRatExact a h) ⟨u, rfl⟩⟩ else
  have hd : (0 : Rat) < (a.den : Rat) := by exact_mod_cast a.den_pos
  let w : QUnit' := QUnit'.ofFactor u.dimension (u.factor / a.den) (by rw [Rat.div_def]; exact Rat.mul_pos u.pos (Rat.inv_pos.2 hd))
  ⟨w.dimension, Quantity.make (Decimal.ofInt a.num) ⟨w, rfl⟩⟩

/-- A parse's quantity: a quantity's, or a compound's sum (one dimension, units decreasing, each part less than one
of the unit before), written in its last unit. -/
def partsValue (v : Vocabulary) (n : Notation) (ps : List Reader.Part) : Except ReadReason Decoded := do
  match ps with
  | [p] =>
    if p.ambiguous then throw .ambiguous
    let m ← p.mag
    let a := if p.neg then -m else m
    match p.unit with
    | none => let a ← excessOf n Dimension.one a; pure (.ofNoKind (quantityOf QUnit'.one a))
    | some (u, t) =>
      let w ← readUnitOf v n.read.maximumExponent u
      let a ← excessOf n w.dimension a
      let ⟨k, q⟩ := quantityOf w a
      pure ⟨k, v.kindOf? t, q.adopt⟩
  | first :: _ =>
    let mut parts : List (QUnit' × Rat) := []
    for p in ps do
      let m ← p.mag
      let some (u, _) := p.unit | throw .compoundOrder
      parts := parts ++ [(← readUnitOf v n.read.maximumExponent u, m)]
    let some (w0, _) := parts.head? | throw .syntax
    let mut prev : Option Rat := none
    let mut sum : Rat := 0
    for (w, m) in parts do
      if w.dimension != w0.dimension then throw .compoundOrder
      if let some pf := prev then
        if w.factor ≥ pf || m * w.factor ≥ pf then throw .compoundOrder
      prev := some w.factor
      sum := sum + m * w.factor
    let some (last, _) := parts.getLast? | throw .syntax
    let a ← excessOf n w0.dimension (sum / last.factor)
    pure (.ofNoKind (quantityOf last (if first.neg then -a else a)))
  | [] => throw .syntax

/-- **Reads a text** with a vocabulary and a notation: its quantity, or why it is refused (quantity-spec D66). -/
def Codec.exactMap (v : Vocabulary) : Std.HashMap String String :=
  (v.jargon.map (·.1)).foldl (fun m x => m.insert (Reader.micro x) x) {}

def Codec.foldedMap (v : Vocabulary) : Std.HashMap String String :=
  (v.jargon.map (·.1)).foldl (fun m x => if m.contains (x.map Reader.foldCase) then m else m.insert (x.map Reader.foldCase) x) {}

/-- Precomputed powers of ten `10^0..10^18` as `Nat` for O(1) decimal construction in `readSimpleFast`. -/
def fastPow10Nat : Array Nat :=
  #[1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000,
    10000000000, 100000000000, 1000000000000, 10000000000000, 100000000000000,
    1000000000000000, 10000000000000000, 100000000000000000, 1000000000000000000]

theorem fastPow10Nat_eq (frac : Nat) (h : frac < fastPow10Nat.size) : fastPow10Nat[frac] = 10 ^ frac := by
  match frac, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl
  | _ + 19, h => exact absurd h (by simp [fastPow10Nat])

private theorem coprime_two_of_mod (m : Nat) (h2 : m % 2 ≠ 0) : Nat.Coprime m 2 := by
  unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec]
  have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
  have h1 : m % 2 = 1 := by omega
  rw [h1]; rfl

private theorem coprime_five_of_mod (m : Nat) (h5 : m % 5 ≠ 0) : Nat.Coprime m 5 := by
  unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec]
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  generalize m % 5 = r at hlt h5
  match r, hlt, h5 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => rfl
  | 0, _, h5 => exact absurd rfl h5

/-- Precomputed powers of five `5^0..5^18` as `Nat` for O(1) denominator construction in `fastDecimal`. -/
def fastPow5Nat : Array Nat :=
  #[1, 5, 25, 125, 625, 3125, 15625, 78125, 390625, 1953125,
    9765625, 48828125, 244140625, 1220703125, 6103515625,
    30517578125, 152587890625, 762939453125, 3814697265625]

theorem fastPow5Nat_eq (e : Nat) (h : e < fastPow5Nat.size) : fastPow5Nat[e] = 5 ^ e := by
  match e, h with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl
  | _ + 19, h => exact absurd h (by simp [fastPow5Nat])

/-- Strip common factors of 2 from `(m, 2^e2)` in pure `Nat` arithmetic. -/
def reduce2 (m e2 : Nat) : Nat × Nat :=
  match e2 with
  | 0 => (m, 0)
  | e + 1 => if m % 2 == 0 then reduce2 (m / 2) e else (m, e + 1)

theorem reduce2_spec (m e2 : Nat) :
    (reduce2 m e2).1 * 2 ^ (e2 - (reduce2 m e2).2) = m ∧ (reduce2 m e2).2 ≤ e2 ∧
    ((reduce2 m e2).2 = 0 ∨ (reduce2 m e2).1 % 2 ≠ 0) := by
  induction e2 generalizing m with
  | zero => simp [reduce2]
  | succ e ih =>
    unfold reduce2
    by_cases h2 : m % 2 = 0
    · simp only [h2, beq_self_eq_true, ↓reduceIte]
      have hdiv : m / 2 * 2 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
      have ⟨hm, hle, hor⟩ := ih (m / 2)
      refine ⟨?_, by omega, hor⟩
      have heq : e + 1 - (reduce2 (m / 2) e).2 = (e - (reduce2 (m / 2) e).2) + 1 := by omega
      rw [heq, Nat.pow_succ, ← Nat.mul_assoc, hm, hdiv]
    · have h2b : (m % 2 == 0) = false := beq_false_of_ne h2
      simp only [h2b, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact ⟨trivial, Nat.le_refl _, Or.inr h2⟩

/-- Strip common factors of 5 from `(m, 5^e5)` in pure `Nat` arithmetic. -/
def reduce5 (m e5 : Nat) : Nat × Nat :=
  match e5 with
  | 0 => (m, 0)
  | e + 1 => if m % 5 == 0 then reduce5 (m / 5) e else (m, e + 1)

theorem reduce5_spec (m e5 : Nat) :
    (reduce5 m e5).1 * 5 ^ (e5 - (reduce5 m e5).2) = m ∧ (reduce5 m e5).2 ≤ e5 ∧
    ((reduce5 m e5).2 = 0 ∨ (reduce5 m e5).1 % 5 ≠ 0) := by
  induction e5 generalizing m with
  | zero => simp [reduce5]
  | succ e ih =>
    unfold reduce5
    by_cases h5 : m % 5 = 0
    · simp only [h5, beq_self_eq_true, ↓reduceIte]
      have hdiv : m / 5 * 5 = m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h5)
      have ⟨hm, hle, hor⟩ := ih (m / 5)
      refine ⟨?_, by omega, hor⟩
      have heq : e + 1 - (reduce5 (m / 5) e).2 = (e - (reduce5 (m / 5) e).2) + 1 := by omega
      rw [heq, Nat.pow_succ, ← Nat.mul_assoc, hm, hdiv]
    · have h5b : (m % 5 == 0) = false := beq_false_of_ne h5
      simp only [h5b, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact ⟨trivial, Nat.le_refl _, Or.inr h5⟩

theorem pow2_ne_zero (e : Nat) : 2 ^ e ≠ 0 := by
  induction e with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem pow5_ne_zero (e : Nat) : 5 ^ e ≠ 0 := by
  induction e with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem pow10_ne_zero (frac : Nat) : 10 ^ frac ≠ 0 := by
  induction frac with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Fast `Decimal` construction from `(signedM, frac)`: O(1) canonical `(mantissa, -frac)` with zero `Rat` or GCD. -/
def fastDecimal (signedM : Int) (frac : Nat) : Decimal :=
  Decimal.make signedM (-(frac : Int))

/-- Tail-recursive ASCII digit scanner: compiles to an unboxed loop with zero state-monad tuple boxing. -/
def scanDigitsLoop (t : String) (len : Nat) (i : Nat) (mant : Nat) : Nat × Nat :=
  if h : i < len then
    if hlt : i < t.utf8ByteSize then
      let ch := t.getUTF8Byte ⟨i⟩ hlt
      if ch < 48 || ch > 57 then (i, mant)
      else scanDigitsLoop t len (i + 1) (mant * 10 + (ch - 48).toNat)
    else (i, mant)
  else (i, mant)
termination_by len - i

/-- Pack 1..8 UTF-8 bytes of `t[start..len]` into a zero-padded `UInt64` key (zero allocation). -/
@[inline] def packShortSym (t : String) (start len : Nat) (_h : len ≤ t.utf8ByteSize) : UInt64 := Id.run do
  let n := len - start
  let mut k : UInt64 := 0
  let mut idx : Nat := 0
  while idx < n do
    let p := start + idx
    if hp : p < t.utf8ByteSize then
      k := k ||| ((t.getUTF8Byte ⟨p⟩ hp).toUInt64 <<< (idx * 8).toUInt64)
    idx := idx + 1
  k

@[inline] def shortSymSlot (key : UInt64) : Nat :=
  ((key * 0x9e3779b97f4a7c15) >>> 55).toNat

/-- Look up a packed 1–8 byte symbol in the 512-slot linear-probed table (up to 4 probes). -/
@[inline] def lookupShortSym (keys : @& Array UInt64) (vals : @& Array (Option (QUnit' × Option String)))
    (pk : UInt64) : Option (QUnit' × Option String) :=
  if keys.size != 512 || vals.size != 512 then none
  else
    let s0 := shortSymSlot pk
    if h0 : s0 < keys.size then
      if keys[s0] == pk then vals[s0]!
      else if keys[s0] == 0 then none
      else
        let s1 := (s0 + 1) &&& 511
        if h1 : s1 < keys.size then
          if keys[s1] == pk then vals[s1]!
          else if keys[s1] == 0 then none
          else
            let s2 := (s0 + 2) &&& 511
            if h2 : s2 < keys.size then
              if keys[s2] == pk then vals[s2]!
              else if keys[s2] == 0 then none
              else
                let s3 := (s0 + 3) &&& 511
                if h3 : s3 < keys.size then
                  if keys[s3] == pk then vals[s3]! else none
                else none
            else none
        else none
    else none

/-- Precompute a 512-slot open-addressed packed-`UInt64` short-symbol table for zero-alloc `Compiled.decode`. -/
def Codec.shortSymTable (v : Vocabulary) (n : Notation) (units : Std.HashMap String QUnit') :
    Array UInt64 × Array (Option (QUnit' × Option String)) := Id.run do
  let mut keys : Array UInt64 := Array.replicate 512 0
  let mut vals : Array (Option (QUnit' × Option String)) := Array.replicate 512 none
  for (sym, u) in units.toList do
    let len := sym.utf8ByteSize
    if len ≥ 1 && len ≤ 8 && !(u.dimension.entries.any fun (_, e) => e.natAbs > n.read.maximumExponent) then
      let hasOp := sym.any fun c => c == '/' || c == ' ' || c == '^' || c == '*' || c == '(' || c == ')' || c == '\t' || c == '\n' || c == '\r'
      if !hasOp then
        let pk := packShortSym sym 0 len (Nat.le_refl _)
        let base := shortSymSlot pk
        for probe in [:4] do
          let slot := (base + probe) &&& 511
          if keys[slot]! == 0 || keys[slot]! == pk then
            keys := keys.set! slot pk
            vals := vals.set! slot (some (u, v.kindOf? sym))
            break
  if n.read.maximumExponent ≥ 10 then
    let mut nums : Array (String × QUnit') := #[]
    let mut dens : Array (String × QUnit') := #[]
    for (sym, u) in units.toList do
      let len := sym.utf8ByteSize
      if len ≥ 1 && len ≤ 2 && u.dimension.entries.length == 1 && (v.kindOf? sym).isNone then
        let hasOp := sym.any fun c => c == '/' || c == ' ' || c == '^' || c == '*' || c == '(' || c == ')' || c == '\t' || c == '\n' || c == '\r'
        if !hasOp then
          if u.pow10 == 0 || u.pow10 == 3 then
            nums := nums.push (sym, u)
          if u.pow10 == 0 || u.smallInt == 60 || u.smallInt == 3600 then
            dens := dens.push (sym, u)
    for (sa, ua) in nums do
      for (sb, ub) in dens do
        if ua.dimension != ub.dimension then
          let comb := s!"{sa}/{sb}"
          let clen := comb.utf8ByteSize
          if clen ≤ 8 then
            let pk := packShortSym comb 0 clen (Nat.le_refl _)
            let base := shortSymSlot pk
            for probe in [:4] do
              let slot := (base + probe) &&& 511
              if keys[slot]! == 0 || keys[slot]! == pk then
                keys := keys.set! slot pk
                vals := vals.set! slot (some (ua.div ub, none))
                break
  (keys, vals)

/-- Zero-backtracking, zero-ByteArray-copy ASCII/UTF-8 fast path for `<sign><digits[.frac]> <symbol|a/b>`
(exact agreement with `readTextWith`). Uses the 64-slot packed-`UInt64` cache for 1..8 byte symbols
(zero `String` allocation, zero `HashMap` lookup, zero `v.kindOf?` scan), falling back to `units` HashMap. -/
def readSimpleFast (v : @& Vocabulary) (n : @& Notation) (units : @& Std.HashMap String QUnit') (t : @& String)
    (shortKeys : @& Array UInt64 := #[]) (shortVals : @& Array (Option (QUnit' × Option String)) := #[]) : Option Decoded := Id.run do
  let len := t.utf8ByteSize
  if len == 0 || len > n.read.maximumLength then return none
  if n.decimal.val ≥ 128 || n.group.isSome || n.position == .before || n.negative == .parentheses ||
      n.read.anyCase || n.precision.isSome || !n.precisionBy.isEmpty || n.space != " " then
    return none
  let decB : UInt8 := n.decimal.val.toUInt8
  let mut i : Nat := 0
  let mut neg : Bool := false
  if hzero : 0 < len then
    let b0 := t.getUTF8Byte ⟨0⟩ hzero
    if b0 == 45 then -- '-'
      neg := true
      i := 1
    else if b0 == 43 then -- '+'
      if !n.read.plus then return none
      i := 1
  else return none
  let fch : UInt8 ← if h0 : i < len then pure (t.getUTF8Byte ⟨i⟩ h0) else return none
  if fch < 48 || fch > 57 then return none
  let intStart := i
  let (i1, mant1) := scanDigitsLoop t len (i + 1) (fch - 48).toNat
  i := i1
  let mut mant := mant1
  let intDigits := i - intStart
  if intDigits > 18 then return none
  if !n.read.leadingZeros && intDigits > 1 && fch == 48 then return none
  let mut frac : Nat := 0
  if hdec : i < len then
    if t.getUTF8Byte ⟨i⟩ hdec == decB then
      i := i + 1
      let fracStart := i
      let (i2, mant2) := scanDigitsLoop t len i mant
      i := i2
      mant := mant2
      frac := i - fracStart
      if frac == 0 || intDigits + frac > 18 then return none
  let signedM : Int := if neg then -(mant : Int) else (mant : Int)
  if i == len then
    if !n.read.unitless then return none
    let q : Quantity Dimension.one none := Quantity.make (fastDecimal signedM frac) ⟨QUnit'.one, rfl⟩
    return some ⟨Dimension.one, none, q⟩
  -- Require single space followed by a plain symbol or `a/b` quotient (UTF-8 symbols like `Ω` supported via `units` HashMap)
  if hSp : i < len then
    if t.getUTF8Byte ⟨i⟩ hSp != 32 then return none
  else return none
  i := i + 1
  if i ≥ len then return none
  let mut j := i
  let mut slashPos : Option Nat := none
  while hj : j < len do
    let ch := t.getUTF8Byte ⟨j⟩ hj
    if ch == 47 then -- '/'
      if slashPos.isSome then return none
      slashPos := some j
    else if ch == 32 || ch == 94 || ch == 42 || ch == 40 || ch == 41 || ch == 9 || ch == 10 || ch == 13 then
      return none
    j := j + 1
  match slashPos with
  | none =>
    if shortKeys.size == 512 && len - i ≤ 8 then
      let pk := packShortSym t i len (Nat.le_refl _)
      if let some (u, kind) := lookupShortSym shortKeys shortVals pk then
        let q : Quantity u.dimension kind := (Quantity.make (fastDecimal signedM frac) ⟨u, rfl⟩).adopt
        return some ⟨u.dimension, kind, q⟩
    let sym := String.Pos.Raw.extract t ⟨i⟩ ⟨len⟩
    match units.get? sym with
    | none => none
    | some u =>
      if u.dimension.entries.any (fun (_, e) => e.natAbs > n.read.maximumExponent) then return none
      let kind := v.kindOf? sym
      let q : Quantity u.dimension kind := (Quantity.make (fastDecimal signedM frac) ⟨u, rfl⟩).adopt
      some ⟨u.dimension, kind, q⟩
  | some sp =>
    if sp == i || sp + 1 ≥ len then return none
    let sym1 := String.Pos.Raw.extract t ⟨i⟩ ⟨sp⟩
    let sym2 := String.Pos.Raw.extract t ⟨sp + 1⟩ ⟨len⟩
    match units.get? sym1, units.get? sym2 with
    | some u1, some u2 =>
      let u := u1.div u2
      if u.dimension.entries.any (fun (_, e) => e.natAbs > n.read.maximumExponent) then return none
      let q : Quantity u.dimension none := Quantity.make (fastDecimal signedM frac) ⟨u, rfl⟩
      some ⟨u.dimension, none, q⟩
    | _, _ => none

def readTextWith (v : Vocabulary) (n : Notation) (exact folded : Std.HashMap String String)
    (units : Std.HashMap String QUnit' := {}) (t : String)
    (shortKeys : Array UInt64 := #[]) (shortVals : Array (Option (QUnit' × Option String)) := #[]) :
    Except ReadReason Decoded := do
  if !units.isEmpty then
    if let some d := readSimpleFast v n units t shortKeys shortVals then return d
  let s := t.toList.toArray
  if s.size > n.read.maximumLength then throw .range
  if s.any Reader.otherDigit then throw .digits
  let marks : Reader.Marks :=
    ⟨n.decimal, n.group, n.grouping == .indian, n.space.toList.head?, n.position == .before, n.read.maximumExponent⟩
  let r : Reader.Reader := { s, c := marks, exact, folded }
  let parses := r.whole
  if parses.isEmpty then
    -- a unit alone, else a text the grammar does not admit
    let mut i := 0
    while (r.at? i).any Reader.ws do i := i + 1
    let alone := (r.unit i).filter fun (p, _, _, _) => Id.run do
      let mut e := p
      while (r.at? e).any Reader.ws do e := e + 1
      e == r.n
    if alone.any (fun (_, _, k, _) => k) then throw .noAmount
    if !alone.isEmpty then throw .unknownSymbol
    throw .syntax
  let known := parses.filter fun (_, _, k, _) => k
  if known.isEmpty then throw .unknownSymbol
  -- what the codec reads without its reading saying so: what it writes
  let free (g : ReadFlag) : Bool :=
    (g == .parentheses && n.negative == .parentheses) || (g == .unitBefore && n.position == .before) ||
      (g == .fractions && n.writesFractions)
  let missing (f : List ReadFlag) : List ReadFlag := ReadFlag.all.filter fun g => f.contains g && !g.setIn n.read && !free g
  let allowed := known.filter fun (_, f, _, _) => (missing f).isEmpty
  if allowed.isEmpty then
    let fewest := (known.map fun (_, f, _, _) => (missing f).length).foldl min ReadFlag.all.length
    let closest := known.filter fun (_, f, _, _) => (missing f).length == fewest
    let some flag := ReadFlag.all.find? (fun g => closest.any fun (_, f, _, _) => (missing f).contains g) | throw .syntax
    throw (.needs flag)
  let outcomes := allowed.map fun (_, _, _, ps) => partsValue v n ps
  let values := outcomes.filterMap fun o => o.toOption
  match values with
  | x :: rest => if rest.any (fun y => y.2.2.value != x.2.2.value || y.1 != x.1) then throw .ambiguous else pure x
  | [] =>
    let reasons := outcomes.filterMap fun o => match o with | .error e => some e | .ok _ => none
    let semantic : List ReadReason := [.range, .zeroDenominator, .improperFraction, .compoundOrder, .excessDecimals]
    throw ((semantic.find? reasons.contains).getD (reasons.headD .syntax))

def readText (v : Vocabulary) (n : Notation) (t : String) : Except ReadReason Decoded :=
  readTextWith v n (Codec.exactMap v) (Codec.foldedMap v) {} t

/-- Reads a quantity with a codec (`look` is kept for compiled codecs; the reader builds its own tables). -/
def decodeWith (_look : String → Option QUnit') (c : Codec) (text : String) : Except ReadReason Decoded :=
  readText c.vocabulary c.style text

/-! ## Writing: a function of the value alone

A quantity is written from its value alone, never from how it was written or computed (quantity-spec D78): its
unit chosen (the base unit, the compact one, or one a codec prefers, a ladder's by magnitude), named by the symbol
that writes it or its plainest composition, its amount rounded only by the precision or written as a fraction, its
digits grouped, laid out, and read back by the codec's own reader to the value written (TW1 to TW25). Only texts of
the value's kind, or of none, write it (D88). -/

/-- **Why a quantity has no text** under a codec. -/
inductive WriteReason where
  /-- the precision's mode is `unnecessary` and the amount needs rounding -/
  | inexact
  /-- past the codec's range: longer than it reads, or a unit's power past its bound -/
  | outOfRange
  /-- no finite decimal, and the codec writes the dimension exactly -/
  | nonTerminating
  /-- a text its own reader would not read back to the value written -/
  | unreadable
  /-- a unit of another dimension, or naming another kind than the value's (D88) -/
  | refused
  deriving DecidableEq, Repr, Inhabited

def WriteReason.name : WriteReason → String
  | .inexact => "inexact" | .outOfRange => "out-of-range" | .nonTerminating => "non-terminating"
  | .unreadable => "unreadable" | .refused => "refused"

instance : ToString WriteReason := ⟨WriteReason.name⟩

namespace Writer

/-- The symbols that write units: each unit's first symbol, in declaration order (D62), a symbol before a dimension's
name (`€` before `EUR`). -/
def names (v : Vocabulary) : List (String × QUnit') :=
  let first := v.jargon.foldl (fun acc (s, u) => if acc.any (·.2 == u) then acc else acc ++ [(s, u)]) []
  first.map fun (s, u) =>
    if v.bases.contains s then match v.jargon.find? (fun (t, w) => w == u && !v.bases.contains t) with
      | some (t, _) => (t, u)
      | none => (s, u)
    else (s, u)

/-- A rational to an integer power. -/
def ratPow (x : Rat) (n : Int) : Rat := if n ≥ 0 then x ^ n.toNat else 1 / x ^ n.natAbs

/-- Whether a factor is a power of ten. -/
def isPow10 (x : Rat) : Bool := Id.run do
  if x ≤ 0 then return false
  let y := if x.num == 1 then (x.den : Rat) else x
  if y.den != 1 then return false
  let mut n := y.num.natAbs
  while n % 10 == 0 && n > 1 do n := n / 10
  n == 1

/-- The units of a dimension composed of symbols that write units, each factor with its plainest writing: `a^i`
(`2 ≤ i ≤ 3`) of a symbol of one base dimension, `a^i/b^k` or `a^i·b^j` (`V/m`, `J/kg`, `kW·m^3`). The plainest: the
fewest symbols not coherent, then the smallest `i + |j|`, then no prefix in the denominator (`MV/m`, not `V/µm`), then
the most base units, then the first declared. Only writings `admit` admits compete (D88). -/
def compositions (ns : List (String × QUnit')) (d : Dimension) (admit : String → Bool) :
    List (Rat × (String × Int) × String) := Id.run do
  let isBase (s : String) (u : QUnit') : Bool := u.factor == 1 && u.dimension.entries == [(s, 1)]
  let pure (e : Dimension) : Bool := match e.entries with | [(_, k)] => decide (k > 0) | _ => false
  let pw (k : Nat) := if k == 1 then "" else s!"^{k}"
  let less (x y : List Nat) : Bool := Id.run do
    for (p, q) in x.zip y do
      if p < q then return true
      if p > q then return false
    false
  let mut best : List (Rat × List Nat × (String × Int) × String) := []
  let mut cands : Array (Rat × List Nat × (String × Int) × String) := #[]
  let indexed := ns.zipIdx
  for ((a, ua), ia) in indexed do
    let da := ua.dimension
    let fa := ua.factor
    if da.entries.isEmpty then continue
    let coA := if fa == 1 then 0 else 1
    let baseA := if isBase a ua then 1 else 0
    for i in ((if pure da then [1, 2, 3] else [1]) : List Int) do
      if i ≥ 2 && pure da && da.zpow i == d then
        cands := cands.push (ratPow fa i, [coA, i.toNat, 0, 2 - baseA, ia, 0], (a, i), s!"{a}^{i}")
      -- a symbol is one symbol whatever its dimension's sign: `GHz^2`, `Hz^3`
      if i == 1 then
        if let [(_, k)] := da.entries then
          if k < 0 then
            for i2 in ([2, 3] : List Int) do
              if da.zpow i2 == d then
                cands := cands.push (ratPow fa i2, [coA, i2.toNat, 0, 2 - baseA, ia, 0], (a, i2), s!"{a}^{i2}")
      -- a negative power of a symbol of one base dimension whose factor is no power of ten (`h^-1`, `min^-2`)
      if pure da && !isPow10 fa && da.zpow (-i) == d then
        cands := cands.push (ratPow fa (-i), [coA, i.toNat, 0, 2 - baseA, ia, 0], (a, -i), s!"{a}^-{i}")
      -- what `a^i` leaves of `d` is one base dimension `x^e`, written by a symbol of `x` alone
      let rest := d.mul (da.zpow (-i))
      let some (x, e) := (match rest.entries with | [(x, e)] => some (x, e) | _ => none) | continue
      for ((b, ub), ib) in indexed do
        let db := ub.dimension
        let fb := ub.factor
        let [(y, k)] := db.entries | continue
        if y != x then continue
        -- two symbols of one base dimension say nothing one alone could not (`m/mL`)
        if db == da || !pure db || (pure da && da.entries.map (·.1) == db.entries.map (·.1)) then continue
        for j in ([-3, -2, -1, 1, 2, 3] : List Int) do
          if k * j != e then continue
          let coB := if fb == 1 then 0 else 1
          let score := [coA + coB, i.toNat + j.natAbs, (if j < 0 then coB else 0),
            2 - baseA - (if isBase b ub then 1 else 0), ia, ib + 1]
          let text := s!"{a}{pw i.toNat}" ++ (if j < 0 then s!"/{b}{pw j.natAbs}" else s!"·{b}{pw j.natAbs}")
          cands := cands.push (ratPow fa i * ratPow fb j, score, (a, i), text)
  for (f, score, num, text) in cands do
    if !admit text then continue
    match best.find? (·.1 == f) with
    | some (_, s', _) => if less score s' then best := best.map fun e => if e.1 == f then (f, score, num, text) else e
    | none => best := best ++ [(f, score, num, text)]
  best.map fun (f, _, num, t) => (f, num, t)

/-- The texts a writer chooses among for a value of a dimension, by its kind (D88): those naming its kind where the
vocabulary writes the dimension in one (then `true`), else those naming no kind. -/
def admitFor (v : Vocabulary) (ns : List (String × QUnit')) (d : Dimension) (kind : Option String) :
    (String → Bool) × Bool :=
  let ofKind (t : String) : Bool := kind.isSome && v.kindOf? t == kind
  if kind.isSome && (v.jargon.any (fun (s, u) => u.dimension == d && ofKind s) || !(compositions ns d ofKind).isEmpty) then
    (ofKind, true)
  else (fun t => (v.kindOf? t).isNone, false)

/-- The symbols a writer chooses among (D88): those that write units, and, of a kind, every symbol of it, by text. -/
def namesFor (v : Vocabulary) (ns : List (String × QUnit')) (admit : String → Bool) (ofKind : Bool) :
    List (String × QUnit') :=
  let own := ns.filter fun (s, _) => admit s
  if !ofKind then own else
  let more := (v.jargon.filter fun (s, _) => admit s && !own.any (·.1 == s)).toArray.qsort (·.1 < ·.1)
  own ++ more.toList

/-- A unit's writing: the symbol that writes it, else its plainest composition, else, coherent, the dimension's
normal form; none for a unit nothing writes. Only texts of the value's kind, or of none (D88). -/
def unitName (v : Vocabulary) (ns : List (String × QUnit')) (d : Dimension) (kind : Option String) (f : Rat) :
    Option String := Id.run do
  let (admit, ofKind) := admitFor v ns d kind
  let cands := namesFor v ns admit ofKind
  if d.entries.isEmpty && f == 1 then
    if let some (s, _) := cands.find? (fun (_, u) => u.dimension.entries.isEmpty && u.factor == 1) then return some s
    return some ""
  if let some (s, _) := cands.find? (fun (_, u) => u.dimension == d && u.factor == f) then return some s
  if f == 1 && !ofKind then return some d.print
  let comps := compositions ns d admit
  if f == 1 && ofKind then if let some (_, _, t) := comps.find? (·.1 == 1) then return some t
  if f == 1 then return some d.print
  if let some (_, _, t) := comps.find? (·.1 == f) then return some t
  none

/-- The largest power of ten a codec reads in a unit: its maximum, or its vocabulary's own largest. -/
def unitBound (v : Vocabulary) (maxExp : Nat) : Nat :=
  v.jargon.foldl (fun m (_, u) => max m (Reader.tenPart u.factor).natAbs) maxExp

/-- The compact unit of a value (TW22): among the units of its dimension whose factor is a power of ten, the largest
keeping the amount at least one, else the base unit, and for zero; a dimension with none, the base unit's plainest
composition with one prefix in its numerator (`10 MV/m`). Only units the codec reads, of the value's kind or of none. -/
def compactUnit (v : Vocabulary) (ns : List (String × QUnit')) (d : Dimension) (kind : Option String) (val : Rat)
    (bound : Nat) : Rat × String := Id.run do
  let (admit, ofKind) := admitFor v ns d kind
  let own : List (Rat × String) := (namesFor v ns admit ofKind).filterMap fun (sym, u) =>
    if u.dimension == d && isPow10 u.factor then some (u.factor, sym) else none
  let comps := compositions ns d admit
  let base := match own.find? (·.1 == 1) with
    | some (_, sym) => sym
    | none => match (if ofKind then comps.find? (·.1 == 1) else none) with
      | some (_, _, t) => t
      | none => if d.entries.isEmpty then "" else d.print
  let cands : List (Rat × String) := Id.run do
    if !own.isEmpty || d.entries.isEmpty then return own
    let some (_, (num, i), _) := comps.find? (·.1 == 1) | return []
    let some (_, un) := ns.find? (·.1 == num) | return []
    ns.filterMap fun (_, u) =>
      if u.dimension != un.dimension || !isPow10 (u.factor / un.factor) then none else
      let F := ratPow (u.factor / un.factor) i
      (comps.find? (·.1 == F)).map fun (_, _, t) => (F, t)
  if val == 0 then return (1, base)
  let a := if val < 0 then -val else val
  let m := unitBound v bound
  let cands := cands.filter fun p => (Reader.tenPart p.1).natAbs ≤ m
  let mut best : Option (Rat × String) := none
  for (f, sym) in cands do
    if a ≥ f && (best.all fun b => decide (b.1 < f)) then best := some (f, sym)
  match best with
  | some (f, sym) => if f > 1 || (a < 1 && f < 1) then return (f, sym) else return (1, base)
  | none => return (1, base)

/-- A ladder's unit (D73): the largest listed keeping the amount at least one, the smallest when none does; zero in
the base unit when listed, else in the smallest. -/
def ladderUnit (cands : List (Rat × String)) (val : Rat) : Rat × String := Id.run do
  let a := if val < 0 then -val else val
  let some first := cands.head? | return (1, "")
  if val == 0 then if let some b := cands.find? (·.1 == 1) then return b
  let mut smallest := first
  let mut best : Option (Rat × String) := none
  for c in cands do
    if c.1 < smallest.1 then smallest := c
    if a ≥ c.1 && (best.all fun b => decide (b.1 < c.1)) then best := some c
  return best.getD smallest

/-- The scale, mode and minimum decimals an amount of a dimension is written with, if rounded. -/
def precisionOf (n : Notation) (d : Dimension) (a : Rat) : Option (Int × RoundingMode × Option Nat) := do
  let p ← n.precisionFor d
  match p.significant with
  | some k => some (significantScale a k p.mode, p.mode, none)
  | none => some (p.scale.getD 0, p.mode, p.minimum)

/-- Integer digits grouped by the codec's mark. -/
def grouped (n : Notation) (ds : String) : String := Id.run do
  let some g := n.group | return ds
  let len := ds.utf8ByteSize
  if len ≤ 3 then return ds
  let indian := n.grouping == .indian
  let mut out := ""
  let mut i := 0
  for ch in ds.toList do
    let boundary := if indian then i == len - 3 || (i < len - 3 && (len - 3 - i) % 2 == 0) else (len - i) % 3 == 0
    if i > 0 && boundary then out := out.push g
    out := out.push ch
    i := i + 1
  out

/-- A non-negative decimal amount's digits: grouped integer, the decimal mark, `atLeast` decimals at least. -/
def decimalDigits (n : Notation) (a : Rat) (atLeast : Nat) : Option String := Id.run do
  if atLeast > n.read.maximumLength then return none
  if a.den == 1 && atLeast == 0 then
    return some (grouped n (toString a.num.natAbs))
  -- Fast path for common 1- or 2-decimal fractions (a.den | 100) with no grouping: zero Rat.mul/GCD!
  if atLeast == 0 && n.group.isNone && n.decimal == '.' && a.den ≤ 100 then
    if 10 % a.den == 0 then
      let m := a.num.natAbs * (10 / a.den)
      return some s!"{m / 10}.{m % 10}"
    if 100 % a.den == 0 then
      let m := a.num.natAbs * (100 / a.den)
      let f := m % 100
      return some (if f < 10 then s!"{m / 100}.0{f}" else s!"{m / 100}.{f}")
  let mut places := 0
  let mut x := a
  while x.den != 1 do
    if places > n.read.maximumLength then return none
    x := x * 10
    places := places + 1
  let k := max places atLeast
  let m := if k == places then x.num.natAbs else (a * Reader.pow10 k).num.natAbs
  let raw := toString m
  if k == 0 then return some (grouped n raw)
  let rlen := raw.utf8ByteSize
  if rlen ≤ k then
    let pad := String.ofList (List.replicate (k - rlen) '0')
    return some ("0" ++ String.singleton n.decimal ++ pad ++ raw)
  let cut := rlen - k
  let intPart := String.Pos.Raw.extract raw ⟨0⟩ ⟨cut⟩
  let decPart := String.Pos.Raw.extract raw ⟨cut⟩ ⟨rlen⟩
  return some (grouped n intPart ++ String.singleton n.decimal ++ decPart)

/-- Whether a rational has a finite decimal. -/
def finite (a : Rat) : Bool := Id.run do
  let mut q := a.den
  while q % 2 == 0 do q := q / 2
  while q % 5 == 0 do q := q / 5
  q == 1

/-- The amount's text, unsigned: rounded by the precision, exact, or a reduced fraction; or why it has none. -/
def amountText (n : Notation) (d : Dimension) (a : Rat) : Except WriteReason String := do
  let a := if a < 0 then -a else a
  match precisionOf n d a with
  | some (s, mode, minimum) =>
    let r := roundTo a s mode
    if mode == .unnecessary && r != a then throw .inexact
    let keep : Nat := match minimum with
      | some m => m
      | none => if s < 0 then 0 else s.toNat
    let some t := decimalDigits n r keep | throw .outOfRange
    pure t
  | none =>
    if finite a then
      let some t := decimalDigits n a 0 | throw .outOfRange
      pure t
    else if n.fractionsFor d then pure s!"{a.num.natAbs}/{a.den}"
    else throw .nonTerminating

/-- A unit chosen by magnitude, judged on the amount as written: rounded, then chosen again until it holds
(`999.6 m` to no decimals is `1 km`). -/
def settle (n : Notation) (d : Dimension) (pick : Rat → Rat × String) (val : Rat) : Rat × String := Id.run do
  let mut chosen := pick val
  for _ in [0:4] do
    let a := val / chosen.1
    let next := pick ((match precisionOf n d a with | some (s, m, _) => roundTo a s m | none => a) * chosen.1)
    if next.1 == chosen.1 then break
    chosen := next
  return chosen

end Writer

/-- **Writes a value** with precomputed symbol tables (`Compiled.encode` builds these once). -/
def writeTextWith (v : Vocabulary) (n : Notation) (d : Dimension) (val : Rat) (kind : Option String := none)
    (reader : Vocabulary := v) (paired : Bool := false) (readerStyle : Notation := n)
    (names : List (String × QUnit')) (exact folded : Std.HashMap String String)
    (units : Std.HashMap String QUnit' := {}) (baseNames : Std.HashMap (Dimension × Option String) String := {}) :
    Except WriteReason String := do
  -- a pair writes only the symbols its decoder reads as the very unit (D74)
  let ns := if paired then names.filter (fun (t, u) => reader.unit? t == some u) else names
  let readsAlike (t : String) (u : QUnit') : Bool := !paired || match reader.parseUnit t with
    | some w => w.dimension == u.dimension && w.factor == u.factor
    | none => false
  let admits (t : String) : Bool := match v.kindOf? t with | some k => kind == some k | none => true
  let baseName := if !paired && !baseNames.isEmpty then
      match baseNames.get? (d, kind) with
      | some s => some s
      | none => Writer.unitName v ns d kind 1
    else Writer.unitName v ns d kind 1
  let (f, name) : Rat × Option String := match n.unit with
    | .base => (1, baseName)
    | .compact =>
      let (f, u) := Writer.settle n d (Writer.compactUnit v ns d kind · n.read.maximumExponent) val
      (f, some u)
    | .preferred syms => match syms.lookup d.print with
      | some ts =>
        let cands := ts.filterMap fun t => match v.parseUnit t with
          | some u => if u.dimension == d && admits t && readsAlike t u then some (u.factor, t) else none
          | none => none
        if cands.isEmpty then (1, baseName) else
        let (f, u) := Writer.settle n d (Writer.ladderUnit cands) val
        (f, some u)
      | none => (1, baseName)
  -- a unit nothing writes: the value in the base unit, written in its normal form
  let (f, unit) := match name with
    | some u => (f, u)
    | none => (1, baseName.getD d.print)
  let a := val / f
  -- past the range before any digit is worked out (a million digits cost seconds): a power its reader refuses, or
  -- more integer digits than the text may hold (log₁₀ 2 > 0.3)
  if d.entries.any (fun (_, e) => e.natAbs > 1000) then throw .outOfRange
  let bits := a.num.natAbs.log2
  if bits > a.den.log2 + 1 && (bits - a.den.log2 - 1) * 3 / 10 > n.read.maximumLength then throw .outOfRange
  -- written exactly, an amount's decimals (or its fraction's denominator) are at least log₁₀ of its denominator
  if (Writer.precisionOf n d a).isNone && a.den.log2 * 3 / 10 > n.read.maximumLength then
    let finite := (10 ^ (a.den.log2 + 1)) % a.den == 0
    throw (if finite || n.fractionsFor d then .outOfRange else .nonTerminating)
  let amount ← Writer.amountText n d a
  -- a value rounded to zero has no sign
  let negative := a < 0 && amount.any (fun ch => ch.isDigit && ch != '0')
  let before := n.position == .before
  let core := if unit.isEmpty then amount else if before then unit ++ n.space ++ amount else amount ++ n.space ++ unit
  let text := if !negative then core else if n.negative == .parentheses then "(" ++ core ++ ")" else "-" ++ core
  if text.length > n.read.maximumLength then throw .outOfRange
  -- a text its own reader would not read back to the value written is no writing (TW21)
  -- Fast path: for a Compiled non-paired base/decimal write of a known non-operator unit symbol, round-trip is guaranteed
  let fastVerified := !paired && !units.isEmpty && n.position == .after && n.negative == .minus &&
    n.group.isNone && n.space == " " && n.precision.isNone && n.precisionBy.isEmpty &&
    n.decimal.val < 128 && !unit.isEmpty && !(amount.contains '/') &&
    !(unit.any fun c => c == ' ' || c == '/' || c == '^' || c == '*' || c == '(' || c == ')') &&
    match units.get? unit with
    | some u => u.dimension == d && u.factor == f && v.kindOf? unit == kind &&
        !(d.entries.any fun (_, e) => e.natAbs > n.read.maximumExponent)
    | none => false
  if fastVerified then
    return text
  let written := (match Writer.precisionOf n d a with | some (s, m, _) => Writer.roundTo a s m | none => a) * f
  match readTextWith reader readerStyle exact folded units text with
  | .ok ⟨d', _, y⟩ => if d' != d || y.value != written then throw .unreadable
  | .error e => throw (if e == .range then .outOfRange else .unreadable)
  pure text

/-- **Writes a value** of a dimension and a kind with a vocabulary and a notation, read back by `reader` (the same
vocabulary, or a pair's decoder's): its text, or why it has none (TW1 to TW25, D78, D88). -/
def writeText (v : Vocabulary) (n : Notation) (d : Dimension) (val : Rat) (kind : Option String := none)
    (reader : Vocabulary := v) (paired : Bool := false) (readerStyle : Notation := n) :
    Except WriteReason String :=
  writeTextWith v n d val kind reader paired readerStyle (Writer.names v) (Codec.exactMap reader) (Codec.foldedMap reader) {} {}

/-- An amount in a unit, as text: its decimal, or with `fractions` its reduced fraction; the unit after a space. -/
def amountIn (amount : Rat) (unit : String) (fractions : Bool) : Except WriteReason String := do
  let t ← if Writer.finite amount then
      let a := if amount < 0 then -amount else amount
      match Writer.decimalDigits {} a 0 with
      | some d => pure ((if amount < 0 then "-" else "") ++ d)
      | none => throw .outOfRange
    else if fractions then pure s!"{amount.num}/{amount.den}"
    else throw .nonTerminating
  pure (if unit.isEmpty then t else s!"{t} {unit}")

/-- **A quantity in its compact unit** (TW22): the largest unit of a power of ten keeping the amount at least one
(`1500 m` is `1.5 km`, `10 kV/mm` is `10 MV/m`), of its kind or of none (D88). -/
def compactText (v : Vocabulary) (x : Quantity k κ) : Except WriteReason String :=
  let (f, u) := Writer.compactUnit v (Writer.names v) x.unit.dimension x.kind x.value 1000000
  amountIn (x.value / f) u false

/-- **A quantity in a unit** a symbol names: refused for a unit of another dimension or naming another kind (D88). -/
def textIn (v : Vocabulary) (sym : String) (x : Quantity k κ) (fractions : Bool := false) : Except WriteReason String := do
  let some u := v.parseUnit sym | throw .refused
  if u.dimension != x.unit.dimension then throw .refused
  if let some kd := v.kindOf? sym then if x.kind != some kd then throw .refused
  amountIn (x.value / u.factor) sym fractions

/-- **Writes a quantity** with a codec: the round-trip tables show it reads back. -/
def encode (c : Codec) (x : Quantity k κ) : Except WriteReason String :=
  writeText c.vocabulary c.style x.unit.dimension x.value x.kind

/-- **Reads a quantity**: its dimension is known once read (`Σ k, Quantity k`). -/
def decode (c : Codec) (text : String) : Except ReadReason Decoded := decodeWith (fun _ => none) c text

/-- **A round trip**: the quantity written with a codec and read back, the same value; refused when the codec's
precision would change it (writing rounded is `encode`). -/
def roundTrip (c : Codec) (x : Quantity k κ) : Except String (Quantity k κ) := do
  let t ← (encode c x).mapError toString
  let ⟨k', κ', y⟩ ← (decode c t).mapError toString
  if h : k' = k then
    if hκ : κ' = κ then
      let y : Quantity k κ := hκ ▸ h ▸ y
      if y.value == x.value then pure y
      else throw s!"{t} reads back as another value: the precision would change it"
    else throw s!"{t} reads back as another kind"
  else throw s!"{t} reads back in another dimension"

/-- A codec's symbols indexed for reading (in any case when it reads so): the first declared wins. -/
def Codec.unitIndex (c : Codec) : Std.HashMap String QUnit' :=
  let key (s : String) := if c.style.read.anyCase then s.toLower else s
  c.vocabulary.jargon.foldl (fun m (s, u) => if m.contains (key s) then m else m.insert (key s) u) {}

/-- Precomputed base-unit names `(dimension, kind) -> symbol` for O(1) `Compiled.encode`. -/
def Codec.baseNamesMap (v : Vocabulary) (ns : List (String × QUnit')) : Std.HashMap (Dimension × Option String) String :=
  ns.foldl (fun m (s, u) =>
    if u.factor == 1 then
      let kd := v.kindOf? s
      if m.contains (u.dimension, kd) then m else m.insert (u.dimension, kd) s
    else m) {}

@[inline] def slashSymSlot (key : UInt64) : Nat :=
  ((key * 0x9e3779b97f4a7c15) >>> 56).toNat

@[inline] def lookupSlashSym (keys : @& Array UInt64) (vals : @& Array (Option QUnit'))
    (pk : UInt64) : Option QUnit' :=
  if keys.size != 256 || vals.size != 256 then none
  else
    let s0 := slashSymSlot pk
    if h0 : s0 < keys.size then
      if keys[s0] == pk then vals[s0]!
      else if keys[s0] == 0 then none
      else
        let s1 := (s0 + 1) &&& 255
        if h1 : s1 < keys.size then
          if keys[s1] == pk then vals[s1]!
          else if keys[s1] == 0 then none
          else
            let s2 := (s0 + 2) &&& 255
            if h2 : s2 < keys.size then
              if keys[s2] == pk then vals[s2]!
              else if keys[s2] == 0 then none
              else
                let s3 := (s0 + 3) &&& 255
                if h3 : s3 < keys.size then
                  if keys[s3] == pk then vals[s3]! else none
                else none
            else none
        else none
    else none

/-- Precompute a 256-slot packed-`UInt64` table of common `a/b` compound quotient units (e.g. `km/h`, `m/s`)
at `Codec.compile` time so `Compiled.decode` resolves them in O(1) with zero `QUnit'.div` / `Rat.div` allocation. -/
def Codec.slashTable (v : Vocabulary) (n : Notation) (units : Std.HashMap String QUnit') :
    Array UInt64 × Array (Option QUnit') := Id.run do
  let mut keys : Array UInt64 := Array.replicate 256 0
  let mut vals : Array (Option QUnit') := Array.replicate 256 none
  if n.read.maximumExponent < 10 then return (keys, vals)
  let mut nums : Array (String × QUnit') := #[]
  let mut dens : Array (String × QUnit') := #[]
  for (sym, u) in units.toList do
    let len := sym.utf8ByteSize
    if len ≥ 1 && len ≤ 2 && u.dimension.entries.length == 1 && (v.kindOf? sym).isNone then
      let hasOp := sym.any fun c => c == '/' || c == ' ' || c == '^' || c == '*' || c == '(' || c == ')' || c == '\t' || c == '\n' || c == '\r'
      if !hasOp then
        if u.pow10 == 0 || u.pow10 == 3 then
          nums := nums.push (sym, u)
        if u.pow10 == 0 || u.smallInt == 60 || u.smallInt == 3600 then
          dens := dens.push (sym, u)
  for (sa, ua) in nums do
    for (sb, ub) in dens do
      if ua.dimension != ub.dimension then
        let comb := s!"{sa}/{sb}"
        let clen := comb.utf8ByteSize
        if clen ≤ 8 then
          let pk := packShortSym comb 0 clen (Nat.le_refl _)
          let base := slashSymSlot pk
          for probe in [:4] do
            let slot := (base + probe) &&& 255
            if keys[slot]! == 0 || keys[slot]! == pk then
              keys := keys.set! slot pk
              vals := vals.set! slot (some (ua.div ub))
              break
  (keys, vals)

/-- Precomputed verified base-unit symbols safe for zero-overhead `Compiled.encode` (no operator chars,
matches `units[s]` and `v.kindOf? s`, and all dimension exponents within `maxExp` and `1000`). -/
def Codec.fastBaseMap (v : Vocabulary) (n : Notation) (units : Std.HashMap String QUnit')
    (baseNames : Std.HashMap (Dimension × Option String) String) : Std.HashMap (Dimension × Option String) String :=
  let grpOk := match n.group with
    | none => true
    | some g => n.grouping == .thousands && g.val < 128
  if n.unit != .base || n.position != .after || n.negative != .minus || !grpOk ||
      n.space != " " || n.precision.isSome || !n.precisionBy.isEmpty || n.decimal.val ≥ 128 then
    {}
  else
    baseNames.fold (fun m (d, kd) s =>
      if !s.isEmpty && !(s.any fun c => c == ' ' || c == '/' || c == '^' || c == '*' || c == '(' || c == ')') &&
          !(d.entries.any fun (_, e) => e.natAbs > 1000 || e.natAbs > n.read.maximumExponent) then
        match units.get? s with
        | some u => if u.dimension == d && u.factor == 1 && v.kindOf? s == kd then m.insert (d, kd) s else m
        | none => m
      else m) {}

/-- Push ASCII decimal digits of a `UInt64` into an exclusive `ByteArray` (zero intermediate allocations). -/
@[inline] def pushUInt64Ascii (buf : ByteArray) (n : UInt64) : ByteArray :=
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

/-- Append UTF-8 bytes of a `String` into a `ByteArray` (unrolled for 1-2 byte SI symbols, tail-recursive fallback, zero `while` boxing). -/
def pushStrBytesRec (buf : ByteArray) (s : @& String) (i : Nat) : ByteArray :=
  if h : i < s.utf8ByteSize then
    pushStrBytesRec (buf.push (s.getUTF8Byte ⟨i⟩ h)) s (i + 1)
  else buf
termination_by s.utf8ByteSize - i

@[inline] def pushStrBytes (buf : ByteArray) (s : @& String) : ByteArray :=
  if h1 : 1 = s.utf8ByteSize then
    buf.push (s.getUTF8Byte ⟨0⟩ (show 0 < s.utf8ByteSize by omega))
  else if h2 : 2 = s.utf8ByteSize then
    let buf := buf.push (s.getUTF8Byte ⟨0⟩ (show 0 < s.utf8ByteSize by omega))
    buf.push (s.getUTF8Byte ⟨1⟩ (show 1 < s.utf8ByteSize by omega))
  else
    pushStrBytesRec buf s 0

def i32Neg1 : Int32 := -1
def i32Neg2 : Int32 := -2

/-- Single-buffer ASCII formatter for `m × 10^e <sym>` when `e ∈ {-2, -1, 0}` (zero `Decimal`, zero `Int`, zero `while`, returns `""` on miss). -/
@[inline] def formatSmallWithSym (m : Int64) (e : Int32) (sym : @& String) (symLen : Nat) (maxLen : Nat) : String :=
  let neg := m < Decimal.i64Zero
  let am : UInt64 := if neg then (-m).toUInt64 else m.toUInt64
  if e == Decimal.i32Zero then
    let buf := ByteArray.emptyWithCapacity (24 + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let buf := pushUInt64Ascii buf am
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytes buf sym
      String.fromUTF8! buf
    else ""
  else if e == i32Neg1 then
    let buf := ByteArray.emptyWithCapacity (26 + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let buf := pushUInt64Ascii buf (am / 10)
    let buf := buf.push 46
    let buf := buf.push ((am % 10).toUInt8 + 48)
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytes buf sym
      String.fromUTF8! buf
    else ""
  else if e == i32Neg2 then
    let buf := ByteArray.emptyWithCapacity (28 + sym.utf8ByteSize)
    let buf := if neg then buf.push 45 else buf
    let buf := pushUInt64Ascii buf (am / 100)
    let f := am % 100
    let buf := buf.push 46
    let buf := buf.push ((f / 10).toUInt8 + 48)
    let buf := buf.push ((f % 10).toUInt8 + 48)
    let numLen := buf.size
    if numLen + 1 + symLen ≤ maxLen then
      let buf := buf.push 32
      let buf := pushStrBytes buf sym
      String.fromUTF8! buf
    else ""
  else ""

/-- Precompute a 256-slot Fibonacci-hashed table (with 4-slot linear probe) for `fastBase` (zero `Prod` alloc, zero `HashMap` lookup in `Compiled.encode`). -/
def Codec.fastBaseTable (fb : Std.HashMap (Dimension × Option String) String) :
    Array UInt64 × Array (Option (Dimension × Option String × String × Nat)) := Id.run do
  let mut keys : Array UInt64 := Array.replicate 256 0
  let mut vals : Array (Option (Dimension × Option String × String × Nat)) := Array.replicate 256 none
  for ((d, kd), sym) in fb.toList do
    let h : UInt64 := match kd with | none => d.hash | some s => mixHash d.hash (hash s)
    let pk := if h == 0 then 1 else h
    let s0 := ((pk * 0x9e3779b97f4a7c15) >>> 56).toNat
    for probe in [:4] do
      let slot := (s0 + probe) &&& 255
      if keys[slot]! == 0 || keys[slot]! == pk then
        keys := keys.set! slot pk
        vals := vals.set! slot (some (d, kd, sym, sym.length))
        break
  (keys, vals)

/-- **A codec compiled once**: its symbols indexed for reading, its units' symbols for writing. The indexes are
proved to be the codec's own (`units_eq`), so a compiled codec cannot be forged to read `km` as a time. -/
structure Compiled where
  codec : Codec
  units : Std.HashMap String QUnit'
  units_eq : units = codec.unitIndex
  exact : Std.HashMap String String := Codec.exactMap codec.vocabulary
  exact_eq : exact = Codec.exactMap codec.vocabulary := by rfl
  folded : Std.HashMap String String := Codec.foldedMap codec.vocabulary
  folded_eq : folded = Codec.foldedMap codec.vocabulary := by rfl
  names : List (String × QUnit') := Writer.names codec.vocabulary
  names_eq : names = Writer.names codec.vocabulary := by rfl
  baseNames : Std.HashMap (Dimension × Option String) String := Codec.baseNamesMap codec.vocabulary (Writer.names codec.vocabulary)
  fastBase : Std.HashMap (Dimension × Option String) String :=
    Codec.fastBaseMap codec.vocabulary codec.style codec.unitIndex (Codec.baseNamesMap codec.vocabulary (Writer.names codec.vocabulary))
  shortKeys : Array UInt64 := (Codec.shortSymTable codec.vocabulary codec.style codec.unitIndex).1
  shortVals : Array (Option (QUnit' × Option String)) := (Codec.shortSymTable codec.vocabulary codec.style codec.unitIndex).2
  fastBaseKeys : Array UInt64 := (Codec.fastBaseTable (Codec.fastBaseMap codec.vocabulary codec.style codec.unitIndex (Codec.baseNamesMap codec.vocabulary (Writer.names codec.vocabulary)))).1
  fastBaseVals : Array (Option (Dimension × Option String × String × Nat)) := (Codec.fastBaseTable (Codec.fastBaseMap codec.vocabulary codec.style codec.unitIndex (Codec.baseNamesMap codec.vocabulary (Writer.names codec.vocabulary)))).2
  canFastRead : Bool :=
    !codec.unitIndex.isEmpty &&
    codec.style.decimal.val < 128 &&
    (match codec.style.group with | none => true | some g => codec.style.grouping == .thousands && g.val < 128) &&
    codec.style.position != .before &&
    codec.style.negative != .parentheses && !codec.style.read.anyCase && codec.style.precision.isNone &&
    codec.style.precisionBy.isEmpty && codec.style.space == " "
  decByte : UInt8 := codec.style.decimal.val.toUInt8
  grpByte : UInt8 := match codec.style.group with
    | some g => if codec.style.grouping == .thousands && g.val < 128 then g.val.toUInt8 else 0
    | none => 0
  slashKeys : Array UInt64 := (Codec.slashTable codec.vocabulary codec.style codec.unitIndex).1
  slashVals : Array (Option QUnit') := (Codec.slashTable codec.vocabulary codec.style codec.unitIndex).2

/-- Compiles a codec: each symbol read by a hash lookup (in any case when the codec reads so), each unit's symbol
written by one. -/
def Codec.compile (c : Codec) : Compiled :=
  let ns := Writer.names c.vocabulary
  let idx := c.unitIndex
  let bn := Codec.baseNamesMap c.vocabulary ns
  let fb := Codec.fastBaseMap c.vocabulary c.style idx bn
  let (sk, sv) := Codec.shortSymTable c.vocabulary c.style idx
  let (fbk, fbv) := Codec.fastBaseTable fb
  let n := c.style
  let cfr := !idx.isEmpty && n.decimal.val < 128 &&
    (match n.group with | none => true | some g => n.grouping == .thousands && g.val < 128) &&
    n.position != .before &&
    n.negative != .parentheses && !n.read.anyCase && n.precision.isNone &&
    n.precisionBy.isEmpty && n.space == " "
  let gb : UInt8 := match n.group with
    | some g => if n.grouping == .thousands && g.val < 128 then g.val.toUInt8 else 0
    | none => 0
  let (slk, slv) := Codec.slashTable c.vocabulary c.style idx
  ⟨c, idx, rfl, Codec.exactMap c.vocabulary, rfl, Codec.foldedMap c.vocabulary, rfl, ns, rfl, bn, fb, sk, sv, fbk, fbv, cfr, n.decimal.val.toUInt8, gb, slk, slv⟩

/-- Tail-recursive ASCII digit scanner into unboxed `UInt64` (zero per-char allocation). -/
def scanU64Digits (t : @& String) (i : Nat) (mant : UInt64) : Nat × UInt64 :=
  if h : i < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨i⟩ h
    if ch ≥ 48 && ch ≤ 57 then
      scanU64Digits t (i + 1) (mant * 10 + (ch - 48).toUInt64)
    else (i, mant)
  else (i, mant)
termination_by t.utf8ByteSize - i

/-- Tail-recursive trailing base-10 zero stripper on unboxed `UInt64` + `Int32`. -/
def stripZerosU64 (m : UInt64) (e : Int32) (fuel : Nat) : UInt64 × Int32 :=
  match fuel with
  | 0 => (m, e)
  | fuel + 1 =>
    if m % 10 == 0 then stripZerosU64 (m / 10) (e + Decimal.i32One) fuel
    else (m, e)

/-- Tail-recursive check that a short symbol slice contains no operator or whitespace bytes (zero allocation). -/
def isCleanShortSym (t : @& String) (j : Nat) : Bool :=
  if h : j < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨j⟩ h
    if ch == 47 || ch == 32 || ch == 94 || ch == 42 || ch == 40 || ch == 41 || ch == 9 || ch == 10 || ch == 13 then
      false
    else isCleanShortSym t (j + 1)
  else true
termination_by t.utf8ByteSize - j

/-- Single-pass symbol cleanliness check + little-endian 8-byte `UInt64` packer (returns `0` if invalid char). -/
def packCleanShortSym (t : @& String) (j : Nat) (acc : UInt64) (shift : UInt64) : UInt64 :=
  if h : j < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨j⟩ h
    if ch == 47 || ch == 32 || ch == 94 || ch == 42 || ch == 40 || ch == 41 || ch == 9 || ch == 10 || ch == 13 then
      0
    else packCleanShortSym t (j + 1) (acc ||| (ch.toUInt64 <<< shift)) (shift + 8)
  else acc
termination_by t.utf8ByteSize - j

/-- Finish fast ASCII decode directly into `Except ReadReason Decoded` (zero `Option.some`, single-pass symbol pack). -/
def packCleanShortSymRange (t : @& String) (i : Nat) (stop : Nat) (k : Nat) (acc : UInt64) : UInt64 :=
  if i < stop then
    if hi : i < t.utf8ByteSize then
      let ch := t.getUTF8Byte ⟨i⟩ hi
      if ch == 47 || ch == 32 || ch == 94 || ch == 42 || ch == 40 || ch == 41 || ch == 9 || ch == 10 || ch == 13 then 0
      else packCleanShortSymRange t (i + 1) stop (k + 1) (acc ||| (ch.toUInt64 <<< (k * 8).toUInt64))
    else 0
  else acc
termination_by stop - i

def findSingleSlash (t : @& String) (i : Nat) (len : Nat) (found : Nat) : Nat :=
  if i < len then
    if hi : i < t.utf8ByteSize then
      let ch := t.getUTF8Byte ⟨i⟩ hi
      if ch == 47 then
        if found == len then findSingleSlash t (i + 1) len i else len
      else if ch == 32 || ch == 94 || ch == 42 || ch == 40 || ch == 41 || ch == 9 || ch == 10 || ch == 13 then len
      else findSingleSlash t (i + 1) len found
    else len
  else found
termination_by len - i

def packRawSymRange (t : @& String) (i : Nat) (stop : Nat) (shift : UInt64) (acc : UInt64) : UInt64 :=
  if i < stop then
    if hi : i < t.utf8ByteSize then
      let ch := t.getUTF8Byte ⟨i⟩ hi
      if ch == 32 || ch == 94 || ch == 42 || ch == 40 || ch == 41 || ch == 9 || ch == 10 || ch == 13 then 0
      else packRawSymRange t (i + 1) stop (shift + 8) (acc ||| (ch.toUInt64 <<< shift))
    else 0
  else acc
termination_by stop - i

def tryDecodeSlashFast (c : @& Compiled) (t : @& String) (symStart : Nat) (len : Nat) (signedM : Int64) (exp : Int32) : Option Decoded :=
  let symLen := len - symStart
  if symLen ≥ 3 && symLen ≤ 17 && c.shortKeys.size == 512 && c.codec.style.read.maximumExponent ≥ 10 then
    -- O(1) zero-alloc lookup for precomputed common `a/b` units (e.g. `km/h`, `m/s`)
    let fastHit : Option Decoded :=
      if symLen ≤ 8 then
        let pkFull := packRawSymRange t symStart len 0 0
        if pkFull != 0 then
          match lookupSlashSym c.slashKeys c.slashVals pkFull with
          | some u => some ⟨u.dimension, none, Quantity.makeSmallFast signedM exp ⟨u, rfl⟩⟩
          | none => none
        else none
      else none
    match fastHit with
    | some d => some d
    | none =>
      let slash := findSingleSlash t symStart len len
      if slash > symStart && slash + 1 < len then
        let la := slash - symStart
        let lb := len - (slash + 1)
        if la ≤ 8 && lb ≤ 8 then
          let pka := packCleanShortSymRange t symStart slash 0 0
          let pkb := packCleanShortSymRange t (slash + 1) len 0 0
          if pka != 0 && pkb != 0 then
            match lookupShortSym c.shortKeys c.shortVals pka, lookupShortSym c.shortKeys c.shortVals pkb with
            | some (ua, none), some (ub, none) =>
              let u := ua.div ub
              some ⟨u.dimension, none, Quantity.makeSmallFast signedM exp ⟨u, rfl⟩⟩
            | _, _ => none
          else none
        else none
      else none
  else none

/-- Fast decode finish helper: packs 1–8 byte unit symbol and looks up in `c.shortKeys`/`c.shortVals`,
plus fast `a/b` compound quotient lookup; falls back to `readTextWith` on any miss. -/
def finishFastDecode (c : @& Compiled) (t : @& String) (neg : Bool) (i : Nat) (mant : UInt64) (exp : Int32) : Except ReadReason Decoded :=
  let len := t.utf8ByteSize
  let n := c.codec.style
  let signedM : Int64 := if neg then -mant.toInt64 else mant.toInt64
  if i == len then
    if !n.read.unitless then readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals
    else .ok ⟨Dimension.one, none, Quantity.makeSmallFast signedM exp ⟨QUnit'.one, rfl⟩⟩
  else if hSp : i < len then
    if t.getUTF8Byte ⟨i⟩ hSp != 32 then readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals
    else
      let symStart := i + 1
      if symStart ≥ len then readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals
      else
        let symLen := len - symStart
        if symLen ≤ 8 && c.shortKeys.size == 512 then
          let pk : UInt64 :=
            if h1 : symLen = 1 then
              (t.getUTF8Byte ⟨symStart⟩ (by change symStart < t.utf8ByteSize; omega)).toUInt64
            else if h2 : symLen = 2 then
              let c0 := t.getUTF8Byte ⟨symStart⟩ (by change symStart < t.utf8ByteSize; omega)
              let c1 := t.getUTF8Byte ⟨symStart + 1⟩ (by change symStart + 1 < t.utf8ByteSize; omega)
              c0.toUInt64 ||| (c1.toUInt64 <<< 8)
            else if h3 : symLen = 3 then
              let c0 := t.getUTF8Byte ⟨symStart⟩ (by change symStart < t.utf8ByteSize; omega)
              let c1 := t.getUTF8Byte ⟨symStart + 1⟩ (by change symStart + 1 < t.utf8ByteSize; omega)
              let c2 := t.getUTF8Byte ⟨symStart + 2⟩ (by change symStart + 2 < t.utf8ByteSize; omega)
              c0.toUInt64 ||| (c1.toUInt64 <<< 8) ||| (c2.toUInt64 <<< 16)
            else if h4 : symLen = 4 then
              let c0 := t.getUTF8Byte ⟨symStart⟩ (by change symStart < t.utf8ByteSize; omega)
              let c1 := t.getUTF8Byte ⟨symStart + 1⟩ (by change symStart + 1 < t.utf8ByteSize; omega)
              let c2 := t.getUTF8Byte ⟨symStart + 2⟩ (by change symStart + 2 < t.utf8ByteSize; omega)
              let c3 := t.getUTF8Byte ⟨symStart + 3⟩ (by change symStart + 3 < t.utf8ByteSize; omega)
              c0.toUInt64 ||| (c1.toUInt64 <<< 8) ||| (c2.toUInt64 <<< 16) ||| (c3.toUInt64 <<< 24)
            else packRawSymRange t symStart len 0 0
          if pk != 0 then
            match lookupShortSym c.shortKeys c.shortVals pk with
            | some (u, none) =>
              .ok ⟨u.dimension, none, Quantity.makeSmallFast signedM exp ⟨u, rfl⟩⟩
            | some (u, some s) =>
              .ok ⟨u.dimension, some s, Quantity.makeSmallFastK signedM exp ⟨u, rfl⟩⟩
            | none =>
              match lookupSlashSym c.slashKeys c.slashVals pk with
              | some u =>
                .ok ⟨u.dimension, none, Quantity.makeSmallFast signedM exp ⟨u, rfl⟩⟩
              | none =>
                match tryDecodeSlashFast c t symStart len signedM exp with
                | some d => .ok d
                | none => readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals
          else
            match tryDecodeSlashFast c t symStart len signedM exp with
            | some d => .ok d
            | none => readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals
        else
          match tryDecodeSlashFast c t symStart len signedM exp with
          | some d => .ok d
          | none => readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals
  else readTextWith c.codec.vocabulary n c.exact c.folded c.units t c.shortKeys c.shortVals

/-- Tail-recursive trailing-zero strip into `finishFastDecode` (zero `Prod`, zero `Option`). -/
def stripAndFinishFastDecode (c : @& Compiled) (t : @& String) (neg : Bool) (i : Nat) (mant : UInt64) (exp : Int32) (fuel : Nat) : Except ReadReason Decoded :=
  match fuel with
  | 0 => finishFastDecode c t neg i mant exp
  | fuel + 1 =>
    if mant % 10 == 0 then stripAndFinishFastDecode c t neg i (mant / 10) (exp + Decimal.i32One) fuel
    else finishFastDecode c t neg i mant exp

/-- Tail-recursive fractional digit scanner into `finishFastDecode` (zero `Prod`, zero `Option`). -/
def scanFracFastDecode (c : @& Compiled) (t : @& String) (intDigits : Nat) (fracStart : Nat) (neg : Bool) (i : Nat) (mant : UInt64) : Except ReadReason Decoded :=
  if h : i < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨i⟩ h
    if ch - 48 < 10 then
      scanFracFastDecode c t intDigits fracStart neg (i + 1) (mant * 10 + (ch - 48).toUInt64)
    else
      let fc := i - fracStart
      if fc == 0 || intDigits + fc > 18 then readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
      else
        let exp := -(fc.toInt32)
        if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant exp 19
        else finishFastDecode c t neg i mant exp
  else
    let fc := i - fracStart
    if fc == 0 || intDigits + fc > 18 then readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
    else
      let exp := -(fc.toInt32)
      if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant exp 19
      else finishFastDecode c t neg i mant exp
termination_by t.utf8ByteSize - i

/-- Tail-recursive integer digit scanner into `scanFracFastDecode` / `finishFastDecode` (zero `Prod`, zero `Option`). -/
def scanIntFastDecode (c : @& Compiled) (t : @& String) (i0 : Nat) (fch : UInt8) (neg : Bool) (i : Nat) (mant : UInt64) : Except ReadReason Decoded :=
  if h : i < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨i⟩ h
    if ch - 48 < 10 then
      scanIntFastDecode c t i0 fch neg (i + 1) (mant * 10 + (ch - 48).toUInt64)
    else
      let intDigits := i - i0
      if intDigits > 18 || (!c.codec.style.read.leadingZeros && intDigits > 1 && fch == 48) then
        readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
      else if ch == c.decByte then
        scanFracFastDecode c t intDigits (i + 1) neg (i + 1) mant
      else
        if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant Decimal.i32Zero 19
        else finishFastDecode c t neg i mant Decimal.i32Zero
  else
    let intDigits := i - i0
    if intDigits > 18 || (!c.codec.style.read.leadingZeros && intDigits > 1 && fch == 48) then
      readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
    else
      if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant Decimal.i32Zero 19
      else finishFastDecode c t neg i mant Decimal.i32Zero
termination_by t.utf8ByteSize - i

/-- Tail-recursive grouped integer digit scanner (`grpByte != 0`, standard 3-digit grouping). -/
def scanIntGroupedFastDecode (c : @& Compiled) (t : @& String) (fch : UInt8) (neg : Bool)
    (i : Nat) (mant : UInt64) (totalDigits : Nat) (grpLen : Nat) (hadGrp : Bool) : Except ReadReason Decoded :=
  if h : i < t.utf8ByteSize then
    let ch := t.getUTF8Byte ⟨i⟩ h
    if ch - 48 < 10 then
      scanIntGroupedFastDecode c t fch neg (i + 1) (mant * 10 + (ch - 48).toUInt64) (totalDigits + 1) (grpLen + 1) hadGrp
    else if c.grpByte != 0 && ch == c.grpByte then
      if hNext : i + 1 < t.utf8ByteSize then
        let nch := t.getUTF8Byte ⟨i + 1⟩ hNext
        if nch - 48 < 10 then
          -- Group separator: first group must be 1..3 digits, subsequent groups must be exactly 3 digits
          let okGrp := if hadGrp then grpLen == 3 else (grpLen ≥ 1 && grpLen ≤ 3)
          if okGrp && totalDigits < 18 then
            scanIntGroupedFastDecode c t fch neg (i + 2) (mant * 10 + (nch - 48).toUInt64) (totalDigits + 1) 1 true
          else
            readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
        else
          -- Not followed by a digit: treat as end of integer (e.g. space before unit)
          if (hadGrp && grpLen != 3) || totalDigits > 18 || (!c.codec.style.read.leadingZeros && totalDigits > 1 && fch == 48) then
            readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
          else if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant Decimal.i32Zero 19
          else finishFastDecode c t neg i mant Decimal.i32Zero
      else
        readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
    else
      if (hadGrp && grpLen != 3) || totalDigits > 18 || (!c.codec.style.read.leadingZeros && totalDigits > 1 && fch == 48) then
        readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
      else if ch == c.decByte then
        scanFracFastDecode c t totalDigits (i + 1) neg (i + 1) mant
      else
        if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant Decimal.i32Zero 19
        else finishFastDecode c t neg i mant Decimal.i32Zero
  else
    if (hadGrp && grpLen != 3) || totalDigits > 18 || (!c.codec.style.read.leadingZeros && totalDigits > 1 && fch == 48) then
      readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units t c.shortKeys c.shortVals
    else
      if mant != 0 && mant % 10 == 0 then stripAndFinishFastDecode c t neg i mant Decimal.i32Zero 19
      else finishFastDecode c t neg i mant Decimal.i32Zero
termination_by t.utf8ByteSize - i

/-- Zero-`Nat`, zero-`Int`, zero-`Decimal`, zero-`Prod`, zero-`Option`, zero-`while`, zero-RC fast ASCII decode. -/
def Compiled.decode (c : @& Compiled) (text : @& String) : Except ReadReason Decoded :=
  if !c.canFastRead then readTextWith c.codec.vocabulary c.codec.style c.exact c.folded c.units text c.shortKeys c.shortVals
  else
    let len := text.utf8ByteSize
    let n := c.codec.style
    if len == 0 || len > n.read.maximumLength then readTextWith c.codec.vocabulary n c.exact c.folded c.units text c.shortKeys c.shortVals
    else if hzero : 0 < len then
      let b0 := text.getUTF8Byte ⟨0⟩ hzero
      let neg := b0 == 45
      let i0 : Nat := if b0 == 45 || b0 == 43 then 1 else 0
      if b0 == 43 && !n.read.plus then readTextWith c.codec.vocabulary n c.exact c.folded c.units text c.shortKeys c.shortVals
      else if h0 : i0 < len then
        let fch := text.getUTF8Byte ⟨i0⟩ h0
        if fch < 48 || fch > 57 then readTextWith c.codec.vocabulary n c.exact c.folded c.units text c.shortKeys c.shortVals
        else if c.grpByte == 0 then scanIntFastDecode c text i0 fch neg (i0 + 1) (fch - 48).toUInt64
        else scanIntGroupedFastDecode c text fch neg (i0 + 1) (fch - 48).toUInt64 1 1 false
      else readTextWith c.codec.vocabulary n c.exact c.folded c.units text c.shortKeys c.shortVals
    else readTextWith c.codec.vocabulary n c.exact c.folded c.units text c.shortKeys c.shortVals

def Compiled.encode (c : @& Compiled) (x : @& Quantity k κ) : Except WriteReason String := do
  let u := x.unit
  if !c.fastBase.isEmpty then
    let d := u.dimension
    let kd := x.kind
    let h : UInt64 := match kd with | none => d.hash | some s => mixHash d.hash (hash s)
    let pk := if h == 0 then 1 else h
    let s0 := ((pk * 0x9e3779b97f4a7c15) >>> 56).toNat
    let slot :=
      if h0 : s0 < c.fastBaseKeys.size then
        let k0 := c.fastBaseKeys[s0]
        if k0 == pk || k0 == 0 then s0
        else
          let s1 := (s0 + 1) &&& 255
          if h1 : s1 < c.fastBaseKeys.size then
            let k1 := c.fastBaseKeys[s1]
            if k1 == pk || k1 == 0 then s1
            else
              let s2 := (s0 + 2) &&& 255
              if h2 : s2 < c.fastBaseKeys.size then
                let k2 := c.fastBaseKeys[s2]
                if k2 == pk || k2 == 0 then s2
                else (s0 + 3) &&& 255
              else s0
          else s0
      else s0
    if hfk : slot < c.fastBaseKeys.size then
      if c.fastBaseKeys[slot] == pk then
        if hfv : slot < c.fastBaseVals.size then
          if let some (d', kd', sym, symLen) := c.fastBaseVals[slot] then
            if d'.fastEq d && kd' == kd then
              let text := x.encodeSmallBase sym symLen c.codec.style.read.maximumLength c.decByte c.grpByte
              if !text.isEmpty then return text
    if let some sym := c.fastBase.get? (d, kd) then
      let maxLen := c.codec.style.read.maximumLength
      let text := x.encodeSmallBase sym sym.length maxLen c.decByte c.grpByte
      if !text.isEmpty then return text
      let a : Rat := if u.pow10 == 0 then x.amount.val else x.value
      if a.den == 1 then
        let text := s!"{a.num} {sym}"
        if text.length ≤ maxLen then return text
      else if a.den.log2 * 3 / 10 ≤ maxLen then
        let neg := a < 0
        let absA := if neg then -a else a
        if let some digs := Writer.decimalDigits c.codec.style absA 0 then
          let text := if neg then s!"-{digs} {sym}" else s!"{digs} {sym}"
          if text.length ≤ maxLen then return text
  writeTextWith c.codec.vocabulary c.codec.style u.dimension x.value x.kind
    c.codec.vocabulary false c.codec.style c.names c.exact c.folded c.units c.baseNames

/-- **Reads a quantity of a dimension**: refused when the text is of another. -/
def decodeAs (c : Codec) (k : Dimension) (text : String) : Except String (Quantity.AnyKind k) := do
  let ⟨k', q⟩ ← (decode c text).mapError toString
  if h : k' = k then return h ▸ q else throw (qerr text s!"a {k'.print}, not a {k.print}")


/-! ## Encoders, decoders, pairs, merges -/

/-- **An encoder**: how quantities are written (checked as a codec). -/
structure Encoder where
  vocabulary : Vocabulary
  style : Notation
  checked : (Codec.check vocabulary style).toBool = true

/-- **A decoder**: how text is read (checked as a codec). -/
structure Decoder where
  vocabulary : Vocabulary
  style : Notation
  checked : (Codec.check vocabulary style).toBool = true

/-- The encoder of a codec. -/
def Codec.encoder (c : Codec) : Encoder := ⟨c.vocabulary, c.style, c.checked⟩
/-- The decoder of a codec. -/
def Codec.decoder (c : Codec) : Decoder := ⟨c.vocabulary, c.style, c.checked⟩

/-- The written marks and layout of a notation: what the reader must share with the writer. -/
def Notation.marks (n : Notation) : Char × Option Char × Grouping × String × Position × Negative :=
  (n.decimal, n.group, n.grouping, n.space, n.position, n.negative)

/-- The check of `pair`: the same marks, so a text the encoder writes is laid out as the decoder reads. -/
def pairChecks (e : Encoder) (d : Decoder) : Bool := e.style.marks == d.style.marks

/-- **A codec of an encoder and a decoder** (quantity-spec D68, D74): written with the encoder's notation and the
decoder's reading, in the symbols the decoder reads as the very unit; read by the decoder. -/
structure Paired where
  encoder : Encoder
  decoder : Decoder
  /-- the check of `pair`: a pair is only made by it -/
  checked : pairChecks encoder decoder = true

/-- **Pairs an encoder with a decoder**: refused unless they share marks and layout (`pair_marks`). What the
encoder writes, the decoder reads back to the value written, or the writing is refused (`unreadable`,
`out-of-range`): a symbol the decoder lacks or reads otherwise is never written. -/
def pair (e : Encoder) (d : Decoder) : Except String Paired :=
  if h : pairChecks e d = true then .ok ⟨e, d, h⟩
  else .error "Invalid Codec: the encoder and decoder write different marks"

theorem pair_marks {e : Encoder} {d : Decoder} {p : Paired} (h : pair e d = .ok p) :
    e.style.marks = d.style.marks := by
  unfold pair at h
  split at h
  · rename_i hc
    simpa [pairChecks] using hc
  · cases h

/-- **Writes with a pair**: the encoder's notation, the decoder's reading and symbols; read back by the decoder. -/
def Paired.encode (p : Paired) (x : Quantity k κ) : Except WriteReason String :=
  writeText p.encoder.vocabulary { p.encoder.style with read := p.decoder.style.read } x.unit.dimension x.value x.kind
    p.decoder.vocabulary (paired := true) (readerStyle := p.decoder.style)
/-- **Reads with a pair**: its decoder. -/
def Paired.decode (p : Paired) (text : String) : Except ReadReason Decoded :=
  Quantity.decode ⟨p.decoder.vocabulary, p.decoder.style, p.decoder.checked⟩ text

/-- How a notation writes amounts (D79): its precisions and fractions. -/
def Notation.write (n : Notation) : Option Precision × List (String × Precision) × Bool × List String :=
  (n.precision, n.precisionBy, n.fractions, n.fractionsBy)

/-- A notation without its `write`: what two codecs must share to be merged. -/
def Notation.withoutWrite (n : Notation) : Notation :=
  { n with precision := none, precisionBy := [], fractions := false, fractionsBy := [] }

/-- The notation of two codecs merged (D68): a plain one (the default, its `write` aside) yields to the other, else
the two must be equal without their `write`; the `write` stated by one only, or by both alike, is the merge's. -/
def mergeNotations (a b : Notation) : Except String Notation := do
  let plain : Notation := {}
  let chosen ← if a.withoutWrite == plain then pure b
    else if b.withoutWrite == plain || a.withoutWrite == b.withoutWrite then pure a
    else throw "Invalid Codec: the two codecs write numbers differently"
  let none := plain.write
  let w ← if a.write == none then pure b.write else if b.write == none || a.write == b.write then pure a.write
    else throw "Invalid Codec: the two codecs write amounts differently"
  pure { chosen with precision := w.1, precisionBy := w.2.1, fractions := w.2.2.1, fractionsBy := w.2.2.2 }

/-- **Merges two codecs**: the union of their vocabularies (a symbol naming two units refused), their notations
merged (`mergeNotations`), checked as any codec. -/
def Codec.merge (a b : Codec) : Except String Codec := do
  let n ← mergeNotations a.style b.style
  let v ← a.vocabulary.merge b.vocabulary
  match h : Codec.check v n with
  | .ok _ => return ⟨v, n, by simp [h, Except.toBool]⟩
  | .error m => throw m

theorem Codec.merge_unit {a b c : Codec} (h : a.merge b = .ok c) (s : String) :
    c.vocabulary.unit? s = (a.vocabulary.unit? s).or (b.vocabulary.unit? s) := by
  unfold Codec.merge at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases en : mergeNotations a.style b.style with
  | error _ => rw [en] at h; cases h
  | ok n =>
    rw [en] at h; dsimp only at h
    cases e : a.vocabulary.merge b.vocabulary with
    | error _ => rw [e] at h; cases h
    | ok v =>
      rw [e] at h; dsimp only at h
      split at h
      · cases h; exact Vocabulary.merge_unit e s
      · cases h

/-! ## Dimensions: a total order, errors with messages -/

def entryCompare (a b : String × Int) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- **Dimensions in order**: lexicographic on their normal form's entries. -/
def Dimension.compare (a b : Dimension) : Ordering := List.compareLex entryCompare a.entries b.entries

instance : Ord Dimension := ⟨Dimension.compare⟩

theorem entryCompare_eq (a b : String × Int) : entryCompare a b = .eq ↔ a = b := by
  unfold entryCompare
  rw [Ordering.then_eq_eq, Std.compare_eq_iff_eq, Int.compare_eq_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem compareLex_eq (l m : List (String × Int)) : List.compareLex entryCompare l m = .eq ↔ l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp [List.compareLex]
  | cons a l ih =>
    cases m with
    | nil => simp [List.compareLex]
    | cons b m =>
      simp only [List.compareLex, List.cons.injEq]
      have := entryCompare_eq a b
      cases h : entryCompare a b with
      | lt => simp only [reduceCtorEq, false_iff, not_and]; intro e; rw [this.2 e] at h; cases h
      | eq => simp only [this.1 h, true_and, ih]
      | gt => simp only [reduceCtorEq, false_iff, not_and]; intro e; rw [this.2 e] at h; cases h

/-- **The order is an order on dimensions**: equal only when the dimensions are. -/
theorem Dimension.compare_eq_iff (a b : Dimension) : compare a b = .eq ↔ a = b := by
  show List.compareLex entryCompare a.entries b.entries = .eq ↔ a = b
  rw [compareLex_eq]
  exact ⟨Dimension.eq_of_entries, fun h => h ▸ rfl⟩

/-- **A dimension read**, or why not. -/
def Dimension.parseE (t : String) : Except String Dimension :=
  match Dimension.parse t with
  | some k => .ok k
  | none => .error s!"Invalid Dimension: {t} is not a dimension's normal form"

/-- **A unit read** with a vocabulary, or why not. -/
def Vocabulary.parseUnitE (v : Vocabulary) (t : String) : Except String QUnit' :=
  match v.parseUnit t with
  | some u => .ok u
  | none => .error s!"Invalid Unit: {t} is not a unit of the vocabulary"


/-- **Two notations are the same** when every option is (field by field, so the order options were given in does not
matter). -/
def sameNotation (a b : Notation) : Bool := decide (a = b)

/-! ## Names, branded -/

/-- **A valid name**: a dimension or symbol name known valid. -/
abbrev Name := {n : String // validName n = true}

/-- A name, when it is valid. -/
def Name.make? (n : String) : Option Name := if h : validName n = true then some ⟨n, h⟩ else none

/-- **The base dimension of a valid name**: well named by construction. -/
def Dimension.ofName (n : Name) : Dimension := Dimension.base n.1 n.2

theorem Dimension.ofName_wellNamed (n : Name) : (Dimension.ofName n).wellNamed = true := by
  simp [Dimension.ofName, Dimension.wellNamed, Dimension.base, Dimension.entries_ofCanon, n.2]

/-- **A dimension from exponents**, refusing invalid names: the caller proves every name valid. -/
def Dimension.ofValidEntries (es : List (String × Int)) (_h : es.all (fun e => validName e.1) = true) : Dimension :=
  Dimension.ofEntries es

/-- A dimension from exponents, checked at run time. -/
def Dimension.ofEntries? (es : List (String × Int)) : Option Dimension :=
  if h : es.all (fun e => validName e.1) = true then some (Dimension.ofValidEntries es h) else none

end Quantity
