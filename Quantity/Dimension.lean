module

import all Init.Util

@[expose] public section
/-!
# Dimensions: one exponent map over named dimensions

Following ISO 80000, mp-units and pint, a quantity's dimension is one exponent map over
declared names (`Cents`, `Poste`, `m`, `l`), normalised: `Cents/Poste` is `{Cents: 1, Poste: -1}`, a plain number
`{}`. Products multiply maps (exponents add); a rate `{}` keeps a dimension. Dimensions are shared and normalised at both the type
and the value level (to save memory and speed up comparison): the representation is canonical, so two dimensions
are equal exactly when their maps are, and equality is structural (decidable, by one comparison of lists).

This file: the canonical representation (a list sorted strictly by name, no zero exponent), multiplication as a
linear merge that keeps it canonical, inverse, and the meaning (`exp`: a name's exponent) with `exp_mul`: the product's
exponents are the sums.
-/

namespace Quantity

/-- Names are totally ordered (core Lean: `String`'s `≤` is `¬ >`). -/
theorem str_trichotomy (a b : String) : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a < b
  · exact .inl h1
  · by_cases h2 : b < a
    · exact .inr (.inr h2)
    · exact .inr (.inl (String.le_antisymm h2 h1))

/-- A list of (name, exponent) is canonical: names strictly increasing, no zero exponent. -/
def Canon (l : List (String × Int)) : Prop :=
  l.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ l, p.2 ≠ 0

/-- Order-independent XOR-sum hash of an entry list: equal dimensions have equal hashes, AND
disjoint 1-entry dimensions multiply their hashes in a single XOR instruction (`a.hash ^^^ b.hash`)! -/
def entriesHash : List (String × Int) → UInt64
  | [] => 0
  | (s, e) :: rest => mixHash (hash s) (hash e) ^^^ entriesHash rest

theorem entriesHash_pair (p q : String × Int) :
    entriesHash [p, q] = entriesHash [p] ^^^ entriesHash [q] := by
  simp only [entriesHash, UInt64.xor_zero]

/-- Order-independent XOR-sum hash of the inverted entry list `(s, -e)`: cached on `Dimension` so
`Dimension.div` and `Dimension.inv` compute hashes in a single XOR with zero `String.hash` / `Int.hash`. -/
def entriesHashInv : List (String × Int) → UInt64
  | [] => 0
  | (s, e) :: rest => mixHash (hash s) (hash (-e)) ^^^ entriesHashInv rest

theorem entriesHashInv_pair (p q : String × Int) :
    entriesHashInv [p, q] = entriesHashInv [p] ^^^ entriesHashInv [q] := by
  simp only [entriesHashInv, UInt64.xor_zero]

theorem entriesHash_neg_singleton (s : String) (e : Int) :
    entriesHash [(s, -e)] = entriesHashInv [(s, e)] := by
  simp only [entriesHash, entriesHashInv, UInt64.xor_zero]

theorem entriesHashInv_neg_singleton (s : String) (e : Int) :
    entriesHashInv [(s, -e)] = entriesHash [(s, e)] := by
  simp only [entriesHash, entriesHashInv, Int.neg_neg, UInt64.xor_zero]

/-- **A dimension**: a canonical exponent map, with its hash and inverse hash cached (functions of its entries), so two
different dimensions are told apart in one comparison and `mul`/`div`/`inv` never rehash strings. -/
structure Dimension where
  entries : List (String × Int)
  canon : Canon entries
  hash : UInt64 := entriesHash entries
  hash_eq : hash = entriesHash entries := by rfl
  invHash : UInt64 := entriesHashInv entries
  invHash_eq : invHash = entriesHashInv entries := by rfl

/-- The dimension of a canonical list (its hash computed once, here). -/
@[inline] def Dimension.ofCanon (l : List (String × Int)) (h : Canon l) : Dimension := { entries := l, canon := h }

/-- **Two dimensions are equal when their entries are** (the hashes and proofs follow). -/
theorem Dimension.eq_of_entries {a b : Dimension} (h : a.entries = b.entries) : a = b := by
  cases a with
  | mk ea ca ha hea hia heia => cases b with
    | mk eb cb hb heb hib heib => simp only at h; subst h; subst hea; subst heb; subst heia; subst heib; rfl

/-- Fast dimension equality: pointer check → cached hash check → 1-entry fast path → full structural fallback. -/
@[inline] def Dimension.fastEq (a b : @& Dimension) : Bool :=
  withPtrEq a b (fun _ =>
    if a.hash != b.hash then false
    else match a.entries, b.entries with
      | [(s1, e1)], [(s2, e2)] => s1 == s2 && e1 == e2
      | es1, es2 => es1 == es2) (by
    intro hab; subst hab
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases a.entries with
    | nil => simp
    | cons p ps =>
      cases ps with
      | nil => simp
      | cons q qs => simp)

/-- A name's exponent in a raw entry list (0 when absent). -/
def expOf : List (String × Int) → String → Int
  | [], _ => 0
  | (a, e) :: rest, x => (if a = x then e else 0) + expOf rest x

/-- The meaning of a dimension: each name's exponent. -/
def Dimension.exp (k : Dimension) (x : String) : Int := expOf k.entries x

/-- The dimensionless dimension (a plain number, a rate). -/
def Dimension.one : Dimension := Dimension.ofCanon [] (by simp [Canon])

/-- The superscript digits and minus (`m²`, `m⁻¹`). -/
def superChars : List (Char × Char) :=
  [('⁰', '0'), ('¹', '1'), ('²', '2'), ('³', '3'), ('⁴', '4'), ('⁵', '5'), ('⁶', '6'), ('⁷', '7'), ('⁸', '8'), ('⁹', '9'), ('⁻', '-')]

/-- **An invisible character**: a control, a format character (soft hyphen, direction marks and overrides, joiners,
tags) or a variation selector. In a symbol it would let `m` followed by a soft hyphen look like `m` yet read as
another unit. -/
def invisibleChar (c : Char) : Bool :=
  let n := c.val
  n < 0x20 || (0x7f ≤ n && n ≤ 0x9f) || n == 0xad || (0x600 ≤ n && n ≤ 0x605) || n == 0x61c || n == 0x6dd ||
    n == 0x70f || n == 0x890 || n == 0x891 || n == 0x8e2 || n == 0x180e || (0x200b ≤ n && n ≤ 0x200f) ||
    (0x202a ≤ n && n ≤ 0x202e) || (0x2060 ≤ n && n ≤ 0x2064) || (0x2066 ≤ n && n ≤ 0x206f) ||
    (0xfe00 ≤ n && n ≤ 0xfe0f) || n == 0xfeff || (0xfff9 ≤ n && n ≤ 0xfffb) || n == 0x110bd || n == 0x110cd ||
    (0x13430 ≤ n && n ≤ 0x1343f) || (0x1bca0 ≤ n && n ≤ 0x1bca3) || (0x1d173 ≤ n && n ≤ 0x1d17a) ||
    n == 0xe0001 || (0xe0020 ≤ n && n ≤ 0xe007f) || (0xe0100 ≤ n && n ≤ 0xe01ef)

/-- **A Unicode space** other than the ASCII ones (`Char.isWhitespace`): no-break, thin, narrow, ideographic... -/
def unicodeSpace (c : Char) : Bool :=
  let n := c.val
  n == 0xa0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

/-- **A name**: non-empty, not `1` (the dimensionless dimension's text), and free of separators (`·`, `*`, `/`, `^`, `(`, `)`),
whitespace (Unicode spaces too), invisible characters (`m` and a zero-width space printed as `m`)
and superscripts, so a printed dimension reads back as itself (`a·b`, `1`, ` a` and `` were
names, read back as other dimensions). Computed on the characters as a list, so `decide` proves a literal valid. -/
def validName (n : String) : Bool :=
  let cs := n.toList
  !cs.isEmpty && cs != ['1'] && cs.all fun c =>
    !c.isWhitespace && !unicodeSpace c && !invisibleChar c && !['·', '*', '/', '^', '(', ')'].contains c &&
      (superChars.lookup c).isNone

/-- A named base dimension (`Cents`): its name must be a name (`validName`, proved by `decide` for a literal), so
`Dimension.base "m^2"` is refused instead of printing like `m·m` and reading back as it. -/
def Dimension.base (n : String) (_isName : validName n = true := by decide) : Dimension := Dimension.ofCanon [(n, 1)] (by simp [Canon])

/-- A named base dimension from a name known only at run time: `none` when it is not a name. -/
def Dimension.base? (n : String) : Option Dimension := if h : validName n = true then some (Dimension.base n h) else none

/-- Prepend an entry when its exponent is nonzero (the merge's step). -/
def consNZ (a : String) (e : Int) (l : List (String × Int)) : List (String × Int) :=
  if e = 0 then l else (a, e) :: l

/-- Merge two name-sorted lists, adding exponents of equal names, dropping zeros (linear). The matched entries and
lists are passed on as they are (no pair or cell rebuilt), and the recursion needs no fuel, closure or count
(well-founded: compiled to plain recursion; measured: fuel's length count was ~12%, a closure per level
before it). The library is checked standalone, so the audits do not walk it. -/
def merge : List (String × Int) → List (String × Int) → List (String × Int)
  | [], ys => ys
  | xs@(_ :: _), [] => xs
  | l₁@(p :: xs), l₂@(q :: ys) =>
    if p.1 < q.1 then p :: merge xs l₂
    else if q.1 < p.1 then q :: merge l₁ ys
    else consNZ p.1 (p.2 + q.2) (merge xs ys)
  termination_by xs ys => xs.length + ys.length

theorem merge_nil_right (xs : List (String × Int)) : merge xs [] = xs := by
  cases xs with
  | nil => simp [merge]
  | cons p xs => simp [merge]

theorem merge_nil_left (ys : List (String × Int)) : merge [] ys = ys := by simp [merge]

theorem merge_cons_cons (a b : String) (e f : Int) (xs ys : List (String × Int)) :
    merge ((a, e) :: xs) ((b, f) :: ys) =
      if a < b then (a, e) :: merge xs ((b, f) :: ys)
      else if b < a then (b, f) :: merge ((a, e) :: xs) ys
      else consNZ a (e + f) (merge xs ys) := by
  rw [merge]

theorem expOf_consNZ (a : String) (e : Int) (l : List (String × Int)) (x : String) :
    expOf (consNZ a e l) x = (if a = x then e else 0) + expOf l x := by
  unfold consNZ; split <;> simp_all [expOf]

/-- **Multiplication adds exponents** (the merge's meaning). -/
theorem expOf_merge : ∀ (xs ys : List (String × Int)) (x : String),
    expOf (merge xs ys) x = expOf xs x + expOf ys x
  | [], ys, x => by simp [merge_nil_left, expOf]
  | (a, e) :: xs, [], x => by simp [merge_nil_right, expOf]
  | (a, e) :: xs, (b, f) :: ys, x => by
    rw [merge_cons_cons]
    split
    · simp only [expOf]; rw [expOf_merge xs ((b, f) :: ys) x]; simp only [expOf]; omega
    · split
      · simp only [expOf]; rw [expOf_merge ((a, e) :: xs) ys x]; simp only [expOf]; omega
      · rename_i h1 h2
        have hab : a = b := by
          rcases str_trichotomy a b with h | h | h
          · exact absurd h h1
          · exact h
          · exact absurd h h2
        subst hab
        rw [expOf_consNZ, expOf_merge xs ys x]; simp only [expOf]; split <;> omega
  termination_by xs ys => xs.length + ys.length

/-- Every name of a merge is a name of one of its inputs, so a common lower bound of the inputs bounds it. -/
theorem merge_bound (c : String) : ∀ (xs ys : List (String × Int)),
    (∀ p ∈ xs, c < p.1) → (∀ p ∈ ys, c < p.1) → ∀ p ∈ merge xs ys, c < p.1
  | [], ys, _, hy => by simpa [merge_nil_left] using hy
  | (a, e) :: xs, [], hx, _ => by simpa [merge_nil_right] using hx
  | (a, e) :: xs, (b, f) :: ys, hx, hy => by
    rw [merge_cons_cons]
    split
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hx _ (List.mem_cons_self ..)
      · exact merge_bound c xs ((b, f) :: ys) (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hy p hp
    · split
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hy _ (List.mem_cons_self ..)
        · exact merge_bound c ((a, e) :: xs) ys hx (fun q hq => hy q (List.mem_cons_of_mem _ hq)) p hp
      · intro p hp
        unfold consNZ at hp
        split at hp
        · exact merge_bound c xs ys (fun q hq => hx q (List.mem_cons_of_mem _ hq)) (fun q hq => hy q (List.mem_cons_of_mem _ hq)) p hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hx (a, e) (List.mem_cons_self ..)
          · exact merge_bound c xs ys (fun q hq => hx q (List.mem_cons_of_mem _ hq)) (fun q hq => hy q (List.mem_cons_of_mem _ hq)) p hp
  termination_by xs ys => xs.length + ys.length

/-- **The merge keeps the normal form.** -/
theorem merge_canon : ∀ (xs ys : List (String × Int)), Canon xs → Canon ys → Canon (merge xs ys)
  | [], ys, _, hy => by simpa [merge_nil_left] using hy
  | (a, e) :: xs, [], hx, _ => by simpa [merge_nil_right] using hx
  | (a, e) :: xs, (b, f) :: ys, ⟨hxs, hxz⟩, ⟨hys, hyz⟩ => by
    have hxs' := List.pairwise_cons.mp hxs
    have hys' := List.pairwise_cons.mp hys
    have cx : Canon xs := ⟨hxs'.2, fun p hp => hxz p (List.mem_cons_of_mem _ hp)⟩
    have cy : Canon ys := ⟨hys'.2, fun p hp => hyz p (List.mem_cons_of_mem _ hp)⟩
    rw [merge_cons_cons]
    split
    · rename_i hab
      have ih := merge_canon xs ((b, f) :: ys) cx ⟨hys, hyz⟩
      refine ⟨List.pairwise_cons.mpr ⟨merge_bound a xs ((b, f) :: ys) hxs'.1 ?_, ih.1⟩, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · exact hab
        · exact String.lt_trans hab (hys'.1 q hq)
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact hxz _ (List.mem_cons_self ..)
        · exact ih.2 p hp
    · split
      · rename_i hab hba
        have ih := merge_canon ((a, e) :: xs) ys ⟨hxs, hxz⟩ cy
        refine ⟨List.pairwise_cons.mpr ⟨merge_bound b ((a, e) :: xs) ys ?_ hys'.1, ih.1⟩, ?_⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
          · exact hba
          · exact String.lt_trans hba (hxs'.1 q hq)
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact hyz _ (List.mem_cons_self ..)
          · exact ih.2 p hp
      · rename_i h1 h2
        have hab : a = b := by
          rcases str_trichotomy a b with h | h | h
          · exact absurd h h1
          · exact h
          · exact absurd h h2
        subst hab
        have ih := merge_canon xs ys cx cy
        unfold consNZ
        split
        · exact ih
        · rename_i hz
          refine ⟨List.pairwise_cons.mpr ⟨merge_bound a xs ys hxs'.1 hys'.1, ih.1⟩, ?_⟩
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact hz
          · exact ih.2 p hp
  termination_by xs ys => xs.length + ys.length

private theorem utf8EncodeChar_len_pos (c : Char) : 1 ≤ (String.utf8EncodeChar c).length := by
  dsimp only [String.utf8EncodeChar]
  split
  · simp
  · split
    · simp
    · split <;> simp

private theorem one_byte_eq (s : String) (h : s.utf8ByteSize = 1) :
    ∃ c : Char, s.toList = [c] ∧ c.val.toNat = (s.getUTF8Byte ⟨0⟩ (by change 0 < s.utf8ByteSize; omega)).toNat := by
  have heq : s.toByteArray = s.toList.utf8Encode := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  have hsz : s.toList.utf8Encode.size = 1 := by rw [← heq]; exact h
  cases hl : s.toList with
  | nil => simp [hl, List.utf8Encode] at hsz
  | cons c rest =>
    cases rest with
    | nil =>
      refine ⟨c, rfl, ?_⟩
      simp only [String.getUTF8Byte]
      have hba : s.toByteArray = (String.utf8EncodeChar c).toByteArray := by
        rw [heq, hl]; simp [List.utf8Encode]
      have hlen : (String.utf8EncodeChar c).length = 1 := by
        rw [hl] at hsz; simpa [List.utf8Encode] using hsz
      dsimp only [String.utf8EncodeChar] at hlen hba
      split at hlen
      · rename_i hlt
        simp only [hlt, ↓reduceIte] at hba
        have hb0 : s.toByteArray[0]'(by change 0 < s.utf8ByteSize; omega) = UInt8.ofNat c.val.toNat := by
          simp [hba]
        rw [hb0, UInt8.toNat_ofNat']; omega
      · split at hlen
        · simp at hlen
        · split at hlen <;> simp at hlen
    | cons c2 rest2 =>
      rw [hl] at hsz
      simp only [List.utf8Encode, List.size_toByteArray, List.length_flatMap, List.map_cons, List.sum_cons] at hsz
      have h1 := utf8EncodeChar_len_pos c
      have h2 := utf8EncodeChar_len_pos c2
      omega

/-- Fast 1-byte ASCII string comparison (avoids external `lean_string_lt` on `"m"`, `"s"`, `"g"`, `"h"`, etc.). -/
@[inline] def strLtFast (a b : @& String) : Bool :=
  if ha : a.utf8ByteSize = 1 then
    if hb : b.utf8ByteSize = 1 then
      a.getUTF8Byte ⟨0⟩ (by change 0 < a.utf8ByteSize; omega) < b.getUTF8Byte ⟨0⟩ (by change 0 < b.utf8ByteSize; omega)
    else decide (a < b)
  else decide (a < b)

private theorem strLtFast_eq (a b : String) : strLtFast a b = decide (a < b) := by
  unfold strLtFast
  split
  · rename_i ha
    split
    · rename_i hb
      obtain ⟨ca, hca, hna⟩ := one_byte_eq a ha
      obtain ⟨cb, hcb, hnb⟩ := one_byte_eq b hb
      have hlt : (a < b) ↔ (ca.val.toNat < cb.val.toNat) := by
        change a.toList < b.toList ↔ _
        rw [hca, hcb]
        constructor
        · intro h; cases h with
          | rel h => exact UInt32.lt_iff_toNat_lt.mp h
          | cons h => cases h
        · intro h; exact List.Lex.rel (UInt32.lt_iff_toNat_lt.mpr h)
      have hblt : (a.getUTF8Byte ⟨0⟩ (by change 0 < a.utf8ByteSize; omega) < b.getUTF8Byte ⟨0⟩ (by change 0 < b.utf8ByteSize; omega)) ↔
          (ca.val.toNat < cb.val.toNat) := by
        rw [UInt8.lt_iff_toNat_lt, ← hna, ← hnb]
      exact decide_eq_decide.mpr (hblt.trans hlt.symm)
    · rfl
  · rfl

/-- **The product of two dimensions**: exponents add (`expOf_merge`), the result canonical (`merge_canon`).
Fast O(1) XOR-hash + 1-byte ASCII path for disjoint single-entry dimensions (`m * s`, `kg * m`, etc.). -/
def Dimension.mul (a b : @& Dimension) : Dimension :=
  match a, b with
  | ⟨[p], ha, hha, heha, hiha, heiha⟩, ⟨[q], hb, hhb, hehb, hihb, heihb⟩ =>
    if hpq : strLtFast p.1 q.1 = true then
      have hpq' : p.1 < q.1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hpq)
      ⟨p :: [q],
       ⟨List.pairwise_cons.mpr ⟨fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact hpq'; cases hr), hb.1⟩,
        fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact ha.2 _ (List.mem_cons_self ..); exact hb.2 r hr)⟩,
       hha ^^^ hhb,
       by rw [heha, hehb, entriesHash_pair],
       hiha ^^^ hihb,
       by rw [heiha, heihb, entriesHashInv_pair]⟩
    else if hqp : strLtFast q.1 p.1 = true then
      have hqp' : q.1 < p.1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hqp)
      ⟨q :: [p],
       ⟨List.pairwise_cons.mpr ⟨fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact hqp'; cases hr), ha.1⟩,
        fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact hb.2 _ (List.mem_cons_self ..); exact ha.2 r hr)⟩,
       hha ^^^ hhb,
       by rw [heha, hehb, entriesHash_pair, UInt64.xor_comm],
       hiha ^^^ hihb,
       by rw [heiha, heihb, entriesHashInv_pair, UInt64.xor_comm]⟩
    else
      Dimension.ofCanon (merge [p] [q]) (merge_canon _ _ ha hb)
  | a, b => Dimension.ofCanon (merge a.entries b.entries) (merge_canon _ _ a.canon b.canon)

theorem Dimension.exp_mul (a b : Dimension) (x : String) : (a.mul b).exp x = a.exp x + b.exp x := by
  cases a with | mk ea ha hha heha hiha heiha =>
  cases b with | mk eb hb hhb hehb hihb heihb =>
  cases ea with
  | nil => exact expOf_merge [] eb x
  | cons p ps =>
    cases ps with
    | nil =>
      cases eb with
      | nil => exact expOf_merge [p] [] x
      | cons q qs =>
        cases qs with
        | nil =>
          simp only [Dimension.mul]
          split
          · simp only [Dimension.exp, expOf]; omega
          · split
            · simp only [Dimension.exp, expOf]; omega
            · exact expOf_merge [p] [q] x
        | cons r rs => exact expOf_merge [p] (q :: r :: rs) x
    | cons r rs => exact expOf_merge (p :: r :: rs) eb x

/-- A name below every name of a list has exponent 0 there. -/
theorem expOf_below (x : String) : ∀ (l : List (String × Int)), (∀ p ∈ l, x < p.1) → expOf l x = 0
  | [], _ => rfl
  | (a, e) :: l, h => by
    have hx : x < a := h (a, e) (List.mem_cons_self ..)
    have hax : a ≠ x := fun h => String.lt_irrefl x (h ▸ hx)
    simp [expOf, hax, expOf_below x l (fun p hp => h p (List.mem_cons_of_mem _ hp))]

/-- **A canonical list's entries are its nonzero exponents**: `(b, e)` is in it exactly when `b`'s exponent is `e ≠ 0`. -/
theorem mem_canon_iff : ∀ (l : List (String × Int)), Canon l → ∀ (b : String) (e : Int),
    (b, e) ∈ l ↔ expOf l b = e ∧ e ≠ 0
  | [], _, b, e => by simp only [List.not_mem_nil, expOf, false_iff, not_and]; omega
  | (a, f) :: t, ⟨hp, hz⟩, b, e => by
    have ht : Canon t := ⟨(List.pairwise_cons.mp hp).2, fun p h => hz p (List.mem_cons_of_mem _ h)⟩
    have hgt : ∀ p ∈ t, a < p.1 := (List.pairwise_cons.mp hp).1
    have hf : f ≠ 0 := hz (a, f) (List.mem_cons_self ..)
    have ih := mem_canon_iff t ht b e
    by_cases hab : a = b
    · subst hab
      have h0 : expOf t a = 0 := expOf_below a t hgt
      have hnt : (a, e) ∉ t := fun h => String.lt_irrefl a (hgt _ h)
      rw [List.mem_cons]; simp only [expOf, ↓reduceIte, h0, Int.add_zero, Prod.mk.injEq, true_and]
      constructor
      · rintro (rfl | h)
        · exact ⟨rfl, hf⟩
        · exact absurd h hnt
      · rintro ⟨rfl, _⟩; exact Or.inl rfl
    · rw [List.mem_cons]; simp only [expOf, hab, ↓reduceIte, Int.zero_add, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, _⟩ | h)
        · exact absurd rfl hab
        · exact ih.1 h
      · intro h; exact Or.inr (ih.2 h)

/-- **The normal form is canonical**: two canonical lists with the same exponents everywhere are equal. -/
theorem canon_ext : ∀ (l₁ l₂ : List (String × Int)), Canon l₁ → Canon l₂ →
    (∀ x, expOf l₁ x = expOf l₂ x) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], (b, f) :: ys, _, ⟨hp, hz⟩, h => by
    have hb := h b
    have hys : expOf ys b = 0 := expOf_below b ys (List.pairwise_cons.mp hp).1
    simp only [expOf, ↓reduceIte, hys] at hb
    exact absurd hb.symm (by simpa using hz (b, f) (List.mem_cons_self ..))
  | (a, e) :: xs, [], ⟨hp, hz⟩, _, h => by
    have ha := h a
    have hxs : expOf xs a = 0 := expOf_below a xs (List.pairwise_cons.mp hp).1
    simp only [expOf, ↓reduceIte, hxs] at ha
    exact absurd ha (by simpa using hz (a, e) (List.mem_cons_self ..))
  | (a, e) :: xs, (b, f) :: ys, ⟨hpx, hzx⟩, ⟨hpy, hzy⟩, h => by
    have px := List.pairwise_cons.mp hpx
    have py := List.pairwise_cons.mp hpy
    have ex : e ≠ 0 := hzx (a, e) (List.mem_cons_self ..)
    have fy : f ≠ 0 := hzy (b, f) (List.mem_cons_self ..)
    rcases str_trichotomy a b with hab | hab | hab
    · -- `a` is absent from the second list
      have h2 : expOf ((b, f) :: ys) a = 0 :=
        expOf_below a _ (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hab
          · exact String.lt_trans hab (py.1 p hp))
      have h1 := h a
      rw [h2] at h1
      simp only [expOf, ↓reduceIte, expOf_below a xs px.1] at h1
      exact absurd h1 (by simpa using ex)
    · subst hab
      have hef : e = f := by
        have h1 := h a
        simp only [expOf, ↓reduceIte, expOf_below a xs px.1, expOf_below a ys py.1] at h1
        simpa using h1
      subst hef
      have ht : xs = ys := canon_ext xs ys ⟨px.2, fun p hp => hzx p (List.mem_cons_of_mem _ hp)⟩
        ⟨py.2, fun p hp => hzy p (List.mem_cons_of_mem _ hp)⟩ (fun x => by
          have := h x; simp only [expOf] at this; omega)
      rw [ht]
    · have h2 : expOf ((a, e) :: xs) b = 0 :=
        expOf_below b _ (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hab
          · exact String.lt_trans hab (px.1 p hp))
      have h1 := h b
      rw [h2] at h1
      simp only [expOf, ↓reduceIte, expOf_below b ys py.1] at h1
      exact absurd h1.symm (by simpa using fy)

/-- **Dimensions are their exponents** (so equality of dimensions is equality of meaning, and is structural). -/
theorem Dimension.ext' {a b : Dimension} (h : ∀ x, a.exp x = b.exp x) : a = b :=
  Dimension.eq_of_entries (canon_ext _ _ a.canon b.canon h)

theorem Dimension.exp_one (x : String) : Dimension.one.exp x = 0 := rfl

/-! ### The group laws, for free from `Dimension.ext'` (each is the same law on exponents) -/

theorem Dimension.mul_comm (a b : Dimension) : a.mul b = b.mul a := Dimension.ext' fun x => by simp [Dimension.exp_mul]; omega
theorem Dimension.mul_assoc (a b c : Dimension) : (a.mul b).mul c = a.mul (b.mul c) := Dimension.ext' fun x => by simp [Dimension.exp_mul]; omega
theorem Dimension.one_mul (a : Dimension) : Dimension.one.mul a = a := Dimension.ext' fun x => by simp [Dimension.exp_mul, Dimension.exp_one]
theorem Dimension.mul_one (a : Dimension) : a.mul Dimension.one = a := Dimension.ext' fun x => by simp [Dimension.exp_mul, Dimension.exp_one]

/-- The inverse: every exponent negated (still canonical: same names, nonzero exponents). -/
def Dimension.inv (a : Dimension) : Dimension :=
  Dimension.ofCanon (a.entries.map (fun p => (p.1, -p.2))) (by
    obtain ⟨hp, hz⟩ := a.canon
    refine ⟨List.pairwise_map.mpr (hp.imp fun h => h), ?_⟩
    intro p hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    simpa using hz q hq)

theorem expOf_map_neg : ∀ (l : List (String × Int)) (x : String),
    expOf (l.map fun p => (p.1, -p.2)) x = - expOf l x
  | [], _ => rfl
  | (a, e) :: l, x => by simp only [List.map, expOf, expOf_map_neg l x]; split <;> omega

theorem Dimension.exp_inv (a : Dimension) (x : String) : a.inv.exp x = - a.exp x := expOf_map_neg _ x

theorem Dimension.mul_inv (a : Dimension) : a.mul a.inv = Dimension.one :=
  Dimension.ext' fun x => by simp [Dimension.exp_mul, Dimension.exp_inv, Dimension.exp_one]; omega

/-- A dimension raised to an integer power: every exponent multiplied (constant work per entry, never per unit of the
exponent; a power built by repeated products took 44 s for `m^100000000`). -/
def Dimension.zpow (a : Dimension) (n : Int) : Dimension :=
  if h : n = 0 then Dimension.one else
  Dimension.ofCanon (a.entries.map (fun p => (p.1, n * p.2))) (by
    obtain ⟨hp, hz⟩ := a.canon
    refine ⟨List.pairwise_map.mpr (hp.imp fun h => h), ?_⟩
    intro p hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    simpa [h] using hz q hq)

theorem expOf_map_mul (n : Int) : ∀ (l : List (String × Int)) (x : String),
    expOf (l.map fun p => (p.1, n * p.2)) x = n * expOf l x
  | [], _ => by simp [expOf]
  | (a, e) :: l, x => by simp only [List.map, expOf, expOf_map_mul n l x]; split <;> simp [Int.mul_add]

theorem Dimension.exp_zpow (a : Dimension) (n : Int) (x : String) : (a.zpow n).exp x = n * a.exp x := by
  unfold Dimension.zpow; split
  · subst_vars; simp [Dimension.exp_one]
  · exact expOf_map_mul n _ x

/-- A quotient (`Cents/Poste`), with zero-`inv`, zero-rehash 1-XOR fast path for 1-entry dimensions (`L / T`, `m / s`, `km / h`). -/
def Dimension.div (a b : @& Dimension) : Dimension :=
  match a, b with
  | ⟨[(k1, e1)], ha, hha, heha, hiha, heiha⟩, ⟨[(k2, e2)], hb, hhb, hehb, hihb, heihb⟩ =>
    if hlt : strLtFast k1 k2 = true then
      let hlt' : k1 < k2 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hlt)
      let he1 : e1 ≠ 0 := ha.2 (k1, e1) (by simp)
      let he2 : -e2 ≠ 0 := by have := hb.2 (k2, e2) (by simp); omega
      ⟨[(k1, e1), (k2, -e2)],
       ⟨by simp [List.pairwise_cons, hlt'], by intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact he1; simp only [List.mem_singleton] at hp; subst hp; exact he2⟩,
       hha ^^^ hihb,
       by rw [heha, heihb, entriesHash_pair, entriesHash_neg_singleton],
       hiha ^^^ hhb,
       by rw [heiha, hehb, entriesHashInv_pair, entriesHashInv_neg_singleton]⟩
    else if hgt : strLtFast k2 k1 = true then
      let hgt' : k2 < k1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hgt)
      let he1 : e1 ≠ 0 := ha.2 (k1, e1) (by simp)
      let he2 : -e2 ≠ 0 := by have := hb.2 (k2, e2) (by simp); omega
      ⟨[(k2, -e2), (k1, e1)],
       ⟨by simp [List.pairwise_cons, hgt'], by intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact he2; simp only [List.mem_singleton] at hp; subst hp; exact he1⟩,
       hihb ^^^ hha,
       by rw [heha, heihb, entriesHash_pair, entriesHash_neg_singleton],
       hhb ^^^ hiha,
       by rw [heiha, hehb, entriesHashInv_pair, entriesHashInv_neg_singleton]⟩
    else
      if hz : e1 - e2 = 0 then Dimension.one
      else Dimension.ofCanon [(k1, e1 - e2)] ⟨List.pairwise_singleton _ _, by simp [hz]⟩
  | a, b => a.mul b.inv

theorem Dimension.exp_div (a b : Dimension) (x : String) : (a.div b).exp x = a.exp x - b.exp x := by
  unfold Dimension.div
  split
  · rename_i k1 e1 _ _ _ _ _ k2 e2 _ _ _ _ _
    split
    · rename_i hlt
      have hne : k1 ≠ k2 := fun h => by
        have hlt' : k1 < k2 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hlt)
        subst h; simp at hlt'
      simp only [Dimension.exp, expOf]
      by_cases hx1 : k1 = x <;> by_cases hx2 : k2 = x <;> simp_all <;> omega
    · split
      · rename_i _ hgt
        have hne : k1 ≠ k2 := fun h => by
          have hgt' : k2 < k1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hgt)
          subst h; simp at hgt'
        simp only [Dimension.exp, expOf]
        by_cases hx1 : k1 = x <;> by_cases hx2 : k2 = x <;> simp_all <;> omega
      · rename_i hlt hgt
        have h12 : k1 = k2 := by
          have hn1 : ¬ (k1 < k2) := fun h => hlt (by rw [strLtFast_eq]; exact decide_eq_true h)
          have hn2 : ¬ (k2 < k1) := fun h => hgt (by rw [strLtFast_eq]; exact decide_eq_true h)
          rcases str_trichotomy k1 k2 with h | h | h
          · exact absurd h hn1
          · exact h
          · exact absurd h hn2
        subst h12
        split
        · rename_i hz
          simp only [Dimension.exp, Dimension.one, Dimension.ofCanon, expOf]
          split <;> omega
        · simp only [Dimension.exp, Dimension.ofCanon, expOf]
          split <;> omega
  · simp [Dimension.exp_mul, Dimension.exp_inv]; omega

/-- **Cancellation**: `Poste · Cents/Poste = Cents` (the case the user's design is for). -/
theorem Dimension.mul_div_cancel (a b : Dimension) : b.mul (a.div b) = a :=
  Dimension.ext' fun x => by simp [Dimension.exp_div, Dimension.exp_mul]; omega

/-- **Equality in one comparison when dimensions differ**: different hashes are different dimensions (`hash_eq`); equal hashes
compare the entries. -/
instance : DecidableEq Dimension := fun a b =>
  if hh : a.hash = b.hash then
    if h : a.entries = b.entries then isTrue (Dimension.eq_of_entries h) else isFalse (fun e => h (e ▸ rfl))
  else isFalse (fun e => hh (e ▸ rfl))

/-- **Equality, fastest**: the same object in one pointer comparison (a shared dimension: `Interner`), else
`DecidableEq` (the hash first). `withPtrEq`'s obligation is reflexivity. -/
instance : BEq Dimension := ⟨fun a b => withPtrEq a b (fun _ => decide (a = b)) (fun h => by simp [h])⟩

instance : LawfulBEq Dimension where
  eq_of_beq {a b} h := by
    have : withPtrEq a b (fun _ => decide (a = b)) (fun h => by simp [h]) = decide (a = b) := rfl
    simpa [BEq.beq, this] using h
  rfl {a} := show withPtrEq a a (fun _ => decide (a = a)) _ = true from (decide_eq_true rfl : decide (a = a) = true)

instance : Hashable Dimension := ⟨Dimension.hash⟩

instance : Inhabited Dimension := ⟨Dimension.one⟩

/-- A named base dimension from a run-time name the program knows valid: panics otherwise (a bug, not an input). -/
def Dimension.base! (n : String) : Dimension := if h : validName n = true then Dimension.base n h else panic! s!"invalid name {n}"

instance : One Dimension := ⟨Dimension.one⟩
instance : Mul Dimension := ⟨Dimension.mul⟩
instance : Inv Dimension := ⟨Dimension.inv⟩
instance : Div Dimension := ⟨Dimension.div⟩

end Quantity
