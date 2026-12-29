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

/-- A name's exponent in a raw entry list (0 when absent). -/
def expOf : List (String × Int) → String → Int
  | [], _ => 0
  | (a, e) :: rest, x => (if a = x then e else 0) + expOf rest x

/-- A name below every name of a list has exponent 0 there. -/
theorem expOf_below (x : String) : ∀ (l : List (String × Int)), (∀ p ∈ l, x < p.1) → expOf l x = 0
  | [], _ => rfl
  | (a, e) :: l, h => by
    have hx : x < a := h (a, e) (List.mem_cons_self ..)
    have hax : a ≠ x := fun h => String.lt_irrefl x (h ▸ hx)
    simp [expOf, hax, expOf_below x l (fun p hp => h p (List.mem_cons_of_mem _ hp))]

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
    have hpx' := List.pairwise_cons.mp hpx
    have hpy' := List.pairwise_cons.mp hpy
    have cx : Canon xs := ⟨hpx'.2, fun p hp => hzx p (List.mem_cons_of_mem _ hp)⟩
    have cy : Canon ys := ⟨hpy'.2, fun p hp => hzy p (List.mem_cons_of_mem _ hp)⟩
    rcases str_trichotomy a b with hab | rfl | hba
    · have ha := h a
      have hxs : expOf xs a = 0 := expOf_below a xs hpx'.1
      have hys : expOf ((b, f) :: ys) a = 0 := expOf_below a _ fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hab
        · exact String.lt_trans hab (hpy'.1 p hp)
      rw [hys] at ha
      simp only [expOf, ↓reduceIte, hxs] at ha
      exact absurd ha (by simpa using hzx (a, e) (List.mem_cons_self ..))
    · have ha := h a
      have hxs : expOf xs a = 0 := expOf_below a xs hpx'.1
      have hys : expOf ys a = 0 := expOf_below a ys hpy'.1
      simp only [expOf, ↓reduceIte, hxs, hys] at ha
      have hef : e = f := by omega
      subst hef
      have hrest : xs = ys := canon_ext xs ys cx cy fun x => by
        by_cases hax : a = x
        · subst hax; rw [hxs, hys]
        · have hx := h x; simp only [expOf, hax, ↓reduceIte] at hx; omega
      rw [hrest]
    · have hb := h b
      have hys : expOf ys b = 0 := expOf_below b ys hpy'.1
      have hxs : expOf ((a, e) :: xs) b = 0 := expOf_below b _ fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hba
        · exact String.lt_trans hba (hpx'.1 p hp)
      rw [hxs] at hb
      simp only [expOf, ↓reduceIte, hys] at hb
      exact absurd hb.symm (by simpa using hzy (b, f) (List.mem_cons_self ..))

/-- Bit-packed SI base dimension helpers: 7 biased bytes (`bias = 128`, range `[-127, +127]`) in a `UInt64`
for `A` (0), `K` (1), `cd` (2), `kg` (3), `m` (4), `mol` (5), `s` (6), in strict lexicographic order. -/
def packedZero : UInt64 := 0x0080808080808080

@[inline] def byteAt (w : UInt64) (i : Nat) : Nat := (w.toNat / (256 ^ i)) % 256

def PackedValid (w : UInt64) : Prop :=
  w.toNat < 2 ^ 56 ∧
  1 ≤ byteAt w 0 ∧ 1 ≤ byteAt w 1 ∧ 1 ≤ byteAt w 2 ∧ 1 ≤ byteAt w 3 ∧
  1 ≤ byteAt w 4 ∧ 1 ≤ byteAt w 5 ∧ 1 ≤ byteAt w 6

@[inline] def siLaneOf (s : String) : Option Nat :=
  if s == "m" then some 4
  else if s == "s" then some 6
  else if s == "kg" then some 3
  else if s == "A" then some 0
  else if s == "K" then some 1
  else if s == "mol" then some 5
  else if s == "cd" then some 2
  else none

def canPack (l : List (String × Int)) : Bool :=
  l.all fun p => (siLaneOf p.1).isSome && decide (-127 ≤ p.2) && decide (p.2 ≤ 127)

@[inline] def packedHash (w : UInt64) : UInt64 :=
  let x := w ^^^ (w >>> 32)
  (w * (0x9e3779b97f4a7c15 : UInt64)) ^^^ x ^^^ (x >>> 16)

@[inline] def laneByteU8 (w : UInt64) (shift : UInt64) : UInt8 := (w >>> shift).toUInt8

@[inline] def consLane (name : String) (b : Nat) (l : List (String × Int)) : List (String × Int) :=
  if b == 128 then l else (name, (b : Int) - 128) :: l

def unpackEntries (w : UInt64) : List (String × Int) :=
  consLane "A" (laneByteU8 w 0).toNat <|
  consLane "K" (laneByteU8 w 8).toNat <|
  consLane "cd" (laneByteU8 w 16).toNat <|
  consLane "kg" (laneByteU8 w 24).toNat <|
  consLane "m" (laneByteU8 w 32).toNat <|
  consLane "mol" (laneByteU8 w 40).toNat <|
  consLane "s" (laneByteU8 w 48).toNat []

def setLane (w : UInt64) (i : Nat) (e : Int) : UInt64 :=
  let shift : UInt64 := (i * 8).toUInt64
  let old : UInt64 := (w >>> shift) &&& 0xFF
  let b : UInt64 := (e + 128).toNat.toUInt64 &&& 0xFF
  w - (old <<< shift) + (b <<< shift)

def packEntries (l : List (String × Int)) : UInt64 :=
  l.foldl (fun w p =>
    match siLaneOf p.1 with
    | some i => setLane w i p.2
    | none => w) packedZero

@[inline] def packedInv (w : UInt64) : UInt64 :=
  0x0101010101010100 - w

@[inline] def packedMidRange (w1 w2 : UInt64) : Bool :=
  (((w1 ^^^ (w1 <<< 1)) &&& (w2 ^^^ (w2 <<< 1))) &&& 0x0080808080808080) == 0x0080808080808080

@[inline] def packedNoZero (res : UInt64) : Bool :=
  (laneByteU8 res 0 != 0) && (laneByteU8 res 8 != 0) && (laneByteU8 res 16 != 0) &&
  (laneByteU8 res 24 != 0) && (laneByteU8 res 32 != 0) && (laneByteU8 res 40 != 0) &&
  (laneByteU8 res 48 != 0)

private theorem laneByteU8_toNat (w : UInt64) (i : Nat) (hi : i < 7) :
    (laneByteU8 w (i * 8).toUInt64).toNat = byteAt w i := by
  simp only [laneByteU8, byteAt, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have hsh : ((i * 8).toUInt64.toNat % 64) = i * 8 := by
    have : (i * 8).toUInt64.toNat = i * 8 := by
      rw [Nat.toUInt64]; simp [UInt64.toNat_ofNat]; omega
    omega
  rw [hsh, Nat.shiftRight_eq_div_pow, show 2 ^ (i * 8) = 256 ^ i by
    have : (2 : Nat) ^ (i * 8) = (2 ^ 8) ^ i := by rw [Nat.mul_comm, Nat.pow_mul]
    simpa using this]

private theorem div_mod_add_no_carry (a b : Nat) : ∀ k,
    (∀ i < k, (a / 256 ^ i) % 256 + (b / 256 ^ i) % 256 < 256) →
    (a + b) / 256 ^ k = a / 256 ^ k + b / 256 ^ k
  | 0, _ => by simp
  | k + 1, h => by
    have ih := div_mod_add_no_carry a b k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    omega

private theorem div_mod_sub_no_borrow (a b : Nat) (hle : b ≤ a) : ∀ k,
    (∀ i < k, (b / 256 ^ i) % 256 ≤ (a / 256 ^ i) % 256) →
    (a - b) / 256 ^ k = a / 256 ^ k - b / 256 ^ k
  | 0, _ => by simp
  | k + 1, h => by
    have ih := div_mod_sub_no_borrow a b hle k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    have hle_k : b / 256 ^ k ≤ a / 256 ^ k := Nat.div_le_div_right hle
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    omega

private theorem nat_eq_of_bytes (a b : Nat) : ∀ k,
    a / 256 ^ k = b / 256 ^ k →
    (∀ i < k, (a / 256 ^ i) % 256 = (b / 256 ^ i) % 256) → a = b
  | 0, h, _ => by simpa using h
  | k + 1, hdiv, hmod => by
    apply nat_eq_of_bytes a b k
    · have hk := hmod k (by omega)
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hdiv
      omega
    · exact fun i hi => hmod i (by omega)

private theorem u64_eq_of_bytes {a b : UInt64} (ha : a.toNat < 2 ^ 56) (hb : b.toNat < 2 ^ 56)
    (h0 : byteAt a 0 = byteAt b 0) (h1 : byteAt a 1 = byteAt b 1) (h2 : byteAt a 2 = byteAt b 2)
    (h3 : byteAt a 3 = byteAt b 3) (h4 : byteAt a 4 = byteAt b 4) (h5 : byteAt a 5 = byteAt b 5)
    (h6 : byteAt a 6 = byteAt b 6) : a = b := by
  apply UInt64.toNat_inj.mp
  apply nat_eq_of_bytes a.toNat b.toNat 7
  · have hda : a.toNat / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by simpa using ha)
    have hdb : b.toNat / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by simpa using hb)
    rw [hda, hdb]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem expOf_consLane (name : String) (b : Nat) (l : List (String × Int)) (x : String) :
    expOf (consLane name b l) x = (if name = x then (b : Int) - 128 else 0) + expOf l x := by
  unfold consLane; split
  · rename_i h; have hb : b = 128 := beq_iff_eq.mp h; subst hb; split <;> simp
  · simp [expOf]

private theorem expOf_unpackEntries (w : UInt64) (x : String) :
    expOf (unpackEntries w) x =
      if x = "A" then (byteAt w 0 : Int) - 128
      else if x = "K" then (byteAt w 1 : Int) - 128
      else if x = "cd" then (byteAt w 2 : Int) - 128
      else if x = "kg" then (byteAt w 3 : Int) - 128
      else if x = "m" then (byteAt w 4 : Int) - 128
      else if x = "mol" then (byteAt w 5 : Int) - 128
      else if x = "s" then (byteAt w 6 : Int) - 128
      else 0 := by
  have hb0 : (laneByteU8 w 0).toNat = byteAt w 0 := laneByteU8_toNat w 0 (by decide)
  have hb1 : (laneByteU8 w 8).toNat = byteAt w 1 := laneByteU8_toNat w 1 (by decide)
  have hb2 : (laneByteU8 w 16).toNat = byteAt w 2 := laneByteU8_toNat w 2 (by decide)
  have hb3 : (laneByteU8 w 24).toNat = byteAt w 3 := laneByteU8_toNat w 3 (by decide)
  have hb4 : (laneByteU8 w 32).toNat = byteAt w 4 := laneByteU8_toNat w 4 (by decide)
  have hb5 : (laneByteU8 w 40).toNat = byteAt w 5 := laneByteU8_toNat w 5 (by decide)
  have hb6 : (laneByteU8 w 48).toNat = byteAt w 6 := laneByteU8_toNat w 6 (by decide)
  unfold unpackEntries
  simp only [expOf_consLane, expOf, hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  by_cases hA : x = "A"
  · subst hA; simp
  · by_cases hK : x = "K"
    · subst hK; simp
    · by_cases hcd : x = "cd"
      · subst hcd; simp
      · by_cases hkg : x = "kg"
        · subst hkg; simp
        · by_cases hm : x = "m"
          · subst hm; simp
          · by_cases hmol : x = "mol"
            · subst hmol; simp
            · by_cases hs : x = "s"
              · subst hs; simp
              · simp [hA, hK, hcd, hkg, hm, hmol, hs, Ne.symm hA, Ne.symm hK, Ne.symm hcd, Ne.symm hkg, Ne.symm hm, Ne.symm hmol, Ne.symm hs]

private theorem mem_consLane {name : String} {b : Nat} {l : List (String × Int)} {p : String × Int}
    (hp : p ∈ consLane name b l) : p = (name, (b : Int) - 128) ∨ p ∈ l := by
  unfold consLane at hp; split at hp
  · exact Or.inr hp
  · exact List.mem_cons.mp hp

private theorem canon_consLane {name : String} {b : Nat} {l : List (String × Int)}
    (hlt : ∀ p ∈ l, name < p.1) (hc : Canon l) : Canon (consLane name b l) := by
  unfold consLane; split
  · exact hc
  · rename_i hne
    have hbne : b ≠ 128 := fun h => hne (beq_iff_eq.mpr h)
    refine ⟨List.pairwise_cons.mpr ⟨hlt, hc.1⟩, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · exact hc.2 p hp

theorem unpackEntries_canon (w : UInt64) : Canon (unpackEntries w) := by
  unfold unpackEntries
  have h1 : Canon (consLane "s" (laneByteU8 w 48).toNat []) :=
    canon_consLane (fun _ h => by cases h) (by simp [Canon])
  have h2 : Canon (consLane "mol" (laneByteU8 w 40).toNat _) :=
    canon_consLane (fun p hp => by
      rcases mem_consLane hp with rfl | h
      · exact show "mol" < "s" by decide
      · cases h) h1
  have h3 : Canon (consLane "m" (laneByteU8 w 32).toNat _) :=
    canon_consLane (fun p hp => by
      rcases mem_consLane hp with rfl | hp
      · exact show "m" < "mol" by decide
      · rcases mem_consLane hp with rfl | h
        · exact show "m" < "s" by decide
        · cases h) h2
  have h4 : Canon (consLane "kg" (laneByteU8 w 24).toNat _) :=
    canon_consLane (fun p hp => by
      rcases mem_consLane hp with rfl | hp
      · exact show "kg" < "m" by decide
      · rcases mem_consLane hp with rfl | hp
        · exact show "kg" < "mol" by decide
        · rcases mem_consLane hp with rfl | h
          · exact show "kg" < "s" by decide
          · cases h) h3
  have h5 : Canon (consLane "cd" (laneByteU8 w 16).toNat _) :=
    canon_consLane (fun p hp => by
      rcases mem_consLane hp with rfl | hp
      · exact show "cd" < "kg" by decide
      · rcases mem_consLane hp with rfl | hp
        · exact show "cd" < "m" by decide
        · rcases mem_consLane hp with rfl | hp
          · exact show "cd" < "mol" by decide
          · rcases mem_consLane hp with rfl | h
            · exact show "cd" < "s" by decide
            · cases h) h4
  have h6 : Canon (consLane "K" (laneByteU8 w 8).toNat _) :=
    canon_consLane (fun p hp => by
      rcases mem_consLane hp with rfl | hp
      · exact show "K" < "cd" by decide
      · rcases mem_consLane hp with rfl | hp
        · exact show "K" < "kg" by decide
        · rcases mem_consLane hp with rfl | hp
          · exact show "K" < "m" by decide
          · rcases mem_consLane hp with rfl | hp
            · exact show "K" < "mol" by decide
            · rcases mem_consLane hp with rfl | h
              · exact show "K" < "s" by decide
              · cases h) h5
  exact canon_consLane (fun p hp => by
    rcases mem_consLane hp with rfl | hp
    · exact show "A" < "K" by decide
    · rcases mem_consLane hp with rfl | hp
      · exact show "A" < "cd" by decide
      · rcases mem_consLane hp with rfl | hp
        · exact show "A" < "kg" by decide
        · rcases mem_consLane hp with rfl | hp
          · exact show "A" < "m" by decide
          · rcases mem_consLane hp with rfl | hp
            · exact show "A" < "mol" by decide
            · rcases mem_consLane hp with rfl | h
              · exact show "A" < "s" by decide
              · cases h) h6

private theorem canPack_consLane {name : String} {b : Nat} {l : List (String × Int)}
    (hs : (siLaneOf name).isSome = true) (h1 : 1 ≤ b) (h2 : b ≤ 255) (hl : canPack l = true) :
    canPack (consLane name b l) = true := by
  unfold consLane; split
  · exact hl
  · simp only [canPack, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
    exact ⟨⟨⟨hs, by omega⟩, by omega⟩, hl⟩

private theorem canPack_unpackEntries {w : UInt64} (hv : PackedValid w) : canPack (unpackEntries w) = true := by
  have hb0 : (laneByteU8 w 0).toNat = byteAt w 0 := laneByteU8_toNat w 0 (by decide)
  have hb1 : (laneByteU8 w 8).toNat = byteAt w 1 := laneByteU8_toNat w 1 (by decide)
  have hb2 : (laneByteU8 w 16).toNat = byteAt w 2 := laneByteU8_toNat w 2 (by decide)
  have hb3 : (laneByteU8 w 24).toNat = byteAt w 3 := laneByteU8_toNat w 3 (by decide)
  have hb4 : (laneByteU8 w 32).toNat = byteAt w 4 := laneByteU8_toNat w 4 (by decide)
  have hb5 : (laneByteU8 w 40).toNat = byteAt w 5 := laneByteU8_toNat w 5 (by decide)
  have hb6 : (laneByteU8 w 48).toNat = byteAt w 6 := laneByteU8_toNat w 6 (by decide)
  rcases hv with ⟨_, h0, h1, h2, h3, h4, h5, h6⟩
  have l0 : byteAt w 0 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have l1 : byteAt w 1 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have l2 : byteAt w 2 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have l3 : byteAt w 3 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have l4 : byteAt w 4 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have l5 : byteAt w 5 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have l6 : byteAt w 6 ≤ 255 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  unfold unpackEntries
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  exact canPack_consLane (by decide) h0 l0 <|
    canPack_consLane (by decide) h1 l1 <|
    canPack_consLane (by decide) h2 l2 <|
    canPack_consLane (by decide) h3 l3 <|
    canPack_consLane (by decide) h4 l4 <|
    canPack_consLane (by decide) h5 l5 <|
    canPack_consLane (by decide) h6 l6 rfl

private theorem unpackEntries_inj {w1 w2 : UInt64} (h1 : PackedValid w1) (h2 : PackedValid w2)
    (heq : unpackEntries w1 = unpackEntries w2) : w1 = w2 := by
  have hx : ∀ x, expOf (unpackEntries w1) x = expOf (unpackEntries w2) x := fun x => by rw [heq]
  apply u64_eq_of_bytes h1.1 h2.1
  · have := hx "A"; simp [expOf_unpackEntries] at this; omega
  · have := hx "K"; simp [expOf_unpackEntries] at this; omega
  · have := hx "cd"; simp [expOf_unpackEntries] at this; omega
  · have := hx "kg"; simp [expOf_unpackEntries] at this; omega
  · have := hx "m"; simp [expOf_unpackEntries] at this; omega
  · have := hx "mol"; simp [expOf_unpackEntries] at this; omega
  · have := hx "s"; simp [expOf_unpackEntries] at this; omega

/-- **A dimension**: either a bit-packed 64-bit SI word (zero `List`/`Prod`/`String` allocation on `mul`/`div`/`inv`)
or a general canonical exponent map with cached hash and inverse hash. -/
inductive Dimension where
  | packed (word : UInt64) (valid : PackedValid word)
  | general (entries : List (String × Int)) (canon : Canon entries) (notPacked : canPack entries = false)
      (hash : UInt64) (hash_eq : hash = entriesHash entries)
      (invHash : UInt64) (invHash_eq : invHash = entriesHashInv entries)

/-- The canonical entry list of a dimension. -/
def Dimension.entries : Dimension → List (String × Int)
  | .packed w _ => unpackEntries w
  | .general es .. => es

theorem Dimension.canon (d : Dimension) : Canon d.entries :=
  match d with
  | .packed w _ => unpackEntries_canon w
  | .general _ c .. => c

@[inline] def Dimension.hash : (@& Dimension) → UInt64
  | .packed w _ => packedHash w
  | .general _ _ _ h .. => h

private theorem setLane_valid_and_bytes (w : UInt64) (hv : PackedValid w) (i : Nat) (hi : i < 7)
    (e : Int) (he1 : -127 ≤ e) (he2 : e ≤ 127) :
    PackedValid (setLane w i e) ∧
    byteAt (setLane w i e) i = (e + 128).toNat ∧
    ∀ j < 7, j ≠ i → byteAt (setLane w i e) j = byteAt w j := by
  have hval : 1 ≤ (e + 128).toNat ∧ (e + 128).toNat ≤ 255 := by omega
  have hsh : ((i * 8).toUInt64.toNat % 64) = i * 8 := by
    have : (i * 8).toUInt64.toNat = i * 8 := by rw [Nat.toUInt64]; simp [UInt64.toNat_ofNat]; omega
    omega
  have hpow : 2 ^ (i * 8) = 256 ^ i := by
    have : (2 : Nat) ^ (i * 8) = (2 ^ 8) ^ i := by rw [Nat.mul_comm, Nat.pow_mul]
    simpa using this
  have hpow_lt : 256 ^ i ≤ 256 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
  have hold_nat : (((w >>> (i * 8).toUInt64) &&& 0xFF)).toNat = byteAt w i := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat, hsh,
      Nat.shiftRight_eq_div_pow, hpow, byteAt]
    exact Nat.and_two_pow_sub_one_eq_mod (w.toNat / 256 ^ i) 8
  have hb_nat : ((e + 128).toNat.toUInt64 &&& 0xFF).toNat = (e + 128).toNat := by
    simp only [UInt64.toNat_and, UInt64.toNat_ofNat]
    rw [show (e + 128).toNat.toUInt64.toNat = (e + 128).toNat by
      rw [Nat.toUInt64]; simp; omega]
    rw [Nat.and_two_pow_sub_one_eq_mod ((e + 128).toNat) 8, Nat.mod_eq_of_lt (by omega)]
  have hlt_old : byteAt w i < 256 := Nat.mod_lt _ (by decide)
  have hold_sh : ((((w >>> (i * 8).toUInt64) &&& 0xFF) <<< (i * 8).toUInt64)).toNat = byteAt w i * 256 ^ i := by
    rw [UInt64.toNat_shiftLeft, hsh, hold_nat, Nat.shiftLeft_eq, hpow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_old (Nat.pow_pos (by decide))) (by
      have : 256 * 256 ^ i ≤ 256 * 256 ^ 6 := Nat.mul_le_mul_left 256 hpow_lt
      omega))
  have hb_sh : ((((e + 128).toNat.toUInt64 &&& 0xFF) <<< (i * 8).toUInt64)).toNat = (e + 128).toNat * 256 ^ i := by
    rw [UInt64.toNat_shiftLeft, hsh, hb_nat, Nat.shiftLeft_eq, hpow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show (e + 128).toNat < 256 by omega) (Nat.pow_pos (by decide))) (by
      have : 256 * 256 ^ i ≤ 256 * 256 ^ 6 := Nat.mul_le_mul_left 256 hpow_lt
      omega))
  have hterm_byte : ∀ (c : Nat), c < 256 → ∀ j < 7, ((c * 256 ^ i) / 256 ^ j) % 256 = if j = i then c else 0 := by
    intro c hc j hj
    by_cases hji : j = i
    · subst hji; rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), Nat.mod_eq_of_lt hc]; simp
    · simp only [hji, ↓reduceIte]
      cases Nat.lt_or_gt_of_ne hji with
      | inl hlt =>
        have hsplit : 256 ^ i = 256 ^ j * (256 * 256 ^ (i - j - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm c (256 ^ j), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), Nat.mul_comm c, Nat.mul_assoc, Nat.mul_mod_right]
      | inr hgt =>
        have hsplit : 256 ^ j = 256 ^ i * (256 * 256 ^ (j - i - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have hlt_mul : c * 256 ^ i < 256 ^ j := by
          rw [hsplit, Nat.mul_comm (256 ^ i)]
          have h1 : 1 ≤ 256 ^ (j - i - 1) := Nat.one_le_pow _ _ (by decide)
          have h2 : c < 256 * 256 ^ (j - i - 1) := by
            have := Nat.mul_le_mul_left 256 h1; omega
          exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
        exact congrArg (· % 256) (Nat.div_eq_of_lt hlt_mul)
  have hle_old : byteAt w i * 256 ^ i ≤ w.toNat := by
    have h1 := Nat.div_add_mod w.toNat (256 ^ i)
    have h2 : byteAt w i ≤ w.toNat / 256 ^ i := Nat.mod_le _ _
    have h3 := Nat.mul_le_mul_right (256 ^ i) h2
    rw [Nat.mul_comm (256 ^ i)] at h1; omega
  have hsub_div : ∀ k ≤ 7, (w.toNat - byteAt w i * 256 ^ i) / 256 ^ k = w.toNat / 256 ^ k - (byteAt w i * 256 ^ i) / 256 ^ k := by
    intro k hk; apply div_mod_sub_no_borrow _ _ hle_old k
    intro j hj; rw [hterm_byte (byteAt w i) hlt_old j (by omega)]
    split
    · subst_vars; exact Nat.le_refl _
    · omega
  have hsub_mod : ∀ j < 7, ((w.toNat - byteAt w i * 256 ^ i) / 256 ^ j) % 256 = if j = i then 0 else byteAt w j := by
    intro j hj; rw [hsub_div j (by omega)]
    have h1 := hterm_byte (byteAt w i) hlt_old j hj
    have hle_j : (byteAt w i * 256 ^ i) / 256 ^ j ≤ w.toNat / 256 ^ j := Nat.div_le_div_right hle_old
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte] at h1 ⊢
      have hb : (w.toNat / 256 ^ j) % 256 = byteAt w j := rfl
      omega
    · simp only [hji, ↓reduceIte] at h1 ⊢
      have hb : (w.toNat / 256 ^ j) % 256 = byteAt w j := rfl
      omega
  have hsub_lt56 : w.toNat - byteAt w i * 256 ^ i < 2 ^ 56 := by have := hv.1; omega
  have h255_lt56 : 255 * 256 ^ 6 < 2 ^ 56 := by decide
  have h56_lt64 : 2 ^ 56 + 2 ^ 56 < 2 ^ 64 := by decide
  have hres_nat : (setLane w i e).toNat = (w.toNat - byteAt w i * 256 ^ i) + (e + 128).toNat * 256 ^ i := by
    unfold setLane
    have hsub_u : (w - (((w >>> (i * 8).toUInt64) &&& 0xFF) <<< (i * 8).toUInt64)).toNat = w.toNat - byteAt w i * 256 ^ i := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hold_sh]; exact hle_old)), hold_sh]
    rw [UInt64.toNat_add, hsub_u, hb_sh]
    exact Nat.mod_eq_of_lt (by
      have : (e + 128).toNat * 256 ^ i ≤ 255 * 256 ^ 6 := Nat.mul_le_mul (by omega) hpow_lt
      omega)
  have hadd_div : ∀ k ≤ 7, (setLane w i e).toNat / 256 ^ k =
      (w.toNat - byteAt w i * 256 ^ i) / 256 ^ k + ((e + 128).toNat * 256 ^ i) / 256 ^ k := by
    intro k hk; rw [hres_nat]; apply div_mod_add_no_carry _ _ k
    intro j hj; rw [hsub_mod j (by omega), hterm_byte _ (by omega) j (by omega)]
    split
    · omega
    · exact Nat.mod_lt _ (by decide)
  have hbyte_eq : ∀ j < 7, byteAt (setLane w i e) j = if j = i then (e + 128).toNat else byteAt w j := by
    intro j hj; simp only [byteAt]; rw [hadd_div j (by omega)]
    have h1 := hsub_mod j hj; have h2 := hterm_byte (e + 128).toNat (by omega) j hj
    have hlt_j : byteAt w j < 256 := Nat.mod_lt _ (by decide)
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte] at h1 h2 ⊢
      rw [Nat.add_mod, h1, h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · simp only [hji, ↓reduceIte] at h1 h2 ⊢
      rw [Nat.add_mod, h1, h2, Nat.add_zero, Nat.mod_eq_of_lt hlt_j]; rfl
  have hlt56 : (setLane w i e).toNat < 2 ^ 56 := by
    have hdiv7 : (setLane w i e).toNat / 256 ^ 7 = 0 := by
      rw [hadd_div 7 (by decide)]
      have d1 : (w.toNat - byteAt w i * 256 ^ i) / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by simpa using hsub_lt56)
      have d2 : ((e + 128).toNat * 256 ^ i) / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by
        have : (e + 128).toNat * 256 ^ i ≤ 255 * 256 ^ 6 := Nat.mul_le_mul (by omega) hpow_lt
        have h2567 : 2 ^ 56 = 256 ^ 7 := by decide
        omega)
      rw [d1, d2]
    have : (setLane w i e).toNat < 256 ^ 7 := by
      cases Nat.lt_or_ge (setLane w i e).toNat (256 ^ 7) with
      | inl h => exact h
      | inr h => have := Nat.div_pos h (by decide : 0 < 256 ^ 7); omega
    simpa using this
  refine ⟨⟨hlt56, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun j hj hne => by simpa [hne] using hbyte_eq j hj⟩
  · rw [hbyte_eq 0 (by decide)]; split; omega; exact hv.2.1
  · rw [hbyte_eq 1 (by decide)]; split; omega; exact hv.2.2.1
  · rw [hbyte_eq 2 (by decide)]; split; omega; exact hv.2.2.2.1
  · rw [hbyte_eq 3 (by decide)]; split; omega; exact hv.2.2.2.2.1
  · rw [hbyte_eq 4 (by decide)]; split; omega; exact hv.2.2.2.2.2.1
  · rw [hbyte_eq 5 (by decide)]; split; omega; exact hv.2.2.2.2.2.2.1
  · rw [hbyte_eq 6 (by decide)]; split; omega; exact hv.2.2.2.2.2.2.2
  · simpa using hbyte_eq i hi

private theorem packedZero_valid : PackedValid packedZero := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem siLaneOf_inj {s1 s2 : String} {i : Nat}
    (h1 : siLaneOf s1 = some i) (h2 : siLaneOf s2 = some i) : s1 = s2 := by
  have h1' : (s1 = "A" ∧ i = 0) ∨ (s1 = "K" ∧ i = 1) ∨ (s1 = "cd" ∧ i = 2) ∨
      (s1 = "kg" ∧ i = 3) ∨ (s1 = "m" ∧ i = 4) ∨ (s1 = "mol" ∧ i = 5) ∨ (s1 = "s" ∧ i = 6) := by
    unfold siLaneOf at h1; repeat (split at h1 <;> simp_all)
  have h2' : (s2 = "A" ∧ i = 0) ∨ (s2 = "K" ∧ i = 1) ∨ (s2 = "cd" ∧ i = 2) ∨
      (s2 = "kg" ∧ i = 3) ∨ (s2 = "m" ∧ i = 4) ∨ (s2 = "mol" ∧ i = 5) ∨ (s2 = "s" ∧ i = 6) := by
    unfold siLaneOf at h2; repeat (split at h2 <;> simp_all)
  rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2' with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | rfl | omega

theorem packEntries_spec (l : List (String × Int)) (hc : Canon l) (hp : canPack l = true) :
    PackedValid (packEntries l) ∧ unpackEntries (packEntries l) = l := by
  suffices ∀ (w : UInt64), PackedValid w →
      (∀ p ∈ l, ∀ x, siLaneOf p.1 = siLaneOf x → expOf (unpackEntries w) x = 0) →
      PackedValid (l.foldl (fun w p => match siLaneOf p.1 with | some i => setLane w i p.2 | none => w) w) ∧
      ∀ x, expOf (unpackEntries (l.foldl (fun w p => match siLaneOf p.1 with | some i => setLane w i p.2 | none => w) w)) x =
           expOf (unpackEntries w) x + expOf l x by
    have hz : ∀ x, expOf (unpackEntries packedZero) x = 0 := fun x => by
      rw [expOf_unpackEntries]
      have b0 : byteAt packedZero 0 = 128 := by decide
      have b1 : byteAt packedZero 1 = 128 := by decide
      have b2 : byteAt packedZero 2 = 128 := by decide
      have b3 : byteAt packedZero 3 = 128 := by decide
      have b4 : byteAt packedZero 4 = 128 := by decide
      have b5 : byteAt packedZero 5 = 128 := by decide
      have b6 : byteAt packedZero 6 = 128 := by decide
      simp [b0, b1, b2, b3, b4, b5, b6]
    have h0 := this packedZero packedZero_valid (fun _ _ x _ => hz x)
    refine ⟨h0.1, canon_ext _ _ (unpackEntries_canon _) hc fun x => ?_⟩
    unfold packEntries
    rw [h0.2 x, hz x]; omega
  induction l with
  | nil =>
    intro w hv _
    exact ⟨hv, fun x => by simp [expOf]⟩
  | cons a rest ih =>
    intro w hv hzero
    rcases hc with ⟨hpw, hnz⟩
    have hpw' := List.pairwise_cons.mp hpw
    have hc_rest : Canon rest := ⟨hpw'.2, fun p h => hnz p (List.mem_cons_of_mem _ h)⟩
    simp only [canPack, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨⟨hsome, he1⟩, he2⟩, hp_rest⟩
    cases hlane : siLaneOf a.1 with
    | none => simp [hlane] at hsome
    | some i =>
      have hi7 : i < 7 := by
        unfold siLaneOf at hlane
        split at hlane
        · cases hlane; decide
        · split at hlane
          · cases hlane; decide
          · split at hlane
            · cases hlane; decide
            · split at hlane
              · cases hlane; decide
              · split at hlane
                · cases hlane; decide
                · split at hlane
                  · cases hlane; decide
                  · split at hlane
                    · cases hlane; decide
                    · cases hlane
      have hset := setLane_valid_and_bytes w hv i hi7 a.2 he1 he2
      have hzero_a := hzero a (List.mem_cons_self ..) a.1 rfl
      have hfold : ((a :: rest).foldl (fun w p => match siLaneOf p.1 with | some i => setLane w i p.2 | none => w) w) =
          rest.foldl (fun w p => match siLaneOf p.1 with | some i => setLane w i p.2 | none => w) (setLane w i a.2) := by
        simp [hlane]
      rw [hfold]
      have hstep : ∀ x, expOf (unpackEntries (setLane w i a.2)) x =
          expOf (unpackEntries w) x + (if a.1 = x then a.2 else 0) := by
        intro x
        rw [expOf_unpackEntries, expOf_unpackEntries]
        have hname : (a.1 = "A" ∧ i = 0) ∨ (a.1 = "K" ∧ i = 1) ∨ (a.1 = "cd" ∧ i = 2) ∨
            (a.1 = "kg" ∧ i = 3) ∨ (a.1 = "m" ∧ i = 4) ∨ (a.1 = "mol" ∧ i = 5) ∨ (a.1 = "s" ∧ i = 6) := by
          unfold siLaneOf at hlane
          repeat (split at hlane <;> simp_all)
        rcases hname with ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ <;>
        · rw [ha1] at hzero_a ⊢
          simp only [expOf_unpackEntries] at hzero_a
          by_cases hx : x = "A"
          · subst hx; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
          · by_cases hx2 : x = "K"
            · subst hx2; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
            · by_cases hx3 : x = "cd"
              · subst hx3; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
              · by_cases hx4 : x = "kg"
                · subst hx4; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
                · by_cases hx5 : x = "m"
                  · subst hx5; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
                  · by_cases hx6 : x = "mol"
                    · subst hx6; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
                    · by_cases hx7 : x = "s"
                      · subst hx7; simp [hset.2.1, hset.2.2] at hzero_a ⊢ <;> omega
                      · simp [hx, hx2, hx3, hx4, hx5, hx6, hx7, Ne.symm hx, Ne.symm hx2, Ne.symm hx3, Ne.symm hx4, Ne.symm hx5, Ne.symm hx6, Ne.symm hx7]
      have hzero_rest : ∀ p ∈ rest, ∀ x, siLaneOf p.1 = siLaneOf x → expOf (unpackEntries (setLane w i a.2)) x = 0 := by
        intro p hp' x hpx
        rw [hstep x, hzero p (List.mem_cons_of_mem _ hp') x hpx]
        have hne : a.1 ≠ x := by
          intro hax; subst hax
          have hlt : a.1 < p.1 := hpw'.1 p hp'
          have heq := siLaneOf_inj hlane (hpx.trans hlane)
          rw [heq] at hlt
          exact String.lt_irrefl _ hlt
        simp [hne]
      have hih := ih hc_rest hp_rest (setLane w i a.2) hset.1 hzero_rest
      refine ⟨hih.1, fun x => ?_⟩
      rw [hih.2 x, hstep x, expOf]
      omega

/-- The dimension of a canonical list (bit-packed for SI dimensions, general list otherwise). -/
@[inline] def Dimension.ofCanon (l : List (String × Int)) (h : Canon l) : Dimension :=
  if hp : canPack l = true then
    .packed (packEntries l) (packEntries_spec l h hp).1
  else
    .general l h (Bool.eq_false_iff.mpr hp) (entriesHash l) rfl (entriesHashInv l) rfl

theorem Dimension.entries_ofCanon (l : List (String × Int)) (h : Canon l) :
    (Dimension.ofCanon l h).entries = l := by
  unfold Dimension.ofCanon
  split
  · rename_i hp; exact (packEntries_spec l h hp).2
  · rfl

/-- **Two dimensions are equal when their entries are** (the hashes and proofs follow). -/
theorem Dimension.eq_of_entries {a b : Dimension} (h : a.entries = b.entries) : a = b := by
  cases a with
  | packed w1 v1 =>
    cases b with
    | packed w2 v2 =>
      have heq := unpackEntries_inj v1 v2 h
      subst heq; rfl
    | general eb cb nb _ _ _ _ =>
      have hc := canPack_unpackEntries v1
      simp only [Dimension.entries] at h; rw [h] at hc; rw [hc] at nb; cases nb
  | general ea ca na ha hea hia heia =>
    cases b with
    | packed w2 v2 =>
      have hc := canPack_unpackEntries v2
      simp only [Dimension.entries] at h; rw [← h] at hc; rw [hc] at na; cases na
    | general eb cb nb hb heb hib heib =>
      simp only [Dimension.entries] at h; subst h; subst hea; subst heb; subst heia; subst heib; rfl

/-- Fast dimension equality: 1-instruction `UInt64` compare for packed SI dimensions, pointer/hash/list for general. -/
@[inline] def Dimension.fastEq (a b : @& Dimension) : Bool :=
  match a, b with
  | .packed w1 _, .packed w2 _ => w1 == w2
  | .packed .., .general .. => false
  | .general .., .packed .. => false
  | .general es1 _ _ h1 _ _ _, .general es2 _ _ h2 _ _ _ =>
    if h1 != h2 then false
    else withPtrEq es1 es2 (fun _ =>
      match es1, es2 with
      | [(s1, e1)], [(s2, e2)] => s1 == s2 && e1 == e2
      | es1, es2 => es1 == es2) (by
      intro hab; subst hab
      cases es1 with
      | nil => rfl
      | cons p ps =>
        cases ps with
        | nil => simp
        | cons q qs => simp)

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

theorem packedInv_spec {w : UInt64} (hv : PackedValid w) :
    PackedValid (packedInv w) ∧ ∀ i < 7, byteAt (packedInv w) i = 256 - byteAt w i := by
  have hlt := hv.1
  have hsub : (packedInv w).toNat = (0x00FFFFFFFFFFFFFF - w.toNat) + 0x0001010101010101 := by
    unfold packedInv
    rw [UInt64.toNat_sub_of_le]
    · simp only [UInt64.toNat_ofNat]; omega
    · exact UInt64.le_iff_toNat_le.mpr (by simp [UInt64.toNat_ofNat]; omega)
  have hff_byte : ∀ i < 7, (0x00FFFFFFFFFFFFFF / 256 ^ i) % 256 = 255 := by
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h01_byte : ∀ i < 7, (0x0001010101010101 / 256 ^ i) % 256 = 1 := by
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hge1 : ∀ i < 7, 1 ≤ byteAt w i := by
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2.1
    · exact hv.2.2.2.2.1
    · exact hv.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2
  have hsub_div : ∀ k ≤ 7, (0x00FFFFFFFFFFFFFF - w.toNat) / 256 ^ k = 0x00FFFFFFFFFFFFFF / 256 ^ k - w.toNat / 256 ^ k := by
    intro k hk
    apply div_mod_sub_no_borrow _ _ (by omega) k
    intro i hi
    rw [hff_byte i (by omega)]
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hsub_mod : ∀ i < 7, ((0x00FFFFFFFFFFFFFF - w.toNat) / 256 ^ i) % 256 = 255 - byteAt w i := by
    intro i hi
    rw [hsub_div i (by omega)]
    have h1 := hff_byte i hi
    have hle_i : w.toNat / 256 ^ i ≤ 0x00FFFFFFFFFFFFFF / 256 ^ i := Nat.div_le_div_right (by omega)
    have hmod_le : (w.toNat / 256 ^ i) % 256 ≤ (0x00FFFFFFFFFFFFFF / 256 ^ i) % 256 := by
      rw [h1]; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    simp only [byteAt]; omega
  have hadd_div : ∀ k ≤ 7, ((0x00FFFFFFFFFFFFFF - w.toNat) + 0x0001010101010101) / 256 ^ k =
      (0x00FFFFFFFFFFFFFF - w.toNat) / 256 ^ k + 0x0001010101010101 / 256 ^ k := by
    intro k hk
    apply div_mod_add_no_carry _ _ k
    intro i hi
    rw [hsub_mod i (by omega), h01_byte i (by omega)]
    have := hge1 i (by omega); omega
  have hbytes : ∀ i < 7, byteAt (packedInv w) i = 256 - byteAt w i := by
    intro i hi
    simp only [byteAt]
    rw [hsub, hadd_div i (by omega)]
    have h1 := hsub_mod i hi
    have h2 := h01_byte i hi
    have h3 := hge1 i hi
    simp only [byteAt] at h1 h3
    omega
  have hlt56 : (packedInv w).toNat < 2 ^ 56 := by
    have hdiv7 : (packedInv w).toNat / 256 ^ 7 = 0 := by
      rw [hsub, hadd_div 7 (by decide), hsub_div 7 (by decide)]
      have h1 : 0x00FFFFFFFFFFFFFF / 256 ^ 7 = 0 := by decide
      have h2 : 0x0001010101010101 / 256 ^ 7 = 0 := by decide
      have h3 : w.toNat / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by simpa using hlt)
      rw [h1, h3]
    have : (packedInv w).toNat < 256 ^ 7 := by
      cases Nat.lt_or_ge (packedInv w).toNat (256 ^ 7) with
      | inl h => exact h
      | inr h =>
        have : 1 ≤ (packedInv w).toNat / 256 ^ 7 := Nat.div_pos h (by decide)
        omega
    simpa using this
  refine ⟨⟨hlt56, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hbytes⟩
  · rw [hbytes 0 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 0) (by decide : 0 < 256); simp only [byteAt]; omega
  · rw [hbytes 1 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 1) (by decide : 0 < 256); simp only [byteAt]; omega
  · rw [hbytes 2 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 2) (by decide : 0 < 256); simp only [byteAt]; omega
  · rw [hbytes 3 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 3) (by decide : 0 < 256); simp only [byteAt]; omega
  · rw [hbytes 4 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 4) (by decide : 0 < 256); simp only [byteAt]; omega
  · rw [hbytes 5 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 5) (by decide : 0 < 256); simp only [byteAt]; omega
  · rw [hbytes 6 (by decide)]; have := Nat.mod_lt (w.toNat / 256 ^ 6) (by decide : 0 < 256); simp only [byteAt]; omega

private theorem packedMidRange_bytes {w1 w2 : UInt64} (h : packedMidRange w1 w2 = true) :
    ∀ i < 7, 64 ≤ byteAt w1 i ∧ byteAt w1 i ≤ 191 ∧ 64 ≤ byteAt w2 i ∧ byteAt w2 i ≤ 191 := by
  intro i hi
  unfold packedMidRange at h
  have hbit : (((w1 ^^^ (w1 <<< 1)) &&& (w2 ^^^ (w2 <<< 1))) &&& 0x0080808080808080).toBitVec.getLsbD (i * 8 + 7) = true := by
    rw [beq_iff_eq.mp h]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_xor, Bool.and_eq_true] at hbit
  have hget : ∀ (w : UInt64),
      (w.toBitVec.getLsbD (i * 8 + 7) ^^ w.toBitVec.getLsbD (i * 8 + 6)) = true →
      64 ≤ byteAt w i ∧ byteAt w i ≤ 191 := by
    intro w hwx
    have h7 : w.toBitVec.getLsbD (i * 8 + 7) = decide ((byteAt w i / 128) % 2 = 1) := by
      change w.toNat.testBit (i * 8 + 7) = _
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : w.toNat / 2 ^ (i * 8 + 7) % 2 = (byteAt w i / 128) % 2 := by
        simp only [byteAt]
        rw [show 2 ^ (i * 8 + 7) = 256 ^ i * 128 by
          rw [Nat.pow_add, show 256 ^ i = (2 ^ 8) ^ i by rfl, ← Nat.pow_mul, Nat.mul_comm 8 i], ← Nat.div_div_eq_div_mul]
        have hq := Nat.div_add_mod (w.toNat / 256 ^ i) 256
        omega
      rw [this]
    have h6 : w.toBitVec.getLsbD (i * 8 + 6) = decide ((byteAt w i / 64) % 2 = 1) := by
      change w.toNat.testBit (i * 8 + 6) = _
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : w.toNat / 2 ^ (i * 8 + 6) % 2 = (byteAt w i / 64) % 2 := by
        simp only [byteAt]
        rw [show 2 ^ (i * 8 + 6) = 256 ^ i * 64 by
          rw [Nat.pow_add, show 256 ^ i = (2 ^ 8) ^ i by rfl, ← Nat.pow_mul, Nat.mul_comm 8 i], ← Nat.div_div_eq_div_mul]
        have hq := Nat.div_add_mod (w.toNat / 256 ^ i) 256
        omega
      rw [this]
    rw [h7, h6] at hwx
    have hlt : byteAt w i < 256 := Nat.mod_lt _ (by decide)
    by_cases c7 : (byteAt w i / 128) % 2 = 1 <;> by_cases c6 : (byteAt w i / 64) % 2 = 1 <;> simp [c7, c6] at hwx <;> omega
  have hshbv : (UInt64.toBitVec 1 % 64) = BitVec.ofNat 64 1 := by decide
  have hsh_get : ∀ (u : BitVec 64), (u <<< (UInt64.toBitVec 1 % 64)).getLsbD (i * 8 + 7) = u.getLsbD (i * 8 + 6) := by
    intro u
    rw [hshbv, show u <<< BitVec.ofNat 64 1 = u <<< (1 : Nat) from rfl, BitVec.getLsbD_shiftLeft]
    simp [show i * 8 + 7 < 64 by omega, show i * 8 + 7 - 1 = i * 8 + 6 by omega]
  have hb1 : (w1.toBitVec.getLsbD (i * 8 + 7) ^^ w1.toBitVec.getLsbD (i * 8 + 6)) = true := by
    have := hbit.1.1; rwa [hsh_get] at this
  have hb2 : (w2.toBitVec.getLsbD (i * 8 + 7) ^^ w2.toBitVec.getLsbD (i * 8 + 6)) = true := by
    have := hbit.1.2; rwa [hsh_get] at this
  exact ⟨(hget w1 hb1).1, (hget w1 hb1).2, (hget w2 hb2).1, (hget w2 hb2).2⟩

theorem packedAdd_spec {w1 w2 : UInt64} (v1 : PackedValid w1) (v2 : PackedValid w2)
    (hmid : packedMidRange w1 w2 = true) (hnz : packedNoZero (w1 + w2 - packedZero) = true) :
    PackedValid (w1 + w2 - packedZero) ∧
    ∀ i < 7, byteAt (w1 + w2 - packedZero) i = byteAt w1 i + byteAt w2 i - 128 := by
  have hm := packedMidRange_bytes hmid
  have hv1 := v1.1; have hv2 := v2.1
  have h40_byte : ∀ i < 7, (0x0040404040404040 / 256 ^ i) % 256 = 64 := by
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hle_of_bytes : ∀ a b : Nat, ∀ k, a / 256 ^ k ≤ b / 256 ^ k →
      (∀ i < k, (a / 256 ^ i) % 256 ≤ (b / 256 ^ i) % 256) → a ≤ b := by
    intro a b k
    induction k with
    | zero => intro h _; simpa using h
    | succ k ih =>
      intro hdiv hmod
      apply ih
      · have hk := hmod k (by omega)
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hdiv
        omega
      · exact fun i hi => hmod i (by omega)
  have h40_div7 : 0x0040404040404040 / 256 ^ 7 = 0 := by decide
  have h40_le1 : 0x0040404040404040 ≤ w1.toNat := by
    apply hle_of_bytes _ _ 7 (by rw [h40_div7]; exact Nat.zero_le _)
    intro i hi; rw [h40_byte i hi]; exact (hm i hi).1
  have h40_le2 : 0x0040404040404040 ≤ w2.toNat := by
    apply hle_of_bytes _ _ 7 (by rw [h40_div7]; exact Nat.zero_le _)
    intro i hi; rw [h40_byte i hi]; exact (hm i hi).2.2.1
  have hres_nat : (w1 + w2 - packedZero).toNat = (w1.toNat - 0x0040404040404040) + (w2.toNat - 0x0040404040404040) := by
    have hadd : (w1 + w2).toNat = w1.toNat + w2.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hge : packedZero.toNat ≤ (w1 + w2).toNat := by
      rw [hadd]; simp only [packedZero, UInt64.toNat_ofNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hge), hadd]
    simp only [packedZero, UInt64.toNat_ofNat]; omega
  have hs1_div : ∀ k ≤ 7, (w1.toNat - 0x0040404040404040) / 256 ^ k = w1.toNat / 256 ^ k - 0x0040404040404040 / 256 ^ k := by
    intro k hk; apply div_mod_sub_no_borrow _ _ h40_le1 k; intro i hi; rw [h40_byte i (by omega)]; exact (hm i (by omega)).1
  have hs2_div : ∀ k ≤ 7, (w2.toNat - 0x0040404040404040) / 256 ^ k = w2.toNat / 256 ^ k - 0x0040404040404040 / 256 ^ k := by
    intro k hk; apply div_mod_sub_no_borrow _ _ h40_le2 k; intro i hi; rw [h40_byte i (by omega)]; exact (hm i (by omega)).2.2.1
  have hs1_mod : ∀ i < 7, ((w1.toNat - 0x0040404040404040) / 256 ^ i) % 256 = byteAt w1 i - 64 := by
    intro i hi; rw [hs1_div i (by omega)]
    have h1 := h40_byte i hi; have h2 := (hm i hi).1
    have hle_i : 0x0040404040404040 / 256 ^ i ≤ w1.toNat / 256 ^ i := Nat.div_le_div_right h40_le1
    simp only [byteAt] at h2 ⊢; omega
  have hs2_mod : ∀ i < 7, ((w2.toNat - 0x0040404040404040) / 256 ^ i) % 256 = byteAt w2 i - 64 := by
    intro i hi; rw [hs2_div i (by omega)]
    have h1 := h40_byte i hi; have h2 := (hm i hi).2.2.1
    have hle_i : 0x0040404040404040 / 256 ^ i ≤ w2.toNat / 256 ^ i := Nat.div_le_div_right h40_le2
    simp only [byteAt] at h2 ⊢; omega
  have hadd_div : ∀ k ≤ 7, (w1 + w2 - packedZero).toNat / 256 ^ k =
      (w1.toNat - 0x0040404040404040) / 256 ^ k + (w2.toNat - 0x0040404040404040) / 256 ^ k := by
    intro k hk; rw [hres_nat]; apply div_mod_add_no_carry _ _ k
    intro i hi; rw [hs1_mod i (by omega), hs2_mod i (by omega)]
    have := hm i (by omega); omega
  have hbytes : ∀ i < 7, byteAt (w1 + w2 - packedZero) i = byteAt w1 i + byteAt w2 i - 128 := by
    intro i hi; simp only [byteAt]; rw [hadd_div i (by omega)]
    have h1 := hs1_mod i hi; have h2 := hs2_mod i hi; have h3 := hm i hi
    simp only [byteAt] at h1 h2 h3 ⊢; omega
  have hlt56 : (w1 + w2 - packedZero).toNat < 2 ^ 56 := by
    have hdiv7 : (w1 + w2 - packedZero).toNat / 256 ^ 7 = 0 := by
      rw [hadd_div 7 (by decide), hs1_div 7 (by decide), hs2_div 7 (by decide)]
      have hd1 : w1.toNat / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by simpa using hv1)
      have hd2 : w2.toNat / 256 ^ 7 = 0 := Nat.div_eq_of_lt (by simpa using hv2)
      have hd40 : 0x0040404040404040 / 256 ^ 7 = 0 := by decide
      rw [hd1, hd2, hd40]
    have : (w1 + w2 - packedZero).toNat < 256 ^ 7 := by
      cases Nat.lt_or_ge (w1 + w2 - packedZero).toNat (256 ^ 7) with
      | inl h => exact h
      | inr h => have : 1 ≤ (w1 + w2 - packedZero).toNat / 256 ^ 7 := Nat.div_pos h (by decide); omega
    simpa using this
  -- Prove each byte ≥ 1 from `packedNoZero`
  unfold packedNoZero at hnz
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnz
  rcases hnz with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hge1 : ∀ (k : Nat) (hk : k < 7), laneByteU8 (w1 + w2 - packedZero) (k * 8).toUInt64 ≠ 0 →
      1 ≤ byteAt (w1 + w2 - packedZero) k := by
    intro k hk hne
    rw [← laneByteU8_toNat _ k hk]
    have : (laneByteU8 (w1 + w2 - packedZero) (k * 8).toUInt64).toNat ≠ 0 := fun hz =>
      hne (UInt8.toNat_inj.mp hz)
    omega
  exact ⟨⟨hlt56, hge1 0 (by decide) h0, hge1 1 (by decide) h1, hge1 2 (by decide) h2,
    hge1 3 (by decide) h3, hge1 4 (by decide) h4, hge1 5 (by decide) h5, hge1 6 (by decide) h6⟩, hbytes⟩

/-- **The product of two dimensions**: exponents add (`expOf_merge`), the result canonical (`merge_canon`).
SWAR bit-packed O(1) path for SI dimensions (zero `List`/`Prod`/`String` alloc), plus 1-entry XOR-hash path for general. -/
def Dimension.mul (a b : @& Dimension) : Dimension :=
  match a, b with
  | .packed w1 v1, .packed w2 v2 =>
    if hmid : packedMidRange w1 w2 = true then
      let res := w1 + w2 - packedZero
      if hnz : packedNoZero res = true then
        .packed res (packedAdd_spec v1 v2 hmid hnz).1
      else
        Dimension.ofCanon (merge (unpackEntries w1) (unpackEntries w2)) (merge_canon _ _ (unpackEntries_canon w1) (unpackEntries_canon w2))
    else
      Dimension.ofCanon (merge (unpackEntries w1) (unpackEntries w2)) (merge_canon _ _ (unpackEntries_canon w1) (unpackEntries_canon w2))
  | .general [p] ha na hha heha hiha heiha, .general [q] hb nb hhb hehb hihb heihb =>
    if hpq : strLtFast p.1 q.1 = true then
      have hpq' : p.1 < q.1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hpq)
      have hnp : canPack [p, q] = false := by simp only [canPack, List.all_cons, List.all_nil, Bool.and_true] at na ⊢; rw [na]; rfl
      .general (p :: [q])
       ⟨List.pairwise_cons.mpr ⟨fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact hpq'; cases hr), hb.1⟩,
        fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact ha.2 _ (List.mem_cons_self ..); exact hb.2 r hr)⟩
       hnp
       (hha ^^^ hhb)
       (by rw [heha, hehb, entriesHash_pair])
       (hiha ^^^ hihb)
       (by rw [heiha, heihb, entriesHashInv_pair])
    else if hqp : strLtFast q.1 p.1 = true then
      have hqp' : q.1 < p.1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hqp)
      have hnp : canPack [q, p] = false := by simp only [canPack, List.all_cons, List.all_nil, Bool.and_true] at nb ⊢; rw [nb]; rfl
      .general (q :: [p])
       ⟨List.pairwise_cons.mpr ⟨fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact hqp'; cases hr), ha.1⟩,
        fun r hr => (by rcases List.mem_cons.mp hr with rfl | hr; exact hb.2 _ (List.mem_cons_self ..); exact ha.2 r hr)⟩
       hnp
       (hha ^^^ hhb)
       (by rw [heha, hehb, entriesHash_pair, UInt64.xor_comm])
       (hiha ^^^ hihb)
       (by rw [heiha, heihb, entriesHashInv_pair, UInt64.xor_comm])
    else
      Dimension.ofCanon (merge [p] [q]) (merge_canon _ _ ha hb)
  | a, b => Dimension.ofCanon (merge a.entries b.entries) (merge_canon _ _ a.canon b.canon)

theorem Dimension.exp_mul (a b : Dimension) (x : String) : (a.mul b).exp x = a.exp x + b.exp x := by
  cases a with
  | packed w1 v1 =>
    cases b with
    | packed w2 v2 =>
      simp only [Dimension.mul]
      split
      · rename_i hmid
        split
        · rename_i hnz
          have hsp := (packedAdd_spec v1 v2 hmid hnz).2
          have hm := packedMidRange_bytes hmid
          simp only [Dimension.exp, Dimension.entries, expOf_unpackEntries]
          have h0 := hsp 0 (by decide); have h1 := hsp 1 (by decide); have h2 := hsp 2 (by decide)
          have h3 := hsp 3 (by decide); have h4 := hsp 4 (by decide); have h5 := hsp 5 (by decide)
          have h6 := hsp 6 (by decide)
          have m0 := hm 0 (by decide); have m1 := hm 1 (by decide); have m2 := hm 2 (by decide)
          have m3 := hm 3 (by decide); have m4 := hm 4 (by decide); have m5 := hm 5 (by decide)
          have m6 := hm 6 (by decide)
          by_cases hx : x = "A"
          · subst hx; simp; omega
          · by_cases hx2 : x = "K"
            · subst hx2; simp; omega
            · by_cases hx3 : x = "cd"
              · subst hx3; simp; omega
              · by_cases hx4 : x = "kg"
                · subst hx4; simp; omega
                · by_cases hx5 : x = "m"
                  · subst hx5; simp; omega
                  · by_cases hx6 : x = "mol"
                    · subst hx6; simp; omega
                    · by_cases hx7 : x = "s"
                      · subst hx7; simp; omega
                      · simp [hx, hx2, hx3, hx4, hx5, hx6, hx7]
        · simp only [Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge ..
      · simp only [Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge ..
    | general _ _ _ _ _ _ _ =>
      simp only [Dimension.mul, Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge ..
  | general ea ha na hha heha hiha heiha =>
    cases b with
    | packed w2 v2 =>
      have hmul_eq : (Dimension.general ea ha na hha heha hiha heiha).mul (.packed w2 v2) =
          Dimension.ofCanon (merge ea (unpackEntries w2)) (merge_canon _ _ ha (unpackEntries_canon w2)) := by
        cases ea with
        | nil => rfl
        | cons _ ps => cases ps <;> rfl
      rw [hmul_eq]; simp only [Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge ..
    | general eb hb nb hhb hehb hihb heihb =>
      cases ea with
      | nil => simp only [Dimension.mul, Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge [] eb x
      | cons p ps =>
        cases ps with
        | nil =>
          cases eb with
          | nil => simp only [Dimension.mul, Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge [p] [] x
          | cons q qs =>
            cases qs with
            | nil =>
              simp only [Dimension.mul]
              split
              · simp only [Dimension.exp, Dimension.entries, expOf]; omega
              · split
                · simp only [Dimension.exp, Dimension.entries, expOf]; omega
                · simp only [Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge [p] [q] x
            | cons r rs => simp only [Dimension.mul, Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge [p] (q :: r :: rs) x
        | cons r rs => simp only [Dimension.mul, Dimension.exp, Dimension.entries_ofCanon]; exact expOf_merge (p :: r :: rs) eb x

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

/-- **Dimensions are their exponents** (so equality of dimensions is equality of meaning, and is structural). -/
theorem Dimension.ext' {a b : Dimension} (h : ∀ x, a.exp x = b.exp x) : a = b :=
  Dimension.eq_of_entries (canon_ext _ _ a.canon b.canon h)

theorem Dimension.exp_one (x : String) : Dimension.one.exp x = 0 := by
  simp only [Dimension.exp, Dimension.one, Dimension.entries_ofCanon, expOf]

/-! ### The group laws, for free from `Dimension.ext'` (each is the same law on exponents) -/

theorem Dimension.mul_comm (a b : Dimension) : a.mul b = b.mul a := Dimension.ext' fun x => by simp [Dimension.exp_mul]; omega
theorem Dimension.mul_assoc (a b c : Dimension) : (a.mul b).mul c = a.mul (b.mul c) := Dimension.ext' fun x => by simp [Dimension.exp_mul]; omega
theorem Dimension.one_mul (a : Dimension) : Dimension.one.mul a = a := Dimension.ext' fun x => by simp [Dimension.exp_mul, Dimension.exp_one]
theorem Dimension.mul_one (a : Dimension) : a.mul Dimension.one = a := Dimension.ext' fun x => by simp [Dimension.exp_mul, Dimension.exp_one]

/-- The inverse: every exponent negated (1-instruction SWAR `0x0101010101010100 - w` for packed SI dimensions). -/
def Dimension.inv (a : @& Dimension) : Dimension :=
  match a with
  | .packed w v => .packed (packedInv w) (packedInv_spec v).1
  | .general es ca .. =>
    Dimension.ofCanon (es.map (fun p => (p.1, -p.2))) (by
      obtain ⟨hp, hz⟩ := ca
      refine ⟨List.pairwise_map.mpr (hp.imp fun h => h), ?_⟩
      intro p hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
      simpa using hz q hq)

theorem expOf_map_neg : ∀ (l : List (String × Int)) (x : String),
    expOf (l.map fun p => (p.1, -p.2)) x = - expOf l x
  | [], _ => rfl
  | (a, e) :: l, x => by simp only [List.map, expOf, expOf_map_neg l x]; split <;> omega

theorem Dimension.exp_inv (a : Dimension) (x : String) : a.inv.exp x = - a.exp x := by
  cases a with
  | packed w v =>
    have hsp := (packedInv_spec v).2
    simp only [Dimension.inv, Dimension.exp, Dimension.entries, expOf_unpackEntries]
    have h0 := hsp 0 (by decide); have h1 := hsp 1 (by decide); have h2 := hsp 2 (by decide)
    have h3 := hsp 3 (by decide); have h4 := hsp 4 (by decide); have h5 := hsp 5 (by decide)
    have h6 := hsp 6 (by decide)
    have lt0 : byteAt w 0 < 256 := Nat.mod_lt _ (by decide)
    have lt1 : byteAt w 1 < 256 := Nat.mod_lt _ (by decide)
    have lt2 : byteAt w 2 < 256 := Nat.mod_lt _ (by decide)
    have lt3 : byteAt w 3 < 256 := Nat.mod_lt _ (by decide)
    have lt4 : byteAt w 4 < 256 := Nat.mod_lt _ (by decide)
    have lt5 : byteAt w 5 < 256 := Nat.mod_lt _ (by decide)
    have lt6 : byteAt w 6 < 256 := Nat.mod_lt _ (by decide)
    by_cases hx : x = "A"
    · subst hx; simp; omega
    · by_cases hx2 : x = "K"
      · subst hx2; simp; omega
      · by_cases hx3 : x = "cd"
        · subst hx3; simp; omega
        · by_cases hx4 : x = "kg"
          · subst hx4; simp; omega
          · by_cases hx5 : x = "m"
            · subst hx5; simp; omega
            · by_cases hx6 : x = "mol"
              · subst hx6; simp; omega
              · by_cases hx7 : x = "s"
                · subst hx7; simp; omega
                · simp [hx, hx2, hx3, hx4, hx5, hx6, hx7]
  | general _ _ _ _ _ _ _ =>
    simp only [Dimension.inv, Dimension.exp]
    rw [Dimension.entries_ofCanon]
    exact expOf_map_neg _ x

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
  · simp only [Dimension.exp, Dimension.entries_ofCanon]; exact expOf_map_mul n _ x

/-- A quotient (`Cents/Poste`), with O(1) SWAR bit-packed path for SI dimensions and 1-XOR path for 1-entry general. -/
def Dimension.div (a b : @& Dimension) : Dimension :=
  match a, b with
  | .packed w1 v1, .packed w2 v2 =>
    let inv2 := packedInv w2
    if hmid : packedMidRange w1 inv2 = true then
      let res := w1 + inv2 - packedZero
      if hnz : packedNoZero res = true then
        .packed res (packedAdd_spec v1 (packedInv_spec v2).1 hmid hnz).1
      else a.mul b.inv
    else a.mul b.inv
  | .packed .., .general .. => a.mul b.inv
  | .general .., .packed .. => a.mul b.inv
  | .general [(k1, e1)] ha na hha heha hiha heiha, .general [(k2, e2)] hb nb hhb hehb hihb heihb =>
    if hlt : strLtFast k1 k2 = true then
      let hlt' : k1 < k2 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hlt)
      let he1 : e1 ≠ 0 := ha.2 (k1, e1) (by simp)
      let he2 : -e2 ≠ 0 := by have := hb.2 (k2, e2) (by simp); omega
      have hnp : canPack [(k1, e1), (k2, -e2)] = false := by
        simp only [canPack, List.all_cons, List.all_nil, Bool.and_true] at na ⊢; rw [na]; rfl
      .general [(k1, e1), (k2, -e2)]
       ⟨by simp [List.pairwise_cons, hlt'], by intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact he1; simp only [List.mem_singleton] at hp; subst hp; exact he2⟩
       hnp
       (hha ^^^ hihb)
       (by rw [heha, heihb, entriesHash_pair, entriesHash_neg_singleton])
       (hiha ^^^ hhb)
       (by rw [heiha, hehb, entriesHashInv_pair, entriesHashInv_neg_singleton])
    else if hgt : strLtFast k2 k1 = true then
      let hgt' : k2 < k1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hgt)
      let he1 : e1 ≠ 0 := ha.2 (k1, e1) (by simp)
      let he2 : -e2 ≠ 0 := by have := hb.2 (k2, e2) (by simp); omega
      have hnp : canPack [(k2, -e2), (k1, e1)] = false := by
        simp only [canPack, List.all_cons, List.all_nil, Bool.and_true] at na ⊢; rw [na]; simp
      .general [(k2, -e2), (k1, e1)]
       ⟨by simp [List.pairwise_cons, hgt'], by intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact he2; simp only [List.mem_singleton] at hp; subst hp; exact he1⟩
       hnp
       (hihb ^^^ hha)
       (by rw [heha, heihb, entriesHash_pair, entriesHash_neg_singleton])
       (hhb ^^^ hiha)
       (by rw [heiha, hehb, entriesHashInv_pair, entriesHashInv_neg_singleton])
    else
      if hz : e1 - e2 = 0 then Dimension.one
      else Dimension.ofCanon [(k1, e1 - e2)] ⟨List.pairwise_singleton _ _, by simp [hz]⟩
  | a, b => a.mul b.inv

theorem Dimension.exp_div (a b : Dimension) (x : String) : (a.div b).exp x = a.exp x - b.exp x := by
  cases a with
  | packed w1 v1 =>
    cases b with
    | packed w2 v2 =>
      dsimp only [Dimension.div]
      split
      · rename_i hmid
        split
        · rename_i hnz
          have hinv := (packedInv_spec v2).2
          have hsp := (packedAdd_spec v1 (packedInv_spec v2).1 hmid hnz).2
          have hm := packedMidRange_bytes hmid
          simp only [Dimension.exp, Dimension.entries, expOf_unpackEntries]
          have h0 := hsp 0 (by decide); have h1 := hsp 1 (by decide); have h2 := hsp 2 (by decide)
          have h3 := hsp 3 (by decide); have h4 := hsp 4 (by decide); have h5 := hsp 5 (by decide)
          have h6 := hsp 6 (by decide)
          have i0 := hinv 0 (by decide); have i1 := hinv 1 (by decide); have i2 := hinv 2 (by decide)
          have i3 := hinv 3 (by decide); have i4 := hinv 4 (by decide); have i5 := hinv 5 (by decide)
          have i6 := hinv 6 (by decide)
          have m0 := hm 0 (by decide); have m1 := hm 1 (by decide); have m2 := hm 2 (by decide)
          have m3 := hm 3 (by decide); have m4 := hm 4 (by decide); have m5 := hm 5 (by decide)
          have m6 := hm 6 (by decide)
          have lt0 : byteAt w2 0 < 256 := Nat.mod_lt _ (by decide)
          have lt1 : byteAt w2 1 < 256 := Nat.mod_lt _ (by decide)
          have lt2 : byteAt w2 2 < 256 := Nat.mod_lt _ (by decide)
          have lt3 : byteAt w2 3 < 256 := Nat.mod_lt _ (by decide)
          have lt4 : byteAt w2 4 < 256 := Nat.mod_lt _ (by decide)
          have lt5 : byteAt w2 5 < 256 := Nat.mod_lt _ (by decide)
          have lt6 : byteAt w2 6 < 256 := Nat.mod_lt _ (by decide)
          by_cases hx : x = "A"
          · subst hx; simp; omega
          · by_cases hx2 : x = "K"
            · subst hx2; simp; omega
            · by_cases hx3 : x = "cd"
              · subst hx3; simp; omega
              · by_cases hx4 : x = "kg"
                · subst hx4; simp; omega
                · by_cases hx5 : x = "m"
                  · subst hx5; simp; omega
                  · by_cases hx6 : x = "mol"
                    · subst hx6; simp; omega
                    · by_cases hx7 : x = "s"
                      · subst hx7; simp; omega
                      · simp [hx, hx2, hx3, hx4, hx5, hx6, hx7]
        · rw [Dimension.exp_mul, Dimension.exp_inv]; omega
      · rw [Dimension.exp_mul, Dimension.exp_inv]; omega
    | general eb hb nb hhb hehb hihb heihb =>
      simp only [Dimension.div, Dimension.exp_mul, Dimension.exp_inv]; omega
  | general ea ha na hha heha hiha heiha =>
    cases b with
    | packed w2 v2 =>
      simp only [Dimension.div, Dimension.exp_mul, Dimension.exp_inv]; omega
    | general eb hb nb hhb hehb hihb heihb =>
      cases ea with
      | nil => simp [Dimension.div, Dimension.exp_mul, Dimension.exp_inv]; omega
      | cons p1 ps1 =>
        cases p1 with | mk k1 e1 =>
        cases ps1 with
        | cons _ _ => simp [Dimension.div, Dimension.exp_mul, Dimension.exp_inv]; omega
        | nil =>
          cases eb with
          | nil => simp [Dimension.div, Dimension.exp_mul, Dimension.exp_inv]; omega
          | cons p2 ps2 =>
            cases p2 with | mk k2 e2 =>
            cases ps2 with
            | cons _ _ => simp [Dimension.div, Dimension.exp_mul, Dimension.exp_inv]; omega
            | nil =>
              simp only [Dimension.div]
              split
              · rename_i hlt
                have hne : k1 ≠ k2 := fun h => by
                  have hlt' : k1 < k2 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hlt)
                  subst h; simp at hlt'
                simp only [Dimension.exp, Dimension.entries, expOf]
                by_cases hx1 : k1 = x <;> by_cases hx2 : k2 = x <;> simp_all <;> omega
              · split
                · rename_i _ hgt
                  have hne : k1 ≠ k2 := fun h => by
                    have hgt' : k2 < k1 := of_decide_eq_true (by rw [← strLtFast_eq]; exact hgt)
                    subst h; simp at hgt'
                  simp only [Dimension.exp, Dimension.entries, expOf]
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
                    rw [Dimension.exp_one]
                    simp only [Dimension.exp, Dimension.entries, expOf]
                    split <;> omega
                  · simp only [Dimension.exp]
                    erw [Dimension.entries_ofCanon]
                    simp only [Dimension.entries, expOf]
                    split <;> omega

/-- **Cancellation**: `Poste · Cents/Poste = Cents` (the case the user's design is for). -/
theorem Dimension.mul_div_cancel (a b : Dimension) : b.mul (a.div b) = a :=
  Dimension.ext' fun x => by simp [Dimension.exp_div, Dimension.exp_mul]; omega

/-- **Equality in one instruction for packed SI dimensions, hash+entries for general**. -/
instance : DecidableEq Dimension := fun a b =>
  match a, b with
  | .packed w1 _, .packed w2 _ =>
    if h : w1 = w2 then isTrue (by subst h; rfl) else isFalse (fun e => h (by cases e; rfl))
  | .packed .., .general .. => isFalse (fun e => by cases e)
  | .general .., .packed .. => isFalse (fun e => by cases e)
  | .general es1 _ _ h1 _ _ _, .general es2 _ _ h2 _ _ _ =>
    if hh : h1 = h2 then
      if h : es1 = es2 then isTrue (Dimension.eq_of_entries h) else isFalse (fun e => h (by cases e; rfl))
    else isFalse (fun e => hh (by cases e; rfl))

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
