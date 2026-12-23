import Mathlib
import Conjectures.TriangleLogSaving.Rg01.LegendreAll

namespace Conjectures.TriangleLogSaving.Rg01Aux

def ones171 : ℕ := 2 ^ 171 - 1
def ones169 : ℕ := 2 ^ 169 - 1

-- Depth-safe popcount on [lo, lo + k) using structural recursion of depth <= 30
def popcntRange (v : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, k + 1 => (if v.testBit lo then 1 else 0) + popcntRange v (lo + 1) k

def popcnt30 (v lo : ℕ) : ℕ := popcntRange v lo 30
def popcnt21 (v lo : ℕ) : ℕ := popcntRange v lo 21
def popcnt19 (v lo : ℕ) : ℕ := popcntRange v lo 19

def popcnt171 (v : ℕ) : ℕ :=
  popcnt30 v 0 + popcnt30 v 30 + popcnt30 v 60 + popcnt30 v 90 + popcnt30 v 120 + popcnt21 v 150

def popcnt169 (v : ℕ) : ℕ :=
  popcnt30 v 0 + popcnt30 v 30 + popcnt30 v 60 + popcnt30 v 90 + popcnt30 v 120 + popcnt19 v 150

def parity171 (v : ℕ) : Bool := popcnt171 v % 2 == 1
def parity169 (v : ℕ) : Bool := popcnt169 v % 2 == 1

private lemma range_succ_eq_insert_image (m : ℕ) :
    Finset.range (m + 1) = insert 0 ((Finset.range m).image (· + 1)) := by
  ext t
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro ht
    cases t with
    | zero => exact Or.inl rfl
    | succ s => exact Or.inr ⟨s, by omega, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩) <;> omega

private lemma mod2_add_beq_one (x y : ℕ) :
    ((x + y) % 2 == 1) = xor (x % 2 == 1) (y % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [Nat.add_mod, hx, hy]

private lemma xor_and_distrib_right_nat (x y z : ℕ) :
    (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl

lemma popcntRange_eq (v lo k : ℕ) :
    popcntRange v lo k = ((Finset.range k).filter fun t => v.testBit (lo + t)).card := by
  induction k generalizing lo with
  | zero => simp [popcntRange]
  | succ m ih =>
    rw [popcntRange, ih (lo + 1), range_succ_eq_insert_image, Finset.filter_insert]
    have hfilt :
        ((Finset.range m).image (· + 1)).filter (fun t => v.testBit (lo + t)) =
        ((Finset.range m).filter fun t => v.testBit (lo + 1 + t)).image (· + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hb⟩; exact ⟨a, ⟨ha, by rwa [show lo + 1 + a = lo + (a + 1) by omega]⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by rwa [show lo + (a + 1) = lo + 1 + a by omega]⟩
    have hnot : (0 : ℕ) ∉ ((Finset.range m).filter fun t => v.testBit (lo + 1 + t)).image (· + 1) := by
      simp
    have hcard : (((Finset.range m).filter fun t => v.testBit (lo + 1 + t)).image (· + 1)).card =
        ((Finset.range m).filter fun t => v.testBit (lo + 1 + t)).card :=
      Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
    rw [hfilt]
    by_cases h0 : v.testBit lo = true
    · simp only [h0, Nat.add_zero, ↓reduceIte, Finset.card_insert_of_notMem hnot, hcard]; omega
    · simp only [h0, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, hcard]; omega

lemma popcntRange_add (v lo a b : ℕ) :
    popcntRange v lo (a + b) = popcntRange v lo a + popcntRange v (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [popcntRange]
  | succ m ih =>
    have h1 : m + 1 + b = (m + b) + 1 := by omega
    rw [h1, popcntRange, ih (lo + 1), popcntRange, show lo + 1 + m = lo + (m + 1) by omega]; omega

lemma popcnt171_eq (v : ℕ) :
    popcnt171 v = ((Finset.range 171).filter fun i => v.testBit i).card := by
  unfold popcnt171 popcnt30 popcnt21
  rw [← popcntRange_add v 0 30 30, ← popcntRange_add v 0 60 30,
      ← popcntRange_add v 0 90 30, ← popcntRange_add v 0 120 30,
      ← popcntRange_add v 0 150 21, popcntRange_eq]
  simp

lemma popcnt169_eq (v : ℕ) :
    popcnt169 v = ((Finset.range 169).filter fun i => v.testBit i).card := by
  unfold popcnt169 popcnt30 popcnt19
  rw [← popcntRange_add v 0 30 30, ← popcntRange_add v 0 60 30,
      ← popcntRange_add v 0 90 30, ← popcntRange_add v 0 120 30,
      ← popcntRange_add v 0 150 19, popcntRange_eq]
  simp

lemma testBit_and_eq (a b i : ℕ) : (a &&& b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_xor_eq (a b i : ℕ) : (a ^^^ b).testBit i = xor (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

-- Exact XOR-parity linearity (mod 2): popcnt(a ^^^ b) ≡ popcnt(a) + popcnt(b) (mod 2)
lemma card_filter_xor_mod2 (n a b : ℕ) :
    ((Finset.range n).filter fun i => (a ^^^ b).testBit i).card % 2 =
    (((Finset.range n).filter fun i => a.testBit i).card +
     ((Finset.range n).filter fun i => b.testBit i).card) % 2 := by
  have h1 : ∀ S : Finset ℕ,
      (S.filter fun i => (a ^^^ b).testBit i).card % 2 =
      ((S.filter fun i => a.testBit i).card + (S.filter fun i => b.testBit i).card) % 2 := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | insert x S hx ih =>
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      have hx_ab : x ∉ S.filter fun i => (a ^^^ b).testBit i = true :=
        fun h => hx (Finset.mem_filter.mp h).1
      have hx_a : x ∉ S.filter fun i => a.testBit i = true :=
        fun h => hx (Finset.mem_filter.mp h).1
      have hx_b : x ∉ S.filter fun i => b.testBit i = true :=
        fun h => hx (Finset.mem_filter.mp h).1
      have hx_bit : (a ^^^ b).testBit x = xor (a.testBit x) (b.testBit x) := Nat.testBit_xor a b x
      cases ha : a.testBit x <;> cases hb : b.testBit x
      · rw [hx_bit, ha, hb]
        simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · rw [hx_bit, ha, hb]
        simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem hx_ab, Finset.card_insert_of_notMem hx_b]
        omega
      · rw [hx_bit, ha, hb]
        simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem hx_ab, Finset.card_insert_of_notMem hx_a]
        omega
      · rw [hx_bit, ha, hb]
        simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem hx_a, Finset.card_insert_of_notMem hx_b]
        omega
  exact h1 (Finset.range n)

lemma parity171_xor (a b : ℕ) : parity171 (a ^^^ b) = xor (parity171 a) (parity171 b) := by
  unfold parity171
  rw [popcnt171_eq, popcnt171_eq, popcnt171_eq, card_filter_xor_mod2, mod2_add_beq_one]

lemma parity169_xor (a b : ℕ) : parity169 (a ^^^ b) = xor (parity169 a) (parity169 b) := by
  unfold parity169
  rw [popcnt169_eq, popcnt169_eq, popcnt169_eq, card_filter_xor_mod2, mod2_add_beq_one]

lemma eq_of_testBit_eq_lt {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i < n, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < n
  · exact h i hi
  · have hge : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hge),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hge)]

-- XOR over a range of indices selecting entries from a List ℕ
def xorSelectRange (L : List ℕ) (v : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, k + 1 => (if v.testBit lo then L.getD lo 0 else 0) ^^^ xorSelectRange L v (lo + 1) k

def xorSelect169 (L : List ℕ) (v : ℕ) : ℕ :=
  xorSelectRange L v 0 30 ^^^ xorSelectRange L v 30 30 ^^^ xorSelectRange L v 60 30 ^^^
  xorSelectRange L v 90 30 ^^^ xorSelectRange L v 120 30 ^^^ xorSelectRange L v 150 19

def xorSelect171 (L : List ℕ) (v : ℕ) : ℕ :=
  xorSelectRange L v 0 30 ^^^ xorSelectRange L v 30 30 ^^^ xorSelectRange L v 60 30 ^^^
  xorSelectRange L v 90 30 ^^^ xorSelectRange L v 120 30 ^^^ xorSelectRange L v 150 21

def xorSelect175 (L : List ℕ) (v : ℕ) : ℕ :=
  xorSelectRange L v 0 30 ^^^ xorSelectRange L v 30 30 ^^^ xorSelectRange L v 60 30 ^^^
  xorSelectRange L v 90 30 ^^^ xorSelectRange L v 120 30 ^^^ xorSelectRange L v 150 25

lemma xorSelectRange_add (L : List ℕ) (v lo a b : ℕ) :
    xorSelectRange L v lo (a + b) = xorSelectRange L v lo a ^^^ xorSelectRange L v (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [xorSelectRange]
  | succ m ih =>
    have h1 : m + 1 + b = (m + b) + 1 := by omega
    rw [h1, xorSelectRange, ih (lo + 1), xorSelectRange, show lo + 1 + m = lo + (m + 1) by omega, Nat.xor_assoc]

lemma xorSelect169_eq (L : List ℕ) (v : ℕ) : xorSelect169 L v = xorSelectRange L v 0 169 := by
  unfold xorSelect169
  rw [← xorSelectRange_add L v 0 30 30, ← xorSelectRange_add L v 0 60 30,
      ← xorSelectRange_add L v 0 90 30, ← xorSelectRange_add L v 0 120 30,
      ← xorSelectRange_add L v 0 150 19]

lemma xorSelect171_eq (L : List ℕ) (v : ℕ) : xorSelect171 L v = xorSelectRange L v 0 171 := by
  unfold xorSelect171
  rw [← xorSelectRange_add L v 0 30 30, ← xorSelectRange_add L v 0 60 30,
      ← xorSelectRange_add L v 0 90 30, ← xorSelectRange_add L v 0 120 30,
      ← xorSelectRange_add L v 0 150 21]

lemma xorSelect175_eq (L : List ℕ) (v : ℕ) : xorSelect175 L v = xorSelectRange L v 0 175 := by
  unfold xorSelect175
  rw [← xorSelectRange_add L v 0 30 30, ← xorSelectRange_add L v 0 60 30,
      ← xorSelectRange_add L v 0 90 30, ← xorSelectRange_add L v 0 120 30,
      ← xorSelectRange_add L v 0 150 25]

lemma testBit_xorSelectRange (L : List ℕ) (v lo k i : ℕ) :
    (xorSelectRange L v lo k).testBit i =
      (((Finset.range k).filter fun t => v.testBit (lo + t) && (L.getD (lo + t) 0).testBit i).card % 2 == 1) := by
  induction k generalizing lo with
  | zero => simp [xorSelectRange]
  | succ m ih =>
    rw [xorSelectRange, testBit_xor_eq, ih (lo + 1), range_succ_eq_insert_image, Finset.filter_insert]
    have hfilt :
        ((Finset.range m).image (· + 1)).filter (fun t => v.testBit (lo + t) && (L.getD (lo + t) 0).testBit i) =
        ((Finset.range m).filter fun t => v.testBit (lo + 1 + t) && (L.getD (lo + 1 + t) 0).testBit i).image (· + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hb⟩; exact ⟨a, ⟨ha, by rwa [show lo + 1 + a = lo + (a + 1) by omega]⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by rwa [show lo + (a + 1) = lo + 1 + a by omega]⟩
    have hnot : (0 : ℕ) ∉ ((Finset.range m).filter fun t => v.testBit (lo + 1 + t) && (L.getD (lo + 1 + t) 0).testBit i).image (· + 1) := by
      simp
    have hcard : (((Finset.range m).filter fun t => v.testBit (lo + 1 + t) && (L.getD (lo + 1 + t) 0).testBit i).image (· + 1)).card =
        ((Finset.range m).filter fun t => v.testBit (lo + 1 + t) && (L.getD (lo + 1 + t) 0).testBit i).card :=
      Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
    rw [hfilt]
    cases hv : v.testBit lo <;> cases hl : (L.getD lo 0).testBit i
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_xor, hcard]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_xor, hcard]
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, hl, Bool.false_xor, hcard]
    · simp only [Bool.true_and, ↓reduceIte, hl, Finset.card_insert_of_notMem hnot, hcard, mod2_add_beq_one]
      rw [show (1 % 2 == 1) = true by rfl, Bool.xor_comm]

lemma xorSelectRange_lt (L : List ℕ) (v lo k n : ℕ)
    (h : ∀ t < k, L.getD (lo + t) 0 < 2 ^ n) : xorSelectRange L v lo k < 2 ^ n := by
  induction k generalizing lo with
  | zero => simp [xorSelectRange]
  | succ m ih =>
    rw [xorSelectRange]
    have h1 : (if v.testBit lo then L.getD lo 0 else 0) < 2 ^ n := by
      split_ifs
      · simpa using h 0 (Nat.succ_pos m)
      · exact Nat.two_pow_pos n
    have h2 : xorSelectRange L v (lo + 1) m < 2 ^ n :=
      ih (lo + 1) fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)
    exact Nat.xor_lt_two_pow h1 h2

lemma xorSelectRange_xor (L : List ℕ) (a b lo k : ℕ) :
    xorSelectRange L (a ^^^ b) lo k = xorSelectRange L a lo k ^^^ xorSelectRange L b lo k := by
  induction k generalizing lo with
  | zero => simp [xorSelectRange]
  | succ m ih =>
    rw [xorSelectRange, xorSelectRange, xorSelectRange, ih (lo + 1), testBit_xor_eq]
    cases ha : a.testBit lo <;> cases hb : b.testBit lo <;>
      apply Nat.eq_of_testBit_eq <;> intro i
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, Nat.testBit_xor, Nat.zero_testBit]
      cases (xorSelectRange L a (lo + 1) m).testBit i <;>
        cases (xorSelectRange L b (lo + 1) m).testBit i <;>
        cases (L.getD lo 0).testBit i <;> rfl
    · simp only [Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, Nat.testBit_xor, Nat.zero_testBit]
      cases (xorSelectRange L a (lo + 1) m).testBit i <;>
        cases (xorSelectRange L b (lo + 1) m).testBit i <;>
        cases (L.getD lo 0).testBit i <;> rfl
    · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.zero_xor, Nat.testBit_xor, Nat.zero_testBit]
      cases (xorSelectRange L a (lo + 1) m).testBit i <;>
        cases (xorSelectRange L b (lo + 1) m).testBit i <;>
        cases (L.getD lo 0).testBit i <;> rfl

lemma xorSelectRange_zero (L : List ℕ) (lo k : ℕ) : xorSelectRange L 0 lo k = 0 := by
  induction k generalizing lo with
  | zero => simp [xorSelectRange]
  | succ m ih => simp [xorSelectRange, ih (lo + 1)]

lemma parity_and_xorSelectRange (n : ℕ) (L : List ℕ) (v u lo k : ℕ)
    (h : ∀ t < k, ((Finset.range n).filter fun i => ((L.getD (lo + t) 0) &&& u).testBit i).card % 2 = 0) :
    ((Finset.range n).filter fun i => (xorSelectRange L v lo k &&& u).testBit i).card % 2 = 0 := by
  induction k generalizing lo with
  | zero => simp [xorSelectRange]
  | succ m ih =>
    rw [xorSelectRange, xor_and_distrib_right_nat, card_filter_xor_mod2]
    have h2 := ih (lo + 1) fun t ht => by
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)
    have h1 : ((Finset.range n).filter fun i =>
        ((if v.testBit lo then L.getD lo 0 else 0) &&& u).testBit i).card % 2 = 0 := by
      split_ifs
      · simpa using h 0 (Nat.succ_pos m)
      · simp
    omega

lemma bits_eq_range (n : ℕ) (v : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range n)
    (hiff : ∀ i < n, i ∈ S ↔ v.testBit i = true) :
    S = (Finset.range n).filter fun i => v.testBit i := by
  ext i; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hi
    have hlt : i < n := Finset.mem_range.mp (hS hi)
    exact ⟨hlt, (hiff i hlt).mp hi⟩
  · rintro ⟨hlt, hb⟩; exact (hiff i hlt).mpr hb

end Conjectures.TriangleLogSaving.Rg01Aux
