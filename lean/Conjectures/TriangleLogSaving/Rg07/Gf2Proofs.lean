import Mathlib
import Conjectures.TriangleLogSaving.Rg07.Gf2Data

namespace Conjectures.TriangleLogSaving.Rg07Aux

def allRange (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, k + 1 => p lo && allRange p (lo + 1) k

lemma allRange_sound {p : ℕ → Bool} {lo k : ℕ} (h : allRange p lo k = true) :
    ∀ i, lo ≤ i → i < lo + k → p i = true := by
  induction k generalizing lo with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases hi : i = lo
    · subst hi; exact h.1
    · exact ih h.2 i (by omega) (by omega)

lemma all_169 (p : ℕ → Bool)
    (h0 : allRange p 0 30 = true) (h1 : allRange p 30 30 = true) (h2 : allRange p 60 30 = true)
    (h3 : allRange p 90 30 = true) (h4 : allRange p 120 30 = true) (h5 : allRange p 150 19 = true) :
    ∀ i < 169, p i = true := fun i hi => by
  by_cases c0 : i < 30
  · exact allRange_sound h0 i (by omega) (by omega)
  · by_cases c1 : i < 60
    · exact allRange_sound h1 i (by omega) (by omega)
    · by_cases c2 : i < 90
      · exact allRange_sound h2 i (by omega) (by omega)
      · by_cases c3 : i < 120
        · exact allRange_sound h3 i (by omega) (by omega)
        · by_cases c4 : i < 150
          · exact allRange_sound h4 i (by omega) (by omega)
          · exact allRange_sound h5 i (by omega) (by omega)

lemma all_168 (p : ℕ → Bool)
    (h0 : allRange p 0 30 = true) (h1 : allRange p 30 30 = true) (h2 : allRange p 60 30 = true)
    (h3 : allRange p 90 30 = true) (h4 : allRange p 120 30 = true) (h5 : allRange p 150 18 = true) :
    ∀ i < 168, p i = true := fun i hi => by
  by_cases c0 : i < 30
  · exact allRange_sound h0 i (by omega) (by omega)
  · by_cases c1 : i < 60
    · exact allRange_sound h1 i (by omega) (by omega)
    · by_cases c2 : i < 90
      · exact allRange_sound h2 i (by omega) (by omega)
      · by_cases c3 : i < 120
        · exact allRange_sound h3 i (by omega) (by omega)
        · by_cases c4 : i < 150
          · exact allRange_sound h4 i (by omega) (by omega)
          · exact allRange_sound h5 i (by omega) (by omega)

lemma all_171 (p : ℕ → Bool)
    (h0 : allRange p 0 30 = true) (h1 : allRange p 30 30 = true) (h2 : allRange p 60 30 = true)
    (h3 : allRange p 90 30 = true) (h4 : allRange p 120 30 = true) (h5 : allRange p 150 21 = true) :
    ∀ i < 171, p i = true := fun i hi => by
  by_cases c0 : i < 30
  · exact allRange_sound h0 i (by omega) (by omega)
  · by_cases c1 : i < 60
    · exact allRange_sound h1 i (by omega) (by omega)
    · by_cases c2 : i < 90
      · exact allRange_sound h2 i (by omega) (by omega)
      · by_cases c3 : i < 120
        · exact allRange_sound h3 i (by omega) (by omega)
        · by_cases c4 : i < 150
          · exact allRange_sound h4 i (by omega) (by omega)
          · exact allRange_sound h5 i (by omega) (by omega)

lemma all_175 (p : ℕ → Bool)
    (h0 : allRange p 0 30 = true) (h1 : allRange p 30 30 = true) (h2 : allRange p 60 30 = true)
    (h3 : allRange p 90 30 = true) (h4 : allRange p 120 30 = true) (h5 : allRange p 150 25 = true) :
    ∀ i < 175, p i = true := fun i hi => by
  by_cases c0 : i < 30
  · exact allRange_sound h0 i (by omega) (by omega)
  · by_cases c1 : i < 60
    · exact allRange_sound h1 i (by omega) (by omega)
    · by_cases c2 : i < 90
      · exact allRange_sound h2 i (by omega) (by omega)
      · by_cases c3 : i < 120
        · exact allRange_sound h3 i (by omega) (by omega)
        · by_cases c4 : i < 150
          · exact allRange_sound h4 i (by omega) (by omega)
          · exact allRange_sound h5 i (by omega) (by omega)

def checkMColEq (j : ℕ) : Bool :=
  let c := mCols.getD j 0
  allRange (fun i => c.testBit i == (mRows.getD i 0).testBit j) 0 30 &&
  allRange (fun i => c.testBit i == (mRows.getD i 0).testBit j) 30 30 &&
  allRange (fun i => c.testBit i == (mRows.getD i 0).testBit j) 60 30 &&
  allRange (fun i => c.testBit i == (mRows.getD i 0).testBit j) 90 30 &&
  allRange (fun i => c.testBit i == (mRows.getD i 0).testBit j) 120 30 &&
  allRange (fun i => c.testBit i == (mRows.getD i 0).testBit j) 150 21

lemma mCols_lt (j : ℕ) (hj : j < 169) : mCols.getD j 0 < 2 ^ 171 := by
  have := all_169 (fun j => mCols.getD j 0 < 2 ^ 171) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) j hj
  simpa using this

lemma rowBits_lt (i : ℕ) (hi : i < 175) : rowBits.getD i 0 < 2 ^ 171 := by
  have := all_175 (fun i => rowBits.getD i 0 < 2 ^ 171) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simpa using this

lemma base7_lt (i : ℕ) (hi : i < 175) : base7.getD i 0 < 2 ^ 169 := by
  have := all_175 (fun i => base7.getD i 0 < 2 ^ 169) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simpa using this

lemma permRow7_lt (i : ℕ) (hi : i < 175) : permRow7.getD i 0 < 2 ^ 171 := by
  have := all_175 (fun i => permRow7.getD i 0 < 2 ^ 171) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simpa using this

lemma jrVOdd_lt : jrVOdd < 2 ^ 171 := by decide
lemma jrK0_lt : jrK0 < 2 ^ 169 := by decide
lemma popcnt_K0 : popcnt169 jrK0 = 87 := by rfl
lemma popcnt_VOdd : popcnt171 jrVOdd = 91 := by rfl
lemma jrK0_bit167 : jrK0.testBit 167 = true := by rfl

def tapeBytesMask (x : ℕ) : ℕ :=
  let b0 := (jrTape >>> (8 * (6 * x))) &&& 255
  let b1 := (jrTape >>> (8 * (6 * x + 1))) &&& 255
  let b2 := (jrTape >>> (8 * (6 * x + 2))) &&& 255
  let b3 := (jrTape >>> (8 * (6 * x + 3))) &&& 255
  let b4 := (jrTape >>> (8 * (6 * x + 4))) &&& 255
  let b5 := (jrTape >>> (8 * (6 * x + 5))) &&& 255
  let f := fun b => if b == 0 then 0 else 1 <<< (b - 1)
  f b0 ||| f b1 ||| f b2 ||| f b3 ||| f b4 ||| f b5

def checkTapeBounds (x : ℕ) : Bool :=
  let b0 := (jrTape >>> (8 * (6 * x))) &&& 255
  let b1 := (jrTape >>> (8 * (6 * x + 1))) &&& 255
  let b2 := (jrTape >>> (8 * (6 * x + 2))) &&& 255
  let b3 := (jrTape >>> (8 * (6 * x + 3))) &&& 255
  let b4 := (jrTape >>> (8 * (6 * x + 4))) &&& 255
  let b5 := (jrTape >>> (8 * (6 * x + 5))) &&& 255
  (b0 ≤ 175) && (b1 ≤ 175) && (b2 ≤ 175) && (b3 ≤ 175) && (b4 ≤ 175) && (b5 ≤ 175)

lemma tape_mask_eq (x : ℕ) (hx : x < 171) :
    tapeBytesMask x = rowCols.getD x 0 ∧ checkTapeBounds x = true := by
  have h1 := all_171 (fun x => tapeBytesMask x == rowCols.getD x 0) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) x hx
  have h2 := all_171 checkTapeBounds (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) x hx
  exact ⟨by simpa using h1, h2⟩

def checkRowColEq (i : ℕ) : Bool :=
  let r := rowBits.getD i 0
  allRange (fun x => r.testBit x == (rowCols.getD x 0).testBit i) 0 30 &&
  allRange (fun x => r.testBit x == (rowCols.getD x 0).testBit i) 30 30 &&
  allRange (fun x => r.testBit x == (rowCols.getD x 0).testBit i) 60 30 &&
  allRange (fun x => r.testBit x == (rowCols.getD x 0).testBit i) 90 30 &&
  allRange (fun x => r.testBit x == (rowCols.getD x 0).testBit i) 120 30 &&
  allRange (fun x => r.testBit x == (rowCols.getD x 0).testBit i) 150 21

lemma rowBits_testBit_eq_tape (i x : ℕ) (hi : i < 175) (hx : x < 171) :
    (rowBits.getD i 0).testBit x = true ↔
      ∃ j ∈ Finset.range 6, (jrTape / 2 ^ (8 * (6 * x + j))) % 256 = i + 1 := by
  have hrc : (rowBits.getD i 0).testBit x = (rowCols.getD x 0).testBit i := by
    have hall := all_175 checkRowColEq (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
    simp only [checkRowColEq, Bool.and_eq_true] at hall
    have hbit := all_171 (fun x => (rowBits.getD i 0).testBit x == (rowCols.getD x 0).testBit i)
      hall.1.1.1.1.1 hall.1.1.1.1.2 hall.1.1.1.2 hall.1.1.2 hall.1.2 hall.2 x hx
    simpa using hbit
  rw [hrc, ← (tape_mask_eq x hx).1]
  have hbd := (tape_mask_eq x hx).2
  have hbyte : ∀ k, (jrTape >>> k) &&& 255 = (jrTape / 2 ^ k) % 256 := fun k => by
    rw [Nat.shiftRight_eq_div_pow, show (255 : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hf : ∀ b, b ≤ 175 → ((if b == 0 then 0 else 1 <<< (b - 1)).testBit i = true ↔ b = i + 1) := by
    intro b hb
    by_cases h0 : b = 0
    · subst h0; simp
    · have hne : (b == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq]
      omega
  unfold tapeBytesMask
  simp only [checkTapeBounds, Bool.and_eq_true, decide_eq_true_eq] at hbd
  simp only [Nat.testBit_or, Bool.or_eq_true]
  obtain ⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩ := hbd
  rw [hf _ hb0, hf _ hb1, hf _ hb2, hf _ hb3, hf _ hb4, hf _ hb5]
  simp only [hbyte]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, by simp, by simpa using h⟩
    · exact ⟨1, by simp, h⟩
    · exact ⟨2, by simp, h⟩
    · exact ⟨3, by simp, h⟩
    · exact ⟨4, by simp, h⟩
    · exact ⟨5, by simp, h⟩
  · rintro ⟨j, hj, h⟩
    rw [Finset.mem_range] at hj
    interval_cases j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simpa using h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

lemma mCols_eq_mRows (i j : ℕ) (hi : i < 171) (hj : j < 169) :
    (mCols.getD j 0).testBit i = (mRows.getD i 0).testBit j := by
  have hall := all_169 checkMColEq (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) j hj
  simp only [checkMColEq, Bool.and_eq_true] at hall
  have hbit := all_171 (fun i => (mCols.getD j 0).testBit i == (mRows.getD i 0).testBit j)
    hall.1.1.1.1.1 hall.1.1.1.1.2 hall.1.1.1.2 hall.1.1.2 hall.1.2 hall.2 i hi
  simpa using hbit

lemma mCols_orth_VOdd : ∀ j < 169, parity171 (mCols.getD j 0 &&& jrVOdd) = false := fun j hj => by
  have := all_169 (fun j => !parity171 (mCols.getD j 0 &&& jrVOdd)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) j hj
  simpa using this

lemma xorCols_K0 : xorSelect169 mCols jrK0 = 0 := by rfl

lemma mr_piv_ok (k : ℕ) (hk : k < 168) : xorSelect171 mRows (mrPivM.getD k 0) = mrPivV.getD k 0 := by
  have := all_168 (fun k => xorSelect171 mRows (mrPivM.getD k 0) == mrPivV.getD k 0) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) k hk
  simpa using this

def mrcolAt (k : ℕ) : ℕ := if k < 167 then k else 168

lemma mr_piv_v_bits (k : ℕ) (hk : k < 168) :
    ∀ t < 168, (mrPivV.getD k 0).testBit (mrcolAt t) = (k == t) := by
  have := all_168 (fun k =>
    let v := mrPivV.getD k 0
    allRange (fun t => v.testBit (mrcolAt t) == (k == t)) 0 30 &&
    allRange (fun t => v.testBit (mrcolAt t) == (k == t)) 30 30 &&
    allRange (fun t => v.testBit (mrcolAt t) == (k == t)) 60 30 &&
    allRange (fun t => v.testBit (mrcolAt t) == (k == t)) 90 30 &&
    allRange (fun t => v.testBit (mrcolAt t) == (k == t)) 120 30 &&
    allRange (fun t => v.testBit (mrcolAt t) == (k == t)) 150 18)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) k hk
  simp only [Bool.and_eq_true] at this
  intro t ht
  have hb := all_168 (fun t => (mrPivV.getD k 0).testBit (mrcolAt t) == (k == t))
    this.1.1.1.1.1 this.1.1.1.1.2 this.1.1.1.2 this.1.1.2 this.1.2 this.2 t ht
  simpa using hb

-- perm7 / inv7 bijection checks
lemma perm7_lt (x : ℕ) (hx : x < 171) : perm7.getD x 0 < 171 := by
  have := all_171 (fun x => perm7.getD x 0 < 171) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) x hx
  simpa using this

lemma inv7_lt (y : ℕ) (hy : y < 171) : inv7.getD y 0 < 171 := by
  have := all_171 (fun y => inv7.getD y 0 < 171) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) y hy
  simpa using this

lemma inv7_perm7 (x : ℕ) (hx : x < 171) : inv7.getD (perm7.getD x 0) 0 = x := by
  have := all_171 (fun x => inv7.getD (perm7.getD x 0) 0 == x) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) x hx
  simpa using this

lemma perm7_inv7 (y : ℕ) (hy : y < 171) : perm7.getD (inv7.getD y 0) 0 = y := by
  have := all_171 (fun y => perm7.getD (inv7.getD y 0) 0 == y) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) y hy
  simpa using this

-- permRow7 matches permuted rowBits
def checkPermRow (i : ℕ) : Bool :=
  let pr := permRow7.getD i 0
  let r := rowBits.getD i 0
  allRange (fun y => pr.testBit y == r.testBit (inv7.getD y 0)) 0 30 &&
  allRange (fun y => pr.testBit y == r.testBit (inv7.getD y 0)) 30 30 &&
  allRange (fun y => pr.testBit y == r.testBit (inv7.getD y 0)) 60 30 &&
  allRange (fun y => pr.testBit y == r.testBit (inv7.getD y 0)) 90 30 &&
  allRange (fun y => pr.testBit y == r.testBit (inv7.getD y 0)) 120 30 &&
  allRange (fun y => pr.testBit y == r.testBit (inv7.getD y 0)) 150 21

lemma permRow7_bit (i y : ℕ) (hi : i < 175) (hy : y < 171) :
    (permRow7.getD i 0).testBit y = (rowBits.getD i 0).testBit (inv7.getD y 0) := by
  have hall := all_175 checkPermRow (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simp only [checkPermRow, Bool.and_eq_true] at hall
  have hbit := all_171 (fun y => (permRow7.getD i 0).testBit y == (rowBits.getD i 0).testBit (inv7.getD y 0))
    hall.1.1.1.1.1 hall.1.1.1.1.2 hall.1.1.1.2 hall.1.1.2 hall.1.2 hall.2 y hy
  simpa using hbit

-- base7 realizes permRow7 (or its complement)
lemma base7_match (i : ℕ) (hi : i < 175) :
    xorSelect169 mCols (base7.getD i 0) = permRow7.getD i 0 ∨
    xorSelect169 mCols (base7.getD i 0) = permRow7.getD i 0 ^^^ ones171 := by
  have := all_175 (fun i =>
    let w := xorSelect169 mCols (base7.getD i 0)
    (w == permRow7.getD i 0) || (w == (permRow7.getD i 0 ^^^ ones171)))
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simpa using this

-- Precomputed popcounts of base7[i] and base7[i] ^^^ jrK0
lemma pop0_ok (i : ℕ) (hi : i < 175) : popcnt169 (base7.getD i 0) = pop0List.getD i 0 := by
  have := all_175 (fun i => popcnt169 (base7.getD i 0) == pop0List.getD i 0)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simpa using this

lemma pop1_ok (i : ℕ) (hi : i < 175) : popcnt169 (base7.getD i 0 ^^^ jrK0) = pop1List.getD i 0 := by
  have := all_175 (fun i => popcnt169 (base7.getD i 0 ^^^ jrK0) == pop1List.getD i 0)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) i hi
  simpa using this

def lenAt (j i : ℕ) : ℕ :=
  if (base7.getD i 0).testBit j then pop1List.getD i 0 else pop0List.getD i 0

def sumRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, k + 1 => f lo + sumRange f (lo + 1) k

def sum175 (f : ℕ → ℕ) : ℕ :=
  sumRange f 0 30 + sumRange f 30 30 + sumRange f 60 30 + sumRange f 90 30 + sumRange f 120 30 + sumRange f 150 25

lemma sumRange_eq (f : ℕ → ℕ) (lo k : ℕ) :
    sumRange f lo k = ∑ t ∈ Finset.range k, f (lo + t) := by
  induction k generalizing lo with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange, ih (lo + 1)]
    have hr : Finset.range (m + 1) = insert 0 ((Finset.range m).image (· + 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ht; cases t with | zero => left; rfl | succ s => right; exact ⟨s, by omega, rfl⟩
      · rintro (rfl | ⟨s, hs, rfl⟩) <;> omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp only [Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show lo + 1 + t = lo + (t + 1) by omega]

lemma sumRange_add (f : ℕ → ℕ) (lo a b : ℕ) :
    sumRange f lo (a + b) = sumRange f lo a + sumRange f (lo + a) b := by
  induction a generalizing lo with
  | zero => simp [sumRange]
  | succ m ih =>
    have h1 : m + 1 + b = (m + b) + 1 := by omega
    rw [h1, sumRange, ih (lo + 1), sumRange, show lo + 1 + m = lo + (m + 1) by omega]; omega

lemma sum175_eq (f : ℕ → ℕ) : sum175 f = ∑ i ∈ Finset.range 175, f i := by
  unfold sum175
  rw [← sumRange_add f 0 30 30, ← sumRange_add f 0 60 30, ← sumRange_add f 0 90 30,
      ← sumRange_add f 0 120 30, ← sumRange_add f 0 150 25, sumRange_eq]
  simp

def checkColBudget (j : ℕ) : Bool :=
  !(jrK0.testBit j) ||
  (allRange (fun i => lenAt j i ≤ 94) 0 30 &&
   allRange (fun i => lenAt j i ≤ 94) 30 30 &&
   allRange (fun i => lenAt j i ≤ 94) 60 30 &&
   allRange (fun i => lenAt j i ≤ 94) 90 30 &&
   allRange (fun i => lenAt j i ≤ 94) 120 30 &&
   allRange (fun i => lenAt j i ≤ 94) 150 25 &&
   (sum175 (lenAt j) ≤ 13942))

lemma col_budget_ok (j : ℕ) (hj : j < 169) (hK : jrK0.testBit j = true) :
    (∀ i < 175, lenAt j i ≤ 94) ∧ sum175 (lenAt j) ≤ 13942 := by
  have hall := all_169 checkColBudget (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) j hj
  simp only [checkColBudget, hK, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
  refine ⟨fun i hi => ?_, hall.2⟩
  have hle := all_175 (fun i => lenAt j i ≤ 94)
    hall.1.1.1.1.1.1 hall.1.1.1.1.1.2 hall.1.1.1.1.2 hall.1.1.1.2 hall.1.1.2 hall.1.2 i hi
  simpa using hle

-- Row uniqueness modulo complement
def normOrder : List ℕ := [
  32, 33, 40, 34, 41, 28, 29, 44, 45, 42, 35, 30, 43, 31, 46, 38, 48, 36, 39, 47, 37, 49, 52, 53, 64,
  65, 50, 56, 68, 69, 54, 51, 55, 60, 62, 72, 63, 57, 58, 59, 73, 61, 78, 104, 79, 84, 105, 66, 86, 67,
  106, 107, 85, 70, 87, 71, 94, 96, 74, 97, 95, 75, 98, 124, 99, 76, 134, 165, 77, 147, 80, 132, 81, 146, 130,
  113, 82, 145, 16, 83, 118, 149, 88, 161, 89, 11, 162, 133, 90, 127, 156, 117, 158, 129, 91, 92, 131, 10, 159, 155,
  120, 126, 93, 163, 138, 150, 119, 5, 100, 1, 160, 22, 110, 140, 169, 125, 8, 101, 144, 171, 112, 148, 17, 154, 152,
  164, 23, 166, 111, 172, 116, 142, 153, 114, 151, 19, 18, 3, 141, 157, 20, 109, 2, 115, 137, 4, 173, 26, 122, 167,
  24, 102, 14, 143, 170, 15, 128, 9, 108, 0, 135, 168, 25, 121, 139, 103, 21, 13, 6, 12, 27, 174, 136, 7, 123
]

def normRow (i : ℕ) : ℕ :=
  let r := rowBits.getD i 0
  let c := r ^^^ ones171
  if r < c then r else c

lemma normOrder_len : normOrder.length = 175 := by rfl

lemma normOrder_strict : ∀ k < 174, normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0) := fun k hk => by
  have hck : allRange (fun k => normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0)) 0 30 = true ∧
      allRange (fun k => normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0)) 30 30 = true ∧
      allRange (fun k => normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0)) 60 30 = true ∧
      allRange (fun k => normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0)) 90 30 = true ∧
      allRange (fun k => normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0)) 120 30 = true ∧
      allRange (fun k => normRow (normOrder.getD k 0) < normRow (normOrder.getD (k + 1) 0)) 150 24 = true :=
    ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  by_cases c0 : k < 30
  · simpa using allRange_sound hck.1 k (by omega) (by omega)
  · by_cases c1 : k < 60
    · simpa using allRange_sound hck.2.1 k (by omega) (by omega)
    · by_cases c2 : k < 90
      · simpa using allRange_sound hck.2.2.1 k (by omega) (by omega)
      · by_cases c3 : k < 120
        · simpa using allRange_sound hck.2.2.2.1 k (by omega) (by omega)
        · by_cases c4 : k < 150
          · simpa using allRange_sound hck.2.2.2.2.1 k (by omega) (by omega)
          · simpa using allRange_sound hck.2.2.2.2.2 k (by omega) (by omega)

lemma row_unique_mod_comp (i j : ℕ) (hi : i < 175) (hj : j < 175) (hne : i ≠ j) :
    rowBits.getD i 0 ≠ rowBits.getD j 0 ∧ rowBits.getD i 0 ≠ (rowBits.getD j 0) ^^^ ones171 := by
  have hnorm_in : ∀ t < 175, t ∈ normOrder := fun t ht => by
    have := all_175 (fun t => normOrder.contains t) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) t ht
    simpa using this
  have hmono : ∀ a b, a < b → b < 175 → normRow (normOrder.getD a 0) < normRow (normOrder.getD b 0) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      by_cases ha : a = m
      · subst ha; exact normOrder_strict a (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (normOrder_strict m (by omega))
  have hnorm_ne : normRow i ≠ normRow j := by
    obtain ⟨ai, hai, hgi⟩ := List.mem_iff_getElem.mp (hnorm_in i hi)
    obtain ⟨aj, haj, hgj⟩ := List.mem_iff_getElem.mp (hnorm_in j hj)
    have hgi' : normOrder.getD ai 0 = i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hai, Option.getD_some]; exact hgi
    have hgj' : normOrder.getD aj 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haj, Option.getD_some]; exact hgj
    have hlen : normOrder.length = 175 := normOrder_len
    by_cases hlt : ai < aj
    · exact ne_of_lt (by rw [← hgi', ← hgj']; exact hmono ai aj hlt (by omega))
    · have hgt : aj < ai := by
        by_contra he
        have heq : ai = aj := by omega
        exact hne (by rw [← hgi', ← hgj', heq])
      exact ne_of_gt (by rw [← hgi', ← hgj']; exact hmono aj ai hgt (by omega))
  constructor
  · intro heq; exact hnorm_ne (by unfold normRow; rw [heq])
  · intro heq
    apply hnorm_ne
    have hcc : ((rowBits.getD j 0) ^^^ ones171) ^^^ ones171 = rowBits.getD j 0 := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp only [normRow, heq, hcc]
    split_ifs <;> omega

end Conjectures.TriangleLogSaving.Rg07Aux
