import Conjectures.Goldbach.FctBalanced.GridLedger

/-
SPDX-License-Identifier: Apache-2.0
Enumeration of the remaining coefficients by intervals.
Adapted from FcxSquareSmall.Strips under Apache-2.0.
-/

namespace HighGrid.Verify
open SquareSmall (Form Reduced)
open SquareSmall.Verify (sweep sweep_ok least flip offset key ends ends_ok rawEntry entry_fit Raw )

def lo (neg : Bool) (a A : ℤ) : ℤ :=
  4*(A^3+(if neg then -((cap neg):ℤ) else least neg a A)*a^2)

def hi (neg : Bool) (a A : ℤ) : ℤ :=
  4*(A^3+(if neg then -(least neg a A) else ((cap neg):ℤ))*a^2)

variable {neg rev : Bool} {z : ℕ} {g : Form} {a b c e B : ℤ} {n data : ℕ}

lemma lower (hz : Base neg z) (hg : Reduced neg z g) : least neg g.a g.A ≤ (z:ℤ) := by
  have h₀ := hz.1
  have h₁ := hg.hA
  have h₂ := hg.ha
  unfold least
  split at h₂ <;> simp only [*,ite_true] <;> omega

lemma band (hz : Base neg z) (hg : Reduced neg z g) :
    lo neg g.a g.A ≤ (2*g.J)^2 ∧ (2*g.J)^2 ≤ hi neg g.a g.A := by
  have he := Form.square hg.good
  rw [hg.hd] at he
  have hb := mul_le_mul_of_nonneg_right (lower hz hg) (sq_nonneg g.a)
  have hc := mul_le_mul_of_nonneg_right
    (show (z:ℤ) ≤ cap neg by exact_mod_cast hz.le) (sq_nonneg g.a)
  unfold lo hi
  split_ifs at he ⊢ <;> constructor <;> linarith only [hb,hc,he]

def strip (neg : Bool) (a b c : ℤ) (rev : Bool) (data : ℕ) : ℕ :=
  let A := b^2-a*c
  let q := SquareSmall.Verify.flip rev (offset a b A)
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 16384
  if ends (a^2) q (lo neg a A) (hi neg a A) s n then
    sweep n (fun i => check neg (rawEntry a b c rev s i)) (data / 2147483648)
  else 0

lemma strip_ok (hs : strip neg g.a g.b g.c rev data ≠ 0)
    (h₀ : 0 ≤ SquareSmall.Verify.flip rev (2*g.J)) (hz : Base neg z) (hg : Reduced neg z g) :
    Excluded neg z g := by
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 16384
  let q := SquareSmall.Verify.flip rev (offset g.a g.b g.A)
  let f : ℕ → ℕ → ℕ := fun i => check neg (rawEntry g.a g.b g.c rev s i)
  change (if ends (g.a^2) q (lo neg g.a g.A) (hi neg g.a g.A) s n then
    sweep n f (data / 2147483648) else 0) ≠ 0 at hs
  split at hs
  · rename_i he
    have hj : q + g.a^2*SquareSmall.Verify.flip rev g.e = SquareSmall.Verify.flip rev (2*g.J) := by
      rw [key hg.good]
      unfold q SquareSmall.Verify.flip
      split <;> ring
    have hb := band hz hg
    have h₂ : (q+g.a^2*SquareSmall.Verify.flip rev g.e)^2 = (2*g.J)^2 := by
      rw [hj]; unfold SquareSmall.Verify.flip; split <;> simp
    obtain ⟨hL,hU⟩ := ends_ok (sq_nonneg _) he (hj.symm ▸ h₀)
      (by rw [h₂]; exact hb.1) (by rw [h₂]; exact hb.2)
    let i := (SquareSmall.Verify.flip rev g.e - s).toNat
    obtain ⟨t,ht⟩ := (sweep_ok hs).2 i (by unfold i; omega)
    have hi : SquareSmall.Verify.flip rev (s+i) = g.e := by
      have : s+(i:ℤ) = SquareSmall.Verify.flip rev g.e := by unfold i; omega
      rw [this]
      unfold SquareSmall.Verify.flip
      split <;> simp
    unfold f at ht
    exact sound ht (entry_fit hg s i hi) hz hg
  contradiction

def row (neg : Bool) (a b c : ℤ) (data : ℕ) : ℕ :=
  let d := strip neg a b c false data
  if d == 0 then 0 else strip neg a b c true d

lemma row_ok (hs : row neg g.a g.b g.c data ≠ 0) : Clear neg g := by
  simp only [row] at hs
  split at hs
  · contradiction
  rename_i h
  intro z hz hg
  rcases le_total 0 (2*g.J) with hj|hj
  · exact strip_ok (rev:=false) (data:=data) (by simpa using h) hj hz hg
  exact strip_ok hs (by simp [SquareSmall.Verify.flip]; omega) hz hg

end HighGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
Enumeration of the remaining coefficients by intervals.
Adapted from FcxSquareSmall.Columns under Apache-2.0.
-/

namespace HighGrid.Verify
open SquareSmall (Form Reduced)
open SquareSmall.Verify (sweep sweep_ok least flip offset key ends ends_ok rawEntry entry_fit Raw )

def maxA (neg : Bool) : ℤ := if neg then 139 else 139
def maxLead (neg : Bool) : ℕ := if neg then 13 else 47

def lowerC (neg : Bool) (a b : ℕ) : ℤ :=
  -((maxA neg - (b:ℤ)^2) / (a:ℤ))

def upperC (neg : Bool) (a b : ℕ) : ℤ :=
  ((b:ℤ)^2 - if neg then 1 else -(maxA neg)) / (a:ℤ) + 1

def Chunk (neg : Bool) (a b : ℕ) (l u : ℤ) : Prop :=
  ∀ g : Form, g.a = a → g.b = b → l ≤ g.c → g.c < u → Clear neg g

def Column (neg : Bool) (a b : ℕ) := Chunk neg a b (lowerC neg a b) (upperC neg a b)

def Cover (P : ℕ → Prop) (l u : ℕ) : Prop := ∀ i, l ≤ i → i < u → P i

def Level (neg : Bool) (a : ℕ) := Cover (Column neg a) 0 (a/2+1)
def Complete (neg : Bool) := Cover (Level neg) 1 (maxLead neg + 1)

def scan (neg : Bool) (a b : ℕ) (l u : ℤ) (data : ℕ) : ℕ :=
  sweep (u-l).toNat (fun i => row neg a b (l+i)) data

variable {neg : Bool} {a b data i j k : ℕ} {l m u : ℤ} {P : ℕ → Prop}

theorem scan_ok (data : ℕ) (h : scan neg a b l u data = 1) : Chunk neg a b l u := by
  intro g ha hb hl hu
  have h₁ : scan neg a b l u data ≠ 0 := h.symm ▸ one_ne_zero
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 (g.c-l).toNat (by omega)
  apply row_ok (data:=d)
  rw [ha,hb,show l+((g.c-l).toNat:ℤ) = g.c by omega] at *; assumption

theorem join (h : Chunk neg a b l m) (h' : Chunk neg a b m u) : Chunk neg a b l u := by
  intro g ha hb hl hu
  rcases lt_or_ge g.c m with hx|hx
  · exact h _ ha hb hl hx
  exact h' _ ha hb hx hu

theorem start {v w : ℤ} (h : Chunk neg a b v w)
    (hl : v = lowerC neg a b) (hu : w = upperC neg a b) : Column neg a b := by
  rwa [hl,hu] at h

theorem first (h : P i) : Cover P i (i+1) := by
  intro j hj hj'
  rwa [show j=i by omega]

theorem together (h : Cover P i j) (h' : Cover P j k) : Cover P i k := by
  intro x hx hy
  rcases lt_or_ge x j with h₁|h₁
  · exact h _ hx h₁
  exact h' _ h₁ hy

lemma abs_le_of_scaled_sq {x m : ℤ} (h : 3*x^2 < 3*(m+1)^2) (hm : 0 ≤ m) :
    -m ≤ x ∧ x ≤ m := by
  constructor
  · by_contra! h₀
    have := pow_le_pow_left₀ (by omega : 0 ≤ m+1) (show m+1 ≤ -x by omega) 2
    nlinarith
  by_contra! h₀
  have := pow_le_pow_left₀ (by omega : 0 ≤ m+1) (show m+1 ≤ x by omega) 2
  nlinarith

variable {z : ℕ} {g : Form}

lemma A_range (hz : Base neg z) (hg : Reduced neg z g) :
    (if neg then 1 else -(maxA neg)) ≤ g.A ∧ g.A ≤ maxA neg := by
  have h : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₁ := hg.hA
  have h₂ : 3*g.A^2 < 3*(maxA neg+1)^2 := by
    have hm : 4*((cap neg):ℤ) < 3*(maxA neg+1)^2 := by cases neg <;> decide
    omega
  obtain ⟨ha,hb⟩ := abs_le_of_scaled_sq h₂ (by cases neg <;> decide)
  refine ⟨?_,hb⟩
  split
  · have hx := hg.ha
    split at hx <;> grind
  exact ha

lemma a_range (hz : Base neg z) (hg : Reduced neg z g) :
    g.a ≤ (maxLead neg:ℤ) := by
  have h : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₁ := (A_range hz hg).2
  have h₂ := hg.ha
  cases neg
  · by_contra! h₀
    have h₃ : 48 ≤ g.a := by norm_num [maxLead] at h₀; omega
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 48) h₃ 4
    norm_num [cap] at h h₂
    omega
  by_contra! h₀
  have h₃ : 14 ≤ g.a := by norm_num [maxLead] at h₀; omega
  have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 14) h₃ 2
  norm_num [maxA] at h₁ h₂
  omega

theorem Complete.elim (h : Complete neg) (hz : Base neg z) (hg : Reduced neg z g)
    (ha : 0 < g.a) (hb : 0 ≤ g.b) (hab : 2*g.b ≤ g.a) : Excluded neg z g := by
  have h₁ := a_range hz hg
  have h₂ := A_range hz hg
  unfold Form.A at h₂
  have hv := h g.a.toNat (by omega) (by omega) g.b.toNat (by omega) (by omega)
  refine hv g (by omega) (by omega) ?_ ?_ z hz hg
  · rw [lowerC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,neg_le,
      Int.le_ediv_iff_mul_le ha]
    linarith only [h₂.2]
  rw [upperC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,Int.lt_add_one_iff,
    Int.le_ediv_iff_mul_le ha]
  linarith only [h₂.1]

end HighGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
The leading coefficient zero. Adapted from FcxSquareSmall.Split
and FcxSquareSmall.ZeroColumn under Apache-2.0.
-/
namespace HighGrid.Verify
open SquareSmall (Form Reduced)
open SquareSmall.Verify (sweep sweep_ok Raw zeroZ zeroEntry)

def lastZero (neg : Bool) (b : ℕ) := cap neg / b^3 + b + 1

variable {neg : Bool} {z : ℕ} {g : Form}

lemma zero_e (hz : Base neg z) (hg : Reduced neg z g) (ha : g.a = 0)
    (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b) :
    0 ≤ SquareSmall.Verify.flip neg g.e ∧ SquareSmall.Verify.flip neg g.e < (lastZero neg g.b.natAbs : ℤ) := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : 4*g.disc = 4*g.b^3*g.e - 3*g.b^2*g.c^2 := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  rw [hg.hd] at hd
  have h₁ : 3*g.b^4 ≤ 4*(z:ℤ) := by
    have h := hg.hA
    simp [Form.A,ha] at h
    linarith only [h]
  have h₂ : g.b^2*g.c^2 ≤ g.b^4 := by
    rw [show g.b^4=g.b^2*g.b^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hbc 2) (sq_nonneg _)
  have h₃ : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₄ : 0 ≤ g.b^2*g.c^2 := by positivity
  have hz' := hz.1
  constructor
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hb 3)
    unfold SquareSmall.Verify.flip
    split_ifs at hd ⊢ <;> linarith only [hd,h₁,h₂,h₄,sq_nonneg (g.b^2)]
  rw [lastZero,Nat.cast_add,Nat.cast_add,Nat.cast_one,Int.lt_add_one_iff,
    Int.natCast_ediv,Nat.cast_pow,Int.natCast_natAbs,abs_of_pos hb,← sub_le_iff_le_add,
    Int.le_ediv_iff_mul_le (pow_pos hb 3)]
  unfold SquareSmall.Verify.flip
  split_ifs at hd ⊢ <;> linarith only [hd,h₂,h₃,h₄,sq_nonneg (g.b^2)]

def zeroTest (neg : Bool) (b c i data : ℕ) : ℕ :=
  let z := zeroZ neg b c i
  if decide (Nat.mul 4 z < Nat.mul 3 (Nat.pow b 4)) ||
      !(safeBase neg z) then data
  else check neg (zeroEntry neg b c i) data

def maxB (neg : Bool) : ℕ := if neg then 11 else 11

def ZeroSpan (neg : Bool) (b c l u : ℕ) :=
  ∀ (z : ℕ) (g : Form), Base neg z → Reduced neg z g →
    g.a = 0 → g.b = b → g.c = c → 0 < b → c ≤ b →
    (l:ℤ) ≤ SquareSmall.Verify.flip neg g.e → SquareSmall.Verify.flip neg g.e < (u:ℤ) → Excluded neg z g

def ZeroPair (neg : Bool) (b c : ℕ) := ZeroSpan neg b c 0 (lastZero neg b)
def ZeroRow (neg : Bool) (b : ℕ) := Cover (ZeroPair neg b) 0 (b+1)
def AllZero (neg : Bool) := Cover (ZeroRow neg) 1 (maxB neg + 1)

def zeroScan (neg : Bool) (b c l u data : ℕ) :=
  sweep (u-l) (fun i => zeroTest neg b c (l+i)) data

variable {b c l m u i data : ℕ}

private lemma zero_size (hg : Reduced neg z g) (ha : g.a = 0) (hb : g.b = b) :
    3*b^4 ≤ 4*z := by
  have h := hg.hA
  rw [Form.A,ha,hb] at h
  have : 3*(b:ℤ)^4 ≤ 4*z := by linarith only [h]
  exact_mod_cast this


private lemma zeroZ_eq (hg : Reduced neg z g) (ha : g.a = 0) (hb : g.b = b)
    (hc : g.c = c) (he : SquareSmall.Verify.flip neg g.e = (i:ℤ)) : zeroZ neg b c i = z := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : g.disc = g.b^3*g.e-3*g.B^2 := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  have hv : ((b*c / 2:ℕ):ℤ) = g.B := by
    rw [Int.natCast_ediv,Nat.cast_mul,Nat.cast_ofNat,← hb,← hc,← hB]
    omega
  rw [hg.hd,hb] at hd
  cases neg
  · change b^3*i-3*(b*c/2)^2 = z
    change g.e = i at he
    change (z:ℤ) = _ at hd
    have h : b^3*i = z+3*(b*c/2)^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [he,← show (b:ℤ)*c/2 = g.B by simpa using hv] at hd
      linarith only [hd]
    omega
  change b^3*i+3*(b*c/2)^2 = z
  change -g.e = i at he
  change -(z:ℤ) = _ at hd
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,hv,← he,Nat.cast_ofNat]
  linarith only [hd]

theorem zeroTest_ok (hz : Base neg z) (hg : Reduced neg z g) (ha : g.a = 0)
    (hb : g.b = b) (hc : g.c = c) (he : SquareSmall.Verify.flip neg g.e = (i:ℤ)) (_hp : 0 < b)
    (h : zeroTest neg b c i data ≠ 0) : Excluded neg z g := by
  have hm : (zeroEntry neg b c i).Fits g := by
    refine ⟨ha,hb,?_,?_,hg.good⟩
    · simp [zeroEntry,hc]
    cases neg <;> simp [zeroEntry,SquareSmall.Verify.flip] at he ⊢ <;> omega

  have h₂ : ¬ 4*z < 3*b^4 := not_lt.mpr (zero_size hg ha hb)
  let Z := zeroZ neg b c i
  change (if decide (4*Z < 3*b^4) || !safeBase neg Z
    then data else check neg (zeroEntry neg b c i) data) ≠ 0 at h
  have ht : Z = z := zeroZ_eq hg ha hb hc he
  simp [ht,h₂,safeBase_ok hz] at h
  exact sound h hm hz hg

theorem zeroScan_ok (data : ℕ) (h : zeroScan neg b c l u data = 1) : ZeroSpan neg b c l u := by
  intro z g hz hg ha hb hc hp _ hl hu
  have h₁ : zeroScan neg b c l u data ≠ 0 := h.symm ▸ one_ne_zero
  let j := (SquareSmall.Verify.flip neg g.e).toNat - l
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 j (by unfold j; omega)
  exact zeroTest_ok hz hg ha hb hc (by unfold j; omega) hp hd

theorem appendZero (h₁ : ZeroSpan neg b c l m) (h₂ : ZeroSpan neg b c m u) :
    ZeroSpan neg b c l u := by
  intro z g hz hg ha hb hc hp hbc hl hu
  rcases lt_or_ge (SquareSmall.Verify.flip neg g.e) (m:ℤ) with h|h
  · exact h₁ z g hz hg ha hb hc hp hbc hl h
  exact h₂ z g hz hg ha hb hc hp hbc h hu

theorem finishZero (h : ZeroSpan neg b c 0 u) (hu : u = lastZero neg b) : ZeroPair neg b c := by
  rwa [hu] at h

theorem AllZero.elim (h : AllZero neg) (hz : Base neg z) (hg : Reduced neg z g)
    (ha : g.a = 0) (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b) : Excluded neg z g := by
  have hmax : g.b.natAbs < maxB neg + 1 := by
    have hh := (A_range hz hg).2
    simp only [Form.A,ha,zero_mul,sub_zero] at hh
    by_contra! hu
    have h₁ := pow_le_pow_left₀ (show (0:ℤ) ≤ maxB neg + 1 by positivity)
      (show (maxB neg:ℤ)+1 ≤ g.b by omega) 2
    cases neg <;> norm_num [maxB,maxA] at hh h₁ <;> omega
  obtain ⟨hl,hu⟩ := zero_e hz hg ha hb hc hbc
  exact h g.b.natAbs (by omega) hmax g.c.natAbs (by omega) (by omega) z g hz hg ha
    (by omega) (by omega) (by omega) (by omega) hl hu

theorem clear_all (h : Complete neg) (h₀ : AllZero neg) (g : Form) : Clear neg g := by
  intro z hz hg
  rcases hg.hn with ⟨ha,hb,hab⟩|⟨ha,hb,hc,hbc⟩
  · exact h.elim hz hg ha hb hab
  exact h₀.elim hz hg ha hb hc hbc

end HighGrid.Verify
