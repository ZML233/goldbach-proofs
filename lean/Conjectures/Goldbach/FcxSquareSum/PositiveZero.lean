import Conjectures.Goldbach.FcxSquareSum.PositiveColumns
import Conjectures.Goldbach.FcxSquareLarge.EndZeroFinal

/-
SPDX-License-Identifier: Apache-2.0
Zero leading coefficients are handled by a divisor argument above six times the cube of the next coefficient.
Adapted from FcxSquareLarge.EndZeroFinal and EndColumns.
-/
namespace PositiveGrid.Verify
open EndGrid (Base Witness Limit)
open EndGrid.Verify (Cover maxB maxA A_range zero_e lastZero large_part indices_min horizontal_mod safeBase safeBase_ok)
open SquareSmall (Form Reduced)
open SquareSmall.Verify (sweep sweep_ok Raw zeroZ zeroEntry)
variable {z : ℕ} {g : Form}

def zeroTest (b c i data : ℕ) : ℕ :=
  let z := zeroZ false b c i
  if decide (Nat.mul 4 z < Nat.mul 3 (Nat.pow b 4)) ||
      !(safeBase false z) then data
  else check (zeroEntry false b c i) data

def ZeroSpan (b c l u : ℕ) :=
  ∀ (z : ℕ) (g : Form), Base false z → Reduced false z g →
    g.a = 0 → g.b = b → g.c = c → 0 < b → c ≤ b →
    (l:ℤ) ≤ SquareSmall.Verify.flip false g.e → SquareSmall.Verify.flip false g.e < (u:ℤ) → Excluded z g

def ZeroPair (b c : ℕ) := ZeroSpan b c 0 (lastZero false b)
def ZeroRow (b : ℕ) := Cover (ZeroPair b) 0 (b+1)
def AllZero := Cover (ZeroRow) 1 (maxB false + 1)

def zeroScan (b c l u data : ℕ) :=
  sweep (u-l) (fun i => zeroTest b c (l+i)) data

variable {b c l m u i data : ℕ}

private lemma zero_size (hg : Reduced false z g) (ha : g.a = 0) (hb : g.b = b) :
    3*b^4 ≤ 4*z := by
  have h := hg.hA
  rw [Form.A,ha,hb] at h
  have : 3*(b:ℤ)^4 ≤ 4*z := by linarith only [h]
  exact_mod_cast this


private lemma zeroZ_eq (hg : Reduced false z g) (ha : g.a = 0) (hb : g.b = b)
    (hc : g.c = c) (he : SquareSmall.Verify.flip false g.e = (i:ℤ)) : zeroZ false b c i = z := by
  have hB : 2*g.B = g.b*g.c := by simpa [Form.good,ha] using hg.good
  have hd : g.disc = g.b^3*g.e-3*g.B^2 := by
    unfold Form.disc Form.A Form.C
    rw [ha]
    linear_combination (2*g.B+g.b*g.c)*hB
  have hv : ((b*c / 2:ℕ):ℤ) = g.B := by
    rw [Int.natCast_ediv,Nat.cast_mul,Nat.cast_ofNat,← hb,← hc,← hB]
    omega
  rw [hg.hd,hb] at hd
  change b^3*i-3*(b*c/2)^2 = z
  change g.e = i at he
  change (z:ℤ) = _ at hd
  have h : b^3*i = z+3*(b*c/2)^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [he,← show (b:ℤ)*c/2 = g.B by simpa using hv] at hd
    linarith only [hd]
  omega

theorem zeroTest_ok (hz : Base false z) (hg : Reduced false z g) (ha : g.a = 0)
    (hb : g.b = b) (hc : g.c = c) (he : SquareSmall.Verify.flip false g.e = (i:ℤ)) (_hp : 0 < b)
    (h : zeroTest b c i data ≠ 0) : Excluded z g := by
  have hm : (zeroEntry false b c i).Fits g := by
    refine ⟨ha,hb,?_,?_,hg.good⟩
    · simp [zeroEntry,hc]
    simp [zeroEntry,SquareSmall.Verify.flip] at he ⊢ ; omega

  have h₂ : ¬ 4*z < 3*b^4 := not_lt.mpr (zero_size hg ha hb)
  let Z := zeroZ false b c i
  change (if decide (4*Z < 3*b^4) || !safeBase false Z
    then data else check (zeroEntry false b c i) data) ≠ 0 at h
  have ht : Z = z := zeroZ_eq hg ha hb hc he
  simp [ht,h₂,safeBase_ok hz] at h
  exact sound h hm hz hg

theorem zeroScan_ok (data : ℕ) (h : zeroScan b c l u data = 1) : ZeroSpan b c l u := by
  intro z g hz hg ha hb hc hp _ hl hu
  have h₁ : zeroScan b c l u data ≠ 0 := h.symm ▸ one_ne_zero
  let j := (SquareSmall.Verify.flip false g.e).toNat - l
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 j (by unfold j; omega)
  exact zeroTest_ok hz hg ha hb hc (by unfold j; omega) hp hd

theorem appendZero (h₁ : ZeroSpan b c l m) (h₂ : ZeroSpan b c m u) :
    ZeroSpan b c l u := by
  intro z g hz hg ha hb hc hp hbc hl hu
  rcases lt_or_ge (SquareSmall.Verify.flip false g.e) (m:ℤ) with h|h
  · exact h₁ z g hz hg ha hb hc hp hbc hl h
  exact h₂ z g hz hg ha hb hc hp hbc h hu

lemma horizontal_height {k d : ℕ} (hlo : 6*b^3 ≤ z)
    (hb : 0 < b) (hd : z ≤ 3*b^2*d) :
    Limit false z (↑(z^k:ℕ)) (↑(d^k:ℕ)) 0 ((b:ℤ)^2) := by
  have hh : 2*b ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*b^2 by positivity)
    linarith only [hlo,hd]
  have h₁ : z ≤ d^3 := by
    calc
      z ≤ 3*b^2*d := hd
      _ ≤ d^2*d := Nat.mul_le_mul_right _ (by linarith only [Nat.pow_le_pow_left hh 2,sq_nonneg (b:ℤ),Nat.zero_le (b^2)])
      _ = d^3 := by ring
  have h₂ : 2*(b^2)^3 < z^2 := by
    calc
      _ < (6*b^3)^2 := by linarith only [show 0 < b^6 by positivity]
      _ ≤ _ := Nat.pow_le_pow_left hlo 2
  have h₃ : (z^k)^2 ≤ (d^k)^6 := by
    apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ k) 2)
    rw [← pow_mul,← pow_mul,← pow_mul,show 3*(k*2)=k*6 by omega]
  have h₄ : 2*(z^k)^2*(b^2)^3 < z^2*(d^k)^6 := by
    have hz : 0 < z := lt_of_lt_of_le (by positivity) hlo
    have hdpos : 0 < d := by omega
    rw [mul_right_comm]
    exact Nat.mul_lt_mul_of_lt_of_le h₂ h₃ (by positivity)
  unfold Limit
  rw [ite_eq_right (by decide),abs_of_nonneg (sq_nonneg (b:ℤ))]
  left
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero]
  exact_mod_cast h₄

lemma zero_tail (hz : Base false z) (hg : Reduced false z g) (ha : g.a = 0)
    (hb : g.b = b) (hp : 0 < b) (_he : b ≤ 23) (hlo : 6*b^3 ≤ z) :
    Excluded z g := by
  obtain ⟨d,hd,hc,h₁,h₃⟩ := large_part hz hg ha hb
  intro k hk _ hsol
  have hk' := indices_min hk
  have hF : g.F 1 0 = 0 := by simp [Form.F,ha]
  have hH : g.H 1 0 = (b:ℤ)^2 := by simp [Form.H,Form.A,ha,hb]
  apply PositiveGrid.ordinary (i:=1) (j:=0) (n:=↑(d^k:ℕ)) hsol
  · rw [Witness,hF,hH]
    refine ⟨isCoprime_one_left,?_,horizontal_height hlo hp h₁⟩
    have hh : 0 < (↑(z^k:ℕ):ℤ) := by have := hz.1; positivity
    rw [abs_zero]
    exact hh.ne
  rw [hF,hH]
  exact horizontal_mod hk' hd hc h₃

def fast (b : ℕ) := 6*b^3 / b^3 + b + 1

lemma short_e (h₃ : (z:ℤ) ≤ 6*g.b^3) (hg : Reduced false z g) (ha : g.a = 0)
    (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b) :
    0 ≤ SquareSmall.Verify.flip false g.e ∧ SquareSmall.Verify.flip false g.e < (fast g.b.natAbs : ℤ) := by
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
  have h₄ : 0 ≤ g.b^2*g.c^2 := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ (pow_pos hb 3)
    unfold SquareSmall.Verify.flip
    norm_num at hd ⊢; linarith only [hd,h₁,h₂,h₄,sq_nonneg (g.b^2)]
  rw [fast,Nat.cast_add,Nat.cast_add,Nat.cast_one,Int.lt_add_one_iff,
    Int.natCast_ediv,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs,abs_of_pos hb,← sub_le_iff_le_add,
    Int.le_ediv_iff_mul_le (pow_pos hb 3)]
  unfold SquareSmall.Verify.flip
  norm_num at hd ⊢; linarith only [hd,h₂,h₃,h₄,sq_nonneg (g.b^2)]

theorem finishFast (h : ZeroSpan b c 0 u) (_he : b ≤ 23) (hu : u = fast b) :
    ZeroPair b c := by
  intro z g hz hg ha hb hc hp hc' h₀ _
  by_cases ht : 6*b^3 ≤ z
  · exact zero_tail hz hg ha hb hp _he ht
  refine h _ _ hz hg ha hb hc hp hc' h₀ ?_
  have h₃ : (z:ℤ) ≤ 6*g.b^3 := by rw [hb]; exact_mod_cast (not_le.mp ht).le
  have hh := (short_e h₃ hg ha (by omega) (by omega) (by omega)).2
  rwa [hb,Int.natAbs_natCast,← hu] at hh

theorem AllZero.elim (h : AllZero) (hz : Base false z) (hg : Reduced false z g)
    (ha : g.a = 0) (hb : 0 < g.b) (hc : 0 ≤ g.c) (hbc : g.c ≤ g.b) : Excluded z g := by
  have hmax : g.b.natAbs < maxB false + 1 := by
    have hh := (A_range hz hg).2
    simp only [Form.A,ha,zero_mul,sub_zero] at hh
    by_contra! hu
    have h₁ := pow_le_pow_left₀ (show (0:ℤ) ≤ maxB false + 1 by positivity)
      (show (maxB false:ℤ)+1 ≤ g.b by omega) 2
    norm_num [maxB,maxA] at hh h₁ ; omega
  obtain ⟨hl,hu⟩ := zero_e hz hg ha hb hc hbc
  exact h g.b.natAbs (by omega) hmax g.c.natAbs (by omega) (by omega) z g hz hg ha
    (by omega) (by omega) (by omega) (by omega) hl hu

theorem clear_all (h : Complete) (h₀ : AllZero) (g : Form) : Clear g := by
  intro z hz hg
  rcases hg.reduced.hn with ⟨ha,hb,hab⟩|⟨ha,hb,hc,hbc⟩
  · exact h.elim hz hg ha hb hab
  exact h₀.elim hz hg.reduced ha hb hc hbc

end PositiveGrid.Verify
