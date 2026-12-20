import Mathlib
import Conjectures.Oeis.A240088.Smoothing
import Conjectures.Goldbach.ExplicitPsiSubTheta

-- SPDX-License-Identifier: Apache-2.0

/-! A primitive Dirichlet character for the discriminant −8N. -/

noncomputable section
namespace Polygonal345.PrimeSum

def symbol (N b : ℕ) : ℤ := if Odd b then jacobiSym (-2 * (N:ℤ)) b else 0

lemma symbol_mul (N a b : ℕ) : symbol N (a*b) = symbol N a * symbol N b := by
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · simp only [symbol, Nat.odd_mul,ha,hb, and_self, ↓reduceIte]
      exact jacobiSym.mul_right' _ (by have := Nat.odd_iff.mp ha; omega) (by have := Nat.odd_iff.mp hb; omega)
    · simp [symbol,Nat.odd_mul,hb]
  · simp [symbol,Nat.odd_mul,ha]

lemma modulus (N : ℕ) : 4 * (-2 * (N:ℤ)).natAbs = 8*N := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  change 4*(2*N)=_
  omega

lemma symbol_mod (N b : ℕ) : symbol N (b % (8*N)) = symbol N b := by
  have he : Odd (b % (8*N)) ↔ Odd b := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd b (show 2 ∣ 8*N by omega)]
  unfold symbol
  simp only [he]
  split
  · rename_i ho
    simpa only [modulus] using (jacobiSym.mod_right (-2 * (N:ℤ)) ho).symm
  · rfl

lemma unit_symbol (N b : ℕ) (h : symbol N b ≠ 0) : b.Coprime (8*N) := by
  unfold symbol at h
  split at h
  · rename_i ho
    have ht := (jacobiSym.eq_zero_iff (a := -2 * (N : ℤ)) (b := b)).not.mp h
    have hc : (-2 * (N : ℤ)).gcd b = 1 := by
      exact by_contra fun hn => ht ⟨by have := Nat.odd_iff.mp ho; omega,hn⟩
    rw [Int.gcd_eq_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hc
    have hd : (2*N).Coprime b := hc
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_two_right.mpr ho).pow_right 3,(Nat.coprime_mul_iff_left.mp hd).2.symm⟩
  · contradiction

def character (N : ℕ) [NeZero N] : DirichletCharacter ℂ (8*N) where
  toFun a := symbol N a.val
  map_one' := by
    have : Fact (1 < 8*N) := ⟨by have := NeZero.pos N; omega⟩
    change ((symbol N (1 : ZMod (8*N)).val : ℤ) : ℂ) = 1
    rw [ZMod.val_one]
    simp [symbol, jacobiSym.one_right]
  map_mul' a b := by
    change ((symbol N (a*b).val : ℤ) : ℂ) = symbol N a.val * (symbol N b.val : ℂ)
    rw [ZMod.val_mul,symbol_mod,symbol_mul,Int.cast_mul]
  map_nonunit' a h := by
    change ((symbol N a.val : ℤ) : ℂ) = 0
    suffices symbol N a.val = 0 by rw [this,Int.cast_zero]
    by_contra hn
    have hu := (ZMod.isUnit_iff_coprime a.val (8*N)).mpr (unit_symbol N a.val hn)
    rw [ZMod.natCast_zmod_val] at hu
    exact h hu

lemma character_nat (N : ℕ) [NeZero N] (b : ℕ) :
    character N (b : ZMod (8*N)) = (symbol N b : ℂ) := by
  change ((symbol N (b : ZMod (8*N)).val : ℤ) : ℂ) = _
  rw [ZMod.val_natCast,symbol_mod]

lemma symbol_test (N : ℕ) (hN : Odd N) : symbol N (4*N+1) = -1 := by
  have hm : (4*N+1) % 4 = 1 := by omega
  have ho : Odd (4*N+1) := Nat.odd_iff.mpr (by omega)
  have ht : jacobiSym (-2) (4*N+1) = -1 := by
    rw [jacobiSym.at_neg_two ho, ZMod.χ₈'_nat_eq_if_mod_eight]
    rw [Nat.odd_iff] at hN
    split_ifs <;> omega
  have hn : jacobiSym ((4*N+1:ℕ) : ℤ) N = 1 := by
    apply Eq.trans _ (jacobiSym.one_left N)
    apply jacobiSym.mod_left'
    push_cast
    rw [add_comm,Int.add_mul_emod_self_right]
  rw [symbol,ite_eq_left ho,jacobiSym.mul_left,ht,
    jacobiSym.quadratic_reciprocity_one_mod_four' hN hm,hn,mul_one]

lemma nontrivial_char (N : ℕ) [NeZero N] (hN : Odd N) : character N ≠ 1 := by
  have h : character N ((4*N+1:ℕ) : ZMod (8*N)) = -1 := by
    rw [character_nat,symbol_test N hN]
    norm_num
  have hu := MulChar.apply_ne_zero_iff.mp (show character N ((4*N+1:ℕ) : ZMod (8*N)) ≠ 0 by
    rw [h]; norm_num)
  intro he
  rw [he,MulChar.one_apply hu] at h
  norm_num at h

lemma level (N : ℕ) [NeZero N] (hN : Odd N) :
    2 ≤ (character N).conductor ∧ (character N).conductor ≤ 8*N := by
  have h₁ := DirichletCharacter.eq_one_iff_conductor_eq_one.not.mp (nontrivial_char N hN)
  have h₀ := (character N).conductor_ne_zero
  exact ⟨by omega,Nat.le_of_dvd (NeZero.pos _) (character N).conductor_dvd_level⟩

lemma at_inert {N p : ℕ} [NeZero N] (hp : p.Prime) (hd : ¬p ∣ 24*N)
    (hs : ¬IsSquare ((-2 * (N:ℤ) : ℤ) : ZMod p)) :
    (character N).primitiveCharacter p = -1 := by
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 8*N from
    fun h => hd (dvd_trans h (show 8*N ∣ 24*N by exact ⟨3, by ring⟩)))
  have ho := Nat.coprime_two_right.mp (hc.of_dvd_right (show 2 ∣ 8*N by omega))
  have he := (character N).primitiveCharacter_apply_of_isCoprime hc.isCoprime
  simp only [Int.cast_natCast] at he
  have : Fact p.Prime := ⟨hp⟩
  rw [he,character_nat,symbol,ite_eq_left ho,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hs]
  norm_num

end Polygonal345.PrimeSum

end

/-! A quantitative lower bound for the number of split primes. -/

noncomputable section
namespace Polygonal345.PrimeSum
open Finset Real ArithmeticFunction

def Split (N p : ℕ) : Prop :=
  p.Prime ∧ ¬p ∣ 24*N ∧ IsSquare ((-2 * (N:ℤ) : ℤ) : ZMod p)

open scoped Classical in
def primes (N : ℕ) (x : ℝ) := (window x).filter (Split N)

lemma mem_primes {p N : ℕ} {x : ℝ} : p ∈ primes N x ↔ p ∈ window x ∧ Split N p := by
  classical
  exact mem_filter

lemma not_primes_le {x : ℝ} (hx : 460000 ≤ x) :
    ∑ n ∈ window x with ¬n.Prime, vonMangoldt n ≤ x / 100 := by
  have ht : 2 ≤ top x := (show 2 ≤ x by linarith).trans (above (by linarith))
  have he := (Conjectures.Goldbach.ExplicitPsiSubTheta (top x) ht).2.trans (pp_budget hx)
  refine le_trans (le_of_eq ?_) he
  change _ = ∑ n ∈ window x, vonMangoldt n - ∑ n ∈ window x with n.Prime, Real.log n
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Prime
  · simp [h,vonMangoldt_apply_prime h]
  · simp [h]

lemma ramified_le {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∑ n ∈ window x with n ∣ 24*N, vonMangoldt n ≤ Real.log (24*N:ℕ) := by
  rw [← vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun n hn => Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2, by omega⟩)
    (fun _ _ _ => vonMangoldt_nonneg)

open scoped Classical in
lemma boosted_split {N : ℕ} [NeZero N] {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : n ∈ window x) :
    boosted (character N).primitiveCharacter x n ≤
    2 * (if ¬n.Prime then vonMangoldt n else 0) +
    2 * (if n ∣ 24*N then vonMangoldt n else 0) +
    2 * (if Split N n then log (top x) else 0) := by
  have hb := boosted_le (character N).primitiveCharacter x n
  have ht := above hx.le
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hl : vonMangoldt n ≤ log (top x) := by
    obtain ⟨h₁,h₂⟩ := coe_limit hn (hx.le.trans ht)
    exact vonMangoldt_le_log.trans (log_le_log h₁ h₂)
  by_cases hp : n.Prime
  · by_cases hd : n ∣ 24*N
    · simp only [hp,hd,Split,not_true_eq_false,and_false,false_and,↓reduceIte]
      linarith
    · by_cases hs : IsSquare ((-2 * (N:ℤ) : ℤ) : ZMod n)
      · simp only [hp,hd,hs,Split,not_true_eq_false,not_false_eq_true,and_self,↓reduceIte]
        linarith
      · rw [boosted,at_inert hp hd hs]
        have hns : ¬Split N n := fun h => hs h.2.2
        simp [hp,hd,hns]
  · simp only [hp,Split,false_and,not_false_eq_true,↓reduceIte]
    split <;> linarith

lemma total_upper {N : ℕ} [NeZero N] {x : ℝ} (hx : 460000 ≤ x)
    (hu : (N:ℝ) ≤ 25/9*x^2) :
    ∑ n ∈ window x, boosted (character N).primitiveCharacter x n ≤
      2 * (x/100) + 2 * (x/1000) + 2 * (primes N x).card * log (top x) := by
  classical
  have hp : 0 < x := by linarith
  have hn := NeZero.pos N
  have hr := ramified_le hn x
  have hq : (↑(24*N:ℕ) : ℝ) ≤ 67 * x^2 := by push_cast; nlinarith
  have hr' := hr.trans (exceptional_budget hx (by positivity) hq)
  have he := sum_le_sum (boosted_split (N := N) hp)
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at he
  apply he.trans
  rw [sum_const,nsmul_eq_mul]
  change _ + 2 * ((primes N x).card * log (top x)) ≤ _
  linarith only [not_primes_le hx,hr']

theorem many_primes {N : ℕ} {x : ℝ} (hN : Odd N) (hx : 460000 ≤ x)
    (hu : (N : ℝ) ≤ 25/9 * x ^ 2) :
    9/100 * x ≤ 2 * (primes N x).card * log (top x) := by
  have : NeZero N := ⟨by have := Nat.odd_iff.mp hN; omega⟩
  obtain ⟨hq,hq'⟩ := level N hN
  have : NeZero (character N).conductor := ⟨by omega⟩
  have hc : ((character N).conductor : ℝ) ≤ 23 * x ^ 2 := by
    have ht : ((character N).conductor : ℝ) ≤ 8 * N := by exact_mod_cast hq'
    nlinarith
  have h := boosted_mass hx hq hc (character N).primitiveCharacter_isPrimitive
  linarith only [hx,h,total_upper hx hu]

end Polygonal345.PrimeSum

end

/-! Comparison of the geometric path bound with the estimate from primes. -/

noncomputable section
namespace Polygonal345.PrimeSum
open Real

def scale (N : ℕ) := 3 / 5 * √(N:ℝ)

lemma scale_sq (N : ℕ) : (N:ℝ) = 25/9 * (scale N)^2 := by
  rw [scale,mul_pow,sq_sqrt (by positivity)]
  ring

lemma scale_big {N : ℕ} (h : 600600000000 ≤ N) : 460000 ≤ scale N := by
  have he : (600600000000:ℝ) ≤ N := by exact_mod_cast h
  have hp : 0 ≤ scale N := by unfold scale; positivity
  nlinarith [scale_sq N]

lemma top_small (N : ℕ) : top (scale N) ≤ √(N:ℝ) := by
  apply (below (show 0 ≤ scale N by unfold scale; positivity)).trans
  unfold scale
  exact le_of_eq (by ring)

lemma window_sq {p N : ℕ} (h : p ∈ window (scale N)) (hd : ¬ p ∣ 24*N) : p^2 < N := by
  have hx : 0 ≤ top (scale N) := by unfold top scale; positivity
  have hp := (coe_limit h hx).2.trans (top_small N)
  have hl : (p:ℝ)^2 ≤ N := (le_sqrt (by positivity) (by positivity)).mp hp
  have h' : p^2 ≤ N := by exact_mod_cast hl
  refine lt_of_le_of_ne h' ?_
  intro he
  exact hd (dvd_mul_of_dvd_right (he ▸ dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _)

lemma band {N : ℕ} (h : 600600000000 ≤ N) :
    ∃ k : ℕ, 3^(24+k) ≤ N ∧ N < 3^(24+k+1) := by
  have hh : 24 ≤ Nat.log 3 N := Nat.le_log_of_pow_le (by decide)
    ((by decide : 3^24 ≤ (600600000000:ℕ)).trans h)
  refine ⟨Nat.log 3 N - 24,?_⟩
  rw [Nat.add_sub_of_le hh]
  exact ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩

lemma band_lower {N k : ℕ} (hl : 3^(24+k) ≤ N) : 318000 * (17/10)^k ≤ scale N := by
  have h₁ : (3:ℝ)^(24+k) ≤ N := by exact_mod_cast hl
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (17/10)^2)
    (by norm_num : ((17/10:ℝ)^2) ≤ 3) k
  have h₃ : (318000 * (17/10)^k : ℝ)^2 ≤ scale N ^ 2 := by
    rw [mul_pow,← pow_mul,mul_comm k, pow_mul]
    rw [pow_add] at h₁
    linarith only [h₁,h₂,scale_sq N,show (0:ℝ) ≤ 3^k by positivity]
  have h₄ : 0 ≤ scale N := by unfold scale; positivity
  nlinarith

lemma band_upper {N k : ℕ} (hN : 0 < N) (hu : N < 3^(24+k+1)) :
    log (top (scale N)) ≤ 15+k := by
  have h₁ : (N:ℝ) < 3^(24+k+1) := by exact_mod_cast hu
  have h₂ := log_le_log (by positivity) h₁.le
  rw [log_pow] at h₂
  push_cast at h₂
  have h₃ : 0 < top (scale N) := by unfold top scale; positivity
  have h₄ := log_le_log h₃ (top_small N)
  rw [log_sqrt (by positivity)] at h₄
  have h₅ := mul_le_mul_of_nonneg_left log_three_lt_d9.le (show 0 ≤ 24+(k:ℝ)+1 by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma geometric (k : ℕ) : (3 / 2:ℝ)^k * (15+k) ≤ 15 * (17/10)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have h : 3/2 * (15 + ((k:ℝ) + 1)) ≤ (15+k)*(17/10) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith only [ih,mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (3/2)^k by positivity)]

theorem incompatible {N k c : ℕ} (hN : 0 < N) (hl : 3^(24+k) ≤ N) (hu : N < 3^(24+k+1))
    (h : 9/100 * scale N ≤ 2 * (c:ℝ) * log (top (scale N)))
    (hc : 2^k * (c * 2) ≤ 3^k * 1393) : False := by
  have hc' : 2 * (c:ℝ) ≤ 1393 * (3/2)^k := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh : (2:ℝ)^k * (c * 2) ≤ 3^k * 1393 := by exact_mod_cast hc
    linarith only [hh]
  have h₁ := mul_le_mul_of_nonneg_left (band_upper hN hu) (show 0 ≤ 2*(c:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc' (show 0 ≤ 15+(k:ℝ) by positivity)
  linarith only [h,h₁,h₂,band_lower hl,geometric k,
    show (0:ℝ) < (17/10)^k by positivity]

end Polygonal345.PrimeSum

end
