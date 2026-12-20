import Conjectures.MathEncyclopedia.TransGammaReciprocal.Pairing

-- SPDX-License-Identifier: Apache-2.0
/-!
# Telescoping the complementary beta values

Multiply the pairs in order j = n−1, n−2, …, 1. After k steps the
left product is Γ(1/n)^k Γ((n−k)/n). On the right, absorb the rational
factors from Γ(z+1) = z Γ(z) to get Γ((n−1)/n)^k Γ(k/n).
-/

noncomputable section
namespace GammaReciprocal
open Complex
open OAI.NumberTheory.Transcendence MixedTate.Hoffman.Arithmetic
open scoped ComplexConjugate

variable {G H : Graph} {K : IntermediateField ℚ ℂ}
  {n j k : ℕ} {x y x' y' : ℂ}

lemma Paired.mul (h : Paired G H x y) (h' : Paired G H x' y') :
    Paired G H (x*x') (y*y') := by
  obtain ⟨c,hg,hh⟩ := h
  obtain ⟨d,hg',hh'⟩ := h'
  refine ⟨c*d, ?_, ?_⟩
  · rw [mul_mul_mul_comm x x' c d]
    exact G.mul hg hg'
  · rw [map_mul, mul_mul_mul_comm y y' (conj c) (conj d)]
    exact H.mul hh hh'

lemma Paired.scale (h : Paired G H x y) (h' : H.edge y' y') : Paired G H x (y*y') := by
  obtain ⟨c,hg,hh⟩ := h
  exact ⟨c,hg,by rw [mul_right_comm]; exact H.mul hh h'⟩

def frac (n k : ℕ) : ℂ := (k:ℂ) / n
def ga (n k : ℕ) : ℂ := Gamma (frac n k)

theorem ga_ne (hn : 0 < n) (hk : 0 < k) : ga n k ≠ 0 :=
  Gamma_ne_zero_of_re_pos (frac_pos hn hk)

private lemma ga_beta (hn : 0 < n) (hj : 0 < j) (hk : 0 < k) :
    ga n j * ga n k = Gamma (frac n j + frac n k) * beta n j k :=
  Gamma_mul_Gamma_eq_betaIntegral (frac_pos hn hj) (frac_pos hn hk)

private lemma ga_last (hn : 0 < n) (hj : 0 < j) (hk : 0 < k) (he : j+k=n) :
    ga n j * ga n k = beta n j k := by
  rw [ga_beta hn hj hk, frac, frac, ← add_div, ← Nat.cast_add, he,
    div_self (Nat.cast_ne_zero.mpr hn.ne'), Gamma_one, one_mul]

private lemma ga_left (hk : k+1 < n) :
    ga n 1 * ga n (n-(k+1)) = ga n (n-k) * beta n 1 (n-(k+1)) := by
  rw [ga_beta (by omega) Nat.one_pos (by omega), frac, frac, ← add_div, ← Nat.cast_add,
    show 1 + (n-(k+1)) = n-k by omega]
  rfl

private lemma ga_right (hk : 0 < k) (hkn : k+1 < n) :
    ga n (n-1) * ga n (k+1) =
      ga n k * (beta n (n-1) (k+1) * frac n k) := by
  have hn : 0 < n := by omega
  have eq : frac n (n-1) + frac n (k+1) = frac n k + 1 := by
    rw [frac, frac, frac, ← add_div, ← Nat.cast_add, show n-1 + (k+1) = k+n by omega,
      Nat.cast_add, add_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  have h0 : frac n k ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr hn.ne')
  rw [ga_beta hn (by omega) (by omega), eq, Gamma_add_one _ h0, ga]
  ring

theorem products (hn : 2 ≤ n) (hH : Fixes K H)
    (h : ∀ j, 0 < j → j < n → Paired G H (beta n 1 j) (beta n (n-1) (n-j))) :
    Paired G H (ga n 1 ^ n) (ga n (n-1) ^ n) := by
  have hmul (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
      Paired G H (ga n 1 ^ k * ga n (n-k)) (ga n (n-1) ^ k * ga n k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [pow_one, pow_one, ga_last (by omega) Nat.one_pos (by omega) (by omega),
        ga_last (by omega) (by omega) Nat.one_pos (by omega)]
      simpa only [show n-(n-1) = 1 by omega] using h (n-1) (by omega) (by omega)
    | succ k hk ih =>
      have hp := h (n-(k+1)) (by omega) (by omega)
      rw [show n-(n-(k+1)) = k+1 by omega] at hp
      have hs : H.edge (frac n k) (frac n k) :=
        hH (K.div_mem (K.natCast_mem k) (K.natCast_mem n))
      rw [pow_succ, pow_succ, mul_assoc, mul_assoc (ga n (n-1) ^ k),
        ga_left hkn, ga_right hk hkn, ← mul_assoc, ← mul_assoc (ga n (n-1) ^ k)]
      exact (ih (by omega)).mul (hp.scale hs)
  have hlast := hmul (n-1) (by omega) (by omega)
  rw [show n-(n-1) = 1 by omega, ← pow_succ, ← pow_succ, show n-1+1=n by omega] at hlast
  exact hlast

end GammaReciprocal
