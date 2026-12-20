import Conjectures.MathEncyclopedia.TransGammaReciprocal.BaseField
import Conjectures.MathEncyclopedia.TransGammaReciprocal.Products

-- SPDX-License-Identifier: Apache-2.0
/-!
# Reflection contradicts the dilation

The first multiplier is 1 if Γ(1/n) belongs to the base field. Its
conjugate is also 1. But the reflected product is a nonzero algebraic
multiple of the Tate period, so its nth power cannot be fixed.
-/

noncomputable section
namespace GammaReciprocal
open Complex
open OAI.NumberTheory.Transcendence MixedTate.Hoffman.Arithmetic
open scoped ComplexConjugate

variable {K : IntermediateField ℚ ℂ} {G H : Graph} {n D : ℕ}

private lemma fixed_product {x y : ℂ} (hG : Fixes K G) (hH : Fixes K H)
    (hx : x ∈ K) (hx0 : x ≠ 0) (h : Paired G H x y) : H.edge (x*y) (x*y) := by
  obtain ⟨c,hc,hc'⟩ := h
  have he : c = 1 := mul_left_cancel₀ hx0 ((G.uniq hc (hG hx)).trans (mul_one x).symm)
  rw [he, map_one, mul_one] at hc'
  exact H.mul (hH hx) hc'

private lemma pi_edge (hH : Fixes K H) (hi : I ∈ K)
    (ht : H.edge tatePeriod (tatePeriod * D)) :
    H.edge (Real.pi : ℂ) (Real.pi * (D:ℂ)) := by
  have h2 : (2:ℂ) ∈ K := by simp
  have ha := H.mul ht (hH (K.inv_mem (K.mul_mem h2 hi)))
  have he : tatePeriod * (2*I)⁻¹ = (Real.pi : ℂ) := by
    rw [tatePeriod, mul_right_comm 2 (Real.pi : ℂ) I, mul_right_comm (2*I),
      mul_inv_cancel₀ (by norm_num : 2*I ≠ 0), one_mul]
  rwa [mul_right_comm tatePeriod (D:ℂ), he] at ha

private lemma reflected (hn : 0 < n) :
    ga n 1 * ga n (n-1) = (Real.pi : ℂ) / sine n := by
  have he : frac n (n-1) = 1 - 1/(n:ℂ) := by
    rw [frac, Nat.cast_sub (by omega), Nat.cast_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr hn.ne')]
  rw [ga, ga, he, frac, Nat.cast_one]
  exact Gamma_mul_Gamma_one_sub _

theorem contradiction (hn : 2 ≤ n) (hD : 1 < D)
    (hG : Fixes K G) (hH : Fixes K H) (hi : I ∈ K) (hs : sine n ∈ K)
    (hg : Gamma (1 / (n:ℂ)) ∈ K) (ht : H.edge tatePeriod (tatePeriod * D))
    (h : ∀ j, 0 < j → j < n → Paired G H (beta n 1 j) (beta n (n-1) (n-j))) :
    False := by
  have hn0 : 0 < n := by omega
  have hm : ga n 1 ∈ K := by simpa only [ga, frac, Nat.cast_one] using hg
  have hne := ga_ne hn0 Nat.one_pos
  have hp := fixed_product (x := ga n 1 ^ n) hG hH (K.pow_mem hm n) (pow_ne_zero n hne) (products hn hH h)
  rw [← mul_pow] at hp
  have hq : H.edge (ga n 1 * ga n (n-1)) (ga n 1 * ga n (n-1) * D) := by
    rw [reflected hn0, div_eq_mul_inv, mul_right_comm]
    exact H.mul (pi_edge hH hi ht) (hH (K.inv_mem hs))
  have he := H.uniq (H.pow hq n) hp
  rw [mul_pow _ (D:ℂ)] at he
  have h0 := pow_ne_zero n (mul_ne_zero hne (ga_ne hn0 (show 0 < n-1 by omega)))
  have h1 : (D:ℂ)^n = 1 := mul_left_cancel₀ h0 (he.trans (mul_one _).symm)
  have h2 : D^n = 1 := by exact_mod_cast h1
  exact (one_lt_pow₀ hD hn0.ne').ne' h2

end GammaReciprocal
