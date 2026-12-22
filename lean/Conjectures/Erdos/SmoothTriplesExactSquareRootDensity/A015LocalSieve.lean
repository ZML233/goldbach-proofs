import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A007Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A008Direct

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.LocalSieve.Spacing
/-! # A large sieve for spaced real frequencies

The square of the geometric sum is bounded by a multiple of
(m / (1 + m |t|))², where t is reduced to the nearest integer.
In either direction the sum telescopes by a reciprocal difference.
-/

noncomputable section
noncomputable section

open Finset
open scoped ComplexConjugate BigOperators
namespace ArrayChowla.LocalSieve

/-- Additive character, with frequencies measured in turns. -/
def e (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ))

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem e_sub (x y : ℝ) : e (x-y) = e x * conj (e y) := by
  rw [e,e,e,← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private theorem e_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    4 * |x| ≤ ‖e x - 1‖ := by
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : |2*Real.pi*x / 2| = Real.pi*|x| := by
    rw [show 2*Real.pi*x / 2 = Real.pi*x by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin (x := 2*Real.pi*x/2) (by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
  rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hsin
  linarith only [hsin]

variable {ι : Type*}

private def weight (m t : ℝ) : ℝ := m / (1 + m*t)

private theorem kernel_bound (m : ℕ) (x y : ℝ) {t : ℝ} (ht : |t| ≤ 1/2)
    (he : e t = e x * conj (e y)) :
    kernel m (e x) (e y) ≤ 4 * weight m |t| ^ 2 := by
  let W := ∑ k ∈ range m, e t^k
  have h₁ : ‖W‖ ≤ m := by
    unfold W
    exact (norm_sum_le _ _).trans (by simp)
  have h₂ : ‖W‖ * ‖e t - 1‖ ≤ 2 := by
    rw [← norm_mul, show W * (e t - 1) = e t^m - 1 from geom_sum_mul _ _]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have h₃ : ‖W‖ * |t| ≤ 1 := by
    linarith only [h₂, mul_le_mul_of_nonneg_left (e_lower ht) (norm_nonneg W)]
  have h : ‖W‖ ≤ 2 * weight m |t| := by
    rw [weight, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  rw [kernel, ← he, show (4:ℝ) = 2^2 by norm_num, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

private theorem weight_gap {m D x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hgap : 1 ≤ D * (y-x)) :
    weight m y ^ 2 ≤ D * (weight m x - weight m y) := by
  have hy := hx.trans hxy
  have hw : 0 ≤ weight m y := by unfold weight; positivity
  have h : weight m y ≤ weight m x := div_le_div_of_nonneg_left hm (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hm))
  have he : weight m x - weight m y = (y-x) * (weight m x * weight m y) := by
    unfold weight
    field_simp
    ring
  rw [he, ← mul_assoc, sq]
  exact (mul_le_mul_of_nonneg_right h hw).trans
    (le_mul_of_one_le_left (mul_nonneg (hw.trans h) hw) hgap)

private theorem weight_sum_max (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (S : Finset ι) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ D * |t i-t j|)
    (i : ι) (hi : i ∈ S) (hmax : ∀ j ∈ S, t j ≤ t i) :
    (∑ j ∈ S, weight m (t j)^2) + D * weight m (t i) ≤ m^2 + D*m := by
  classical
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    rw [← sum_erase_add _ _ hi]
    rcases (S.erase i).eq_empty_or_nonempty with h | h
    · have hp := ht i hi
      have hw : weight m (t i) ≤ m :=
        div_le_self hm (le_add_of_nonneg_right (mul_nonneg hm hp))
      rw [h, sum_empty, zero_add]
      exact add_le_add (pow_le_pow_left₀ (by unfold weight; positivity) hw _)
        (mul_le_mul_of_nonneg_left hw hD)
    · obtain ⟨j,hj,hj'⟩ := exists_max_image (S.erase i) t h
      have hsub : S.erase i ⊆ S := erase_subset _ _
      have hu := ih _ (erase_ssubset hi) (fun a ha => ht a (hsub ha))
        (fun a ha b hb => hg a (hsub ha) b (hsub hb)) j hj hj'
      have hij := hmax j (hsub hj)
      have hgap := hg i hi j (hsub hj) (mem_erase.mp hj).1.symm
      rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hgap
      linarith only [hu, weight_gap hm (ht j (hsub hj)) hij hgap]

private theorem weight_sum (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (S : Finset ι) (ht : ∀ i ∈ S, 0 ≤ t i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ D * |t i-t j|) :
    (∑ j ∈ S, weight m (t j)^2) ≤ m^2 + D*m := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  obtain ⟨i,hi,hmax⟩ := exists_max_image S t h
  have h₁ := ht i hi
  exact (le_add_of_nonneg_right
    (mul_nonneg hD (show 0 ≤ weight m (t i) by unfold weight; positivity))).trans
      (weight_sum_max t hD hm S ht hg i hi hmax)

private theorem weight_sum_both [Fintype ι] (t : ι → ℝ) {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hg : ∀ i j, i ≠ j → 1 ≤ D * |t i-t j|) :
    (∑ j, weight m |t j| ^ 2) ≤ 2*(m^2 + D*m) := by
  rw [← sum_filter_add_sum_filter_not univ (fun j => 0 ≤ t j), two_mul]
  refine add_le_add (weight_sum _ hD hm _ (fun _ _ => abs_nonneg _) ?_)
    (weight_sum _ hD hm _ (fun _ _ => abs_nonneg _) ?_)
  · intro i hi j hj hij
    rw [abs_of_nonneg (mem_filter.mp hi).2, abs_of_nonneg (mem_filter.mp hj).2]
    exact hg i j hij
  · intro i hi j hj hij
    rw [abs_of_neg (not_le.mp (mem_filter.mp hi).2), abs_of_neg (not_le.mp (mem_filter.mp hj).2),
      neg_sub_neg]
    exact hg j i hij.symm

/-- A separated set of frequencies, with D the reciprocal spacing. -/
def Spaced (D : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ k : ℤ, 1 ≤ D * |x i - x j - k|

theorem large_sieve [Fintype ι] {D : ℝ} (hD : 0 ≤ D) {x : ι → ℝ} (hs : Spaced D x)
    {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * e (x i)^n‖^2) ≤
      (32*N + 16*D) * ∑ n ∈ range N, ‖f n‖^2 := by
  refine large_sieve_of_kernel hN (fun i => e (x i)) (fun _ => norm_e _) (by positivity) ?_ f
  intro i
  let t (j : ι) := x i - x j - round (x i-x j)
  have hg (j k : ι) (hjk : j ≠ k) : 1 ≤ D * |t j-t k| := by
    have he : t j - t k = x k - x j - ((round (x i-x j) - round (x i-x k) : ℤ) : ℝ) := by
      unfold t
      push_cast
      ring
    rw [he]
    exact hs k j hjk.symm _
  have he (j : ι) : e (t j) = e (x i) * conj (e (x j)) := by
    rw [show t j = _ from rfl, e_sub, e_int, map_one, mul_one, e_sub]
  calc
    _ ≤ ∑ j, 4 * weight (2*N : ℕ) |t j| ^ 2 :=
      sum_le_sum fun j _ => kernel_bound _ _ _ (abs_sub_round _) (he j)
    _ ≤ 4 * (2*(((2*N : ℕ) : ℝ)^2 + D*(2*N : ℕ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_sum_both t hD (by positivity) hg) (by norm_num)
    _ = _ := by push_cast; ring

end ArrayChowla.LocalSieve
end
end

-- Chowla.Witness.Cyclic
/-! # The coprime step estimate on a cyclic group -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

open ArrayChowla.Join

variable {L P p q : ℕ} [NeZero L] {S : Finset ℕ}

/-- A cyclic direction sampled using multiples in canonical representatives. -/
def grid (L : ℕ) [NeZero L] (p : ℕ) : Dir (ZMod L) :=
  ⟨multiples L p, multiples_nonempty L p⟩

theorem shifted_crt (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (F : ZMod L → ℝ) (hF : ∀ x, |F x| ≤ 1) (b d : ZMod L) :
    (𝔼 a ∈ multiples L p, 𝔼 c ∈ multiples L q, F (d - c - (b - a))) ≤
      (𝔼 t, F t) + 32 * (P : ℝ)^2 / L := by
  have h := crt_mean_sub hP hL hp hp' hq hq' hpq (fun t => (F (t + (d - b)) : ℂ))
    (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hF _)
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, re_avg, Complex.ofReal_re] at hr
  have hshift : (𝔼 t, F (t + (d - b))) = 𝔼 t, F t :=
    Fintype.expect_equiv (Equiv.addRight (d - b)) _ _ (fun _ => rfl)
  rw [hshift] at hr
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp hr))
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro c _
  congr 1
  abel

theorem coprime_mixing (hP : 0 < P) (hL : 4 * P ≤ L)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j) :
    Mixing S (grid L) (32 * (P : ℝ)^2 / L) := by
  intro i hi j hj hne F hF
  obtain ⟨hi₁, hi₂⟩ := hband i hi
  obtain ⟨hj₁, hj₂⟩ := hband j hj
  simp only [pairs, grid, Finset.expect_product, step]
  rw [Finset.expect_comm]
  apply Finset.expect_le (multiples_nonempty L i)
  intro b _
  rw [← avg_cycle (multiples L j) (multiples L i) (multiples L j)]
  exact Finset.expect_le (multiples_nonempty L j) fun d _ =>
    shifted_crt hP hL hi₁ hi₂ hj₁ hj₂ (hc i hi j hj hne) F hF b d

/-- Concatenate all the local cyclic directions. The resulting Gowers
    order is exactly 2^s − 1. -/
theorem cyclic_join (hP : 0 < P) (hL : 4 * P ≤ L) (hS : S.Nonempty)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j)
    {s : ℕ} (hs : 0 < s) {f : ZMod L → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, box (List.replicate s (grid L p)) f) ^ (2 ^ depth s) ≤
      gowersNorm (2 ^ s - 1) f ^ (2 ^ (2 ^ s - 1)) +
        cost s * (32 * (P : ℝ)^2 / L + 1 / S.card) :=
  (coprime_mixing hP hL hband hc).concat (by positivity) hS hs hf

end ArrayChowla.Witness
end
end
