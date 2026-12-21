import Conjectures.Goldbach.FctBalanced.Fibre

/-
SPDX-License-Identifier: Apache-2.0
When the denominator is small every archimedean branch lies close to
the same pole. The two choices of imaginary unit give disjoint sets.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal.Cyclic Real Finset

variable {Y a e i : ℂ}

def far (Y : ℂ) := 3000000000000000 ≤ ‖Y‖

lemma near (h : Point Y a e) (hy : far Y) : ‖a‖ < 0.16 := by
  by_contra! ha
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr h.nz
  have hA : ‖A a‖ ≤ 92 * ‖a‖^2 := by
    have hu := (norm_add_le (a^2-2*a) 2).trans
      (add_le_add_left (norm_sub_le (a^2) (2*a)) _)
    unfold A
    norm_num [norm_pow,norm_mul] at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hr.le]
  have hB : ‖B a‖ ≤ 15530 * ‖a‖^3 := by
    have hu := norm_sub_le (4*a^3) (27*A a)
    unfold B
    norm_num [norm_pow,norm_mul] at hu
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖a‖)]
  have hh := congrArg norm h.rel
  rw [norm_mul,norm_mul,norm_pow,norm_pow] at hh
  have he := mul_le_mul hA (pow_le_pow_left₀ (norm_nonneg _) hB 3) (by positivity) (by positivity)
  rw [hh] at he
  have hu : ‖Y‖ * ‖a‖ ≤ 92 * 15530^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 11)
    linear_combination he
  have hf := mul_le_mul (show (3000000000000000:ℝ) ≤ ‖Y‖ from hy) ha (by norm_num) (norm_nonneg _)
  linarith

lemma disk (h : Point Y a e) (hy : far Y) : ‖A a - 2‖ ≤ 0.35 := by
  rw [A,add_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_mul]
  norm_num
  nlinarith [near h hy,norm_nonneg a]

lemma separate {a' e' i' Y' : ℂ} (hi : i^2 = -1) (hi' : i'^2 = -1)
    (h : Point Y a e) (h' : Point Y' a' e') (hy : far Y) (hy' : far Y')
    (he : mark i a e = mark i' a' e') : i = i' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans hi'.symm) with s|s
  · exact s
  have ht := mark_relation hi h.aux
  rw [he,mark_relation hi' h'.aux] at ht
  have hn := mul_right_cancel₀ (mark_ne hi' h'.aux) ht
  have hi₀ : i' ≠ 0 := by intro hz; rw [hz] at hi'; norm_num at hi'
  have ha : A a' = -A a := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hi₀)
    rw [s] at hn
    linear_combination hn
  have hm := (norm_add_le (A a-2) (A a'-2)).trans (add_le_add (disk h hy) (disk h' hy'))
  rw [ha,show A a-2+(-A a-2) = -4 by ring] at hm
  norm_num at hm

lemma norm_mark (hi : i^2 = -1) (he : e^2 = M a) :
    (‖mark i a e‖ + ‖mark i a e‖⁻¹)^2 =
      2*(‖A a‖^2 + ‖A a ^2 - 1‖ + 1) := by
  have hn : ‖i‖ = 1 := by
    have h := congrArg norm hi
    rw [norm_pow,norm_neg,norm_one] at h
    nlinarith [norm_nonneg i]
  let x := A a
  let y := (a-1)*e
  have he' : y^2 = x^2 - 1 := by
    unfold x y
    linear_combination -recip he
  have h₁ : ‖mark i a e‖ = ‖x-y‖ := by rw [mark,norm_mul,hn,one_mul]
  have h₂ : ‖x-y‖ * ‖x+y‖ = 1 := by rw [← norm_mul,show (x-y)*(x+y)=1 from recip he,norm_one]
  rw [h₁,← eq_inv_of_mul_eq_one_right h₂]
  have h₃ := parallelogram_law_with_norm ℂ x y
  change _ = 2*(‖x‖^2 + ‖x^2-1‖ + 1)
  rw [← he',norm_pow]
  nlinarith only [h₂,h₃]

lemma norm_error (x : ℂ) :
    ‖x^2 - 1‖^2 = (‖x‖^2 - 1)^2 + 4*x.im^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [pow_two,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
  ring

lemma error_bound {x : ℂ} (hx : ‖x-2‖ ≤ 0.35) : ‖x^2-1‖ ≤ ‖x‖^2 - 1 + 0.15 := by
  have hi : |x.im| ≤ 0.35 := by simpa using (Complex.abs_im_le_norm (x-2)).trans hx
  have hl : 1.65 ≤ ‖x‖ := by
    have hu := norm_sub_norm_le (2:ℂ) x
    rw [norm_sub_rev] at hu
    norm_num at hu
    linarith
  have h₂ : 2.72 ≤ ‖x‖^2 := by nlinarith
  apply le_of_sq_le_sq _ (by linarith)
  rw [norm_error]
  nlinarith [sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 0.35)] : |x.im| ≤ |(0.35:ℝ)|)]

end SquareProfile
end
