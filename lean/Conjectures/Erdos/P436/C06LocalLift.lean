import Mathlib
import Conjectures.Erdos.P436.Lattice

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.LocalSieve.Kernel
/-! # A finite dual large sieve estimate

A square of side twice the length gives a triangular majorant for the
interval. The scalar product on this square is the nonnegative square
of a geometric sum, so a uniform row sum bound suffices.
-/

noncomputable section
noncomputable section

open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The nonnegative kernel obtained by averaging on a square. -/
def kernel (m : ℕ) (x y : ℂ) : ℝ :=
  ‖∑ k ∈ range m, (x * conj y)^k‖^2

theorem kernel_nonneg (m : ℕ) (x y : ℂ) : 0 ≤ kernel m x y := sq_nonneg _

theorem kernel_symm (m : ℕ) (x y : ℂ) : kernel m x y = kernel m y x := by
  unfold kernel
  rw [← Complex.norm_conj (∑ k ∈ range m, (x * conj y)^k)]
  simp only [map_sum, map_pow, map_mul, starRingEnd_self_apply, mul_comm (conj x)]

variable {ι : Type*} [Fintype ι]

private def wave (z c : ι → ℂ) (u : ℕ × ℕ) : ℂ :=
  ∑ i, c i * (z i)^u.1 * conj ((z i)^u.2)

private theorem square_expand (c : ι → ℂ) :
    ‖∑ i, c i‖^2 = ∑ a : ι × ι, (c a.1 * conj (c a.2)).re := by
  rw [Fintype.sum_prod_type]
  simp only [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem grid_eq (m : ℕ) (z c : ι → ℂ) :
    ∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2 =
      ∑ i, ∑ j, (c i * conj (c j)).re * kernel m (z i) (z j) := by
  simp only [wave, square_expand]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let w := z i * conj (z j)
  have h : ∀ k l : ℕ,
      (c i * (z i)^k * conj ((z i)^l)) * conj (c j * (z j)^k * conj ((z j)^l)) =
        c i * conj (c j) * (w^k * conj (w^l)) := by
    intro k l
    simp only [w, map_mul, map_pow, mul_pow, starRingEnd_self_apply]
    ring
  rw [sum_product]
  simp only [h, ← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
  rw [Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
  rfl

private theorem grid_lower (N : ℕ) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (N : ℝ) * (∑ n ∈ range N, ‖∑ i, c i * z i^n‖^2) ≤
      ∑ u ∈ range (2*N) ×ˢ range (2*N), ‖wave z c u‖^2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun u => (u.1 + u.2,u.2)
  have hi : Function.Injective f := by
    rintro ⟨n,l⟩ ⟨n',l'⟩ h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel he) rfl
  have hs : (range N ×ˢ range N).image f ⊆ range (2*N) ×ˢ range (2*N) := by
    intro u hu
    obtain ⟨⟨n,l⟩,hnl,rfl⟩ := mem_image.mp hu
    have hn : n < N := mem_range.mp (mem_product.mp hnl).1
    have hl : l < N := mem_range.mp (mem_product.mp hnl).2
    simp only [f, mem_product, mem_range]
    omega
  have he (n l : ℕ) : wave z c (f (n,l)) = ∑ i, c i * z i^n := by
    refine sum_congr rfl fun i _ => ?_
    change c i * z i^(n+l) * conj (z i^l) = _
    rw [pow_add, ← mul_assoc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun u => ‖wave z c u‖^2) (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn, sum_product, mul_sum]
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]

private theorem grid_upper (m : ℕ) (z c : ι → ℂ) (A : ℝ)
    (hA : ∀ i, (∑ j, kernel m (z i) (z j)) ≤ A) :
    (∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2) ≤ A * ∑ i, ‖c i‖^2 := by
  let f (i j : ι) := ‖c i‖^2 * kernel m (z i) (z j)
  have h (i j : ι) :
      2 * ((c i * conj (c j)).re * kernel m (z i) (z j)) ≤ f i j + f j i := by
    have he := Complex.re_le_norm (c i * conj (c j))
    rw [norm_mul, Complex.norm_conj] at he
    unfold f
    rw [kernel_symm m (z j) (z i), ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ..)
    nlinarith only [he, sq_nonneg (‖c i‖ - ‖c j‖)]
  have hu : ∑ i, ∑ j, f i j ≤ A * ∑ i, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← mul_sum, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [← mul_sum, sum_add_distrib] at hc
  rw [sum_comm (f := fun i j => f j i)] at hc
  rw [grid_eq]
  linarith only [hc,hu]

/-- Duality for the finite matrix of powers. -/
theorem large_sieve_of_kernel {N : ℕ} (hN : 0 < N) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ i, (∑ j, kernel (2*N) (z i) (z j)) ≤ (N : ℝ)*A)
    (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * z i^n‖^2) ≤ A * ∑ n ∈ range N, ‖f n‖^2 := by
  let u := fun i => ∑ n ∈ range N, f n * z i^n
  let S := ∑ i, ‖u i‖^2
  let c := fun i => conj (u i)
  let g := fun n : ℕ => ∑ i, c i * z i^n
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : (S : ℂ) = ∑ n ∈ range N, f n * g n := by
    unfold S
    rw [Complex.ofReal_sum]
    simp only [g,mul_sum]
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ n ∈ range N, f n * z i^n) * c i = _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hg : (∑ n ∈ range N, ‖g n‖^2) ≤ A*S := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    rw [← mul_assoc]
    have h := (grid_lower N z c hz).trans (grid_upper (2*N) z c _ hA)
    simpa only [c, Complex.norm_conj] using h
  have hh : S ≤ ∑ n ∈ range N, ‖f n‖ * ‖g n‖ := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real, he]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  change S ≤ _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hA₀ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    S * S ≤ (∑ n ∈ range N, ‖f n‖ * ‖g n‖)^2 :=
      (sq S).symm.le.trans (pow_le_pow_left₀ hs hh _)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ (fun n => ‖f n‖) (fun n => ‖g n‖)
    _ ≤ (∑ n ∈ range N, ‖f n‖^2) * (A*S) :=
      mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

end Chowla.LocalSieve
end
end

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
namespace Chowla.LocalSieve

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
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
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

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Allowed
/-! # Piecewise Lipschitz test families on an interval

An interval partition on the real parameter induces a labelling of
the integers by order-connected fibres. Empty fibres are permitted.
The distance function may be a pseudometric on lifted coordinates.
-/

noncomputable section

namespace Chowla.LocalSieve

/-- An admissible test with at most Q intervals, period at most Q, and
joint Lipschitz bound Q on each interval and residue class. -/
def Allowed {X : Type*} (N Q : ℕ) (d : X → X → ℝ) (F : ℕ → X → ℂ) : Prop :=
  (∀ n < N, ∀ x, ‖F n x‖ ≤ 1) ∧
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ c : ℕ → Fin Q,
    (∀ i, (c ⁻¹' {i}).OrdConnected) ∧
    ∀ n < N, ∀ m < N, c n = c m → n % q = m % q → ∀ x y,
      ‖F n x - F m y‖ ≤ (Q : ℝ) * (|(n : ℝ) / N - (m : ℝ) / N| + d x y)

end Chowla.LocalSieve
end

-- Chowla.LocalSieve.Intervals
/-! # Uniform control of interval endpoints

A real mesh on [0,1] is evaluated at the integers divided by N.
In a partition with order-connected fibres, every mesh cell meeting
more than one interval contains the first integer of some interval.
This controls all choices of endpoints after the good lines are fixed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.LocalSieve

variable {N J Q : ℕ}

/-- Mesh index of n/N, evaluated by integer arithmetic. -/
def grid (N : ℕ) (hJ : 0 < J) (n : ℕ) : Fin J :=
  ⟨(n*J/N) % J, Nat.mod_lt _ hJ⟩

theorem grid_val (hJ : 0 < J) {n : ℕ} (hn : n < N) :
    (grid N hJ n).val = n*J/N := by
  have hN := Nat.zero_lt_of_lt hn
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hN).mpr
    ((Nat.mul_lt_mul_of_pos_right hn hJ).trans_eq (mul_comm _ _)))

private theorem grid_diff (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) : n*J < m*J+N := by
  have e := congrArg Fin.val he
  rw [grid_val hJ hn, grid_val hJ hm] at e
  have hn' := Nat.mod_add_div (n*J) N
  have hm' := Nat.mod_add_div (m*J) N
  have ht := Nat.mod_lt (n*J) (Nat.zero_lt_of_lt hn)
  rw [e] at hn'
  omega

theorem grid_width (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) :
    |(n : ℝ)/N - (m : ℝ)/N| ≤ 1/(J : ℝ) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hJ' : (0:ℝ) < J := Nat.cast_pos.mpr hJ
  have h₁ : (n : ℝ)*J < m*J+N := by exact_mod_cast grid_diff hJ hn hm he
  have h₂ : (m : ℝ)*J < n*J+N := by exact_mod_cast grid_diff hJ hm hn he.symm
  rw [← sub_div, abs_div, abs_of_pos hN', div_le_div_iff₀ hN' hJ',
    show |(n : ℝ)-m| * J = |((n : ℝ)-m)*J| by rw [abs_mul, abs_of_pos hJ'], abs_le]
  constructor <;> linarith only [h₁,h₂]

private theorem grid_count (N : ℕ) (hJ : 0 < J) (j : Fin J) :
    ((range N).filter fun n => grid N hJ n = j).card ≤ N/J + 1 := by
  let S := (range N).filter fun n => grid N hJ n = j
  rcases S.eq_empty_or_nonempty with h | h
  · change S.card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  let k := S.min' h
  obtain ⟨hk, he⟩ := mem_filter.mp (show k ∈ S from S.min'_mem h)
  have hmap : Set.MapsTo (fun n => n-k) (↑S) (↑(range (N/J+1))) := by
    intro n hn
    have hkn : k ≤ n := S.min'_le _ hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    have hd := grid_diff hJ (mem_range.mp hn) (mem_range.mp hk) (hn'.trans he.symm)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hJ).mpr
    rw [Nat.sub_mul]
    omega
  have hi : Set.InjOn (fun n => n-k) (↑S) := by
    intro x hx y hy hxy
    have hx' : k ≤ x := S.min'_le _ hx
    have hy' : k ≤ y := S.min'_le _ hy
    change x-k = y-k at hxy
    omega
  exact (card_le_card_of_injOn _ hmap hi).trans_eq (card_range _)

def first (c : ℕ → Fin Q) (i : Fin Q) : ℕ :=
  open Classical in if h : ∃ n, c n = i then Nat.find h else 0

private theorem first_spec (c : ℕ → Fin Q) (n : ℕ) :
    c (first c (c n)) = c n ∧ first c (c n) ≤ n := by
  classical
  have h : ∃ m, c m = c n := ⟨n,rfl⟩
  rw [first, dite_eq_left h]
  exact ⟨Nat.find_spec h, Nat.find_min' h rfl⟩

/-- At most one possible exceptional mesh cell per interval label. -/
def boundaries (N : ℕ) (hJ : 0 < J) (c : ℕ → Fin Q) : Finset (Fin J) :=
  univ.image (fun i => grid N hJ (first c i))

private theorem ordered_agree (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c)
    (hnm : n ≤ m) : c n = c m := by
  let k := first c (c m)
  obtain ⟨hk,hkm⟩ := first_spec c m
  by_cases hkn : k ≤ n
  · exact (hc (c m)).out (show k ∈ c ⁻¹' {c m} from hk)
      (show m ∈ c ⁻¹' {c m} from rfl) (show n ∈ Set.Icc k m from ⟨hkn,hnm⟩)
  have hk' : k < N := hkm.trans_lt hm
  have he' : grid N hJ k = grid N hJ n := by
    apply Fin.ext
    have hv := congrArg Fin.val he
    rw [grid_val hJ hn,grid_val hJ hm] at hv
    rw [grid_val hJ hk',grid_val hJ hn]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right J hkm)).trans_eq hv.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right J (not_le.mp hkn).le))
  exact (hgood (mem_image.mpr ⟨c m, mem_univ _, he'⟩)).elim

theorem agree_off_boundaries (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c) :
    c n = c m := by
  rcases le_total n m with h | h
  · exact ordered_agree hJ c hc hn hm he hgood h
  · exact (ordered_agree hJ c hc hm hn he.symm (he ▸ hgood) h).symm

theorem boundary_mass (hN : 0 < N) (hJ : 0 < J) (c : ℕ → Fin Q) :
    (𝔼 n ∈ range N, if grid N hJ n ∈ boundaries N hJ c then (1 : ℝ) else 0) ≤
      (Q : ℝ)*(1/(J : ℝ) + 1/(N : ℝ)) := by
  let E := boundaries N hJ c
  let S (j : Fin J) := (range N).filter (fun n => grid N hJ n = j)
  have he : E.card ≤ Q := card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
  have hs : (range N).filter (fun n => grid N hJ n ∈ E) ⊆ E.biUnion S := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨_, hn', mem_filter.mpr ⟨hn,rfl⟩⟩
  have hcard : ((range N).filter (fun n => grid N hJ n ∈ E)).card ≤ Q*(N/J + 1) := by
    apply ((card_le_card hs).trans card_biUnion_le).trans
    exact (sum_le_sum (fun j _ => grid_count N hJ j)).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ he)
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_range]
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (Q : ℝ) * ((N : ℝ)/J + 1) / N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by field_simp

end Chowla.LocalSieve
end
end

-- Chowla.LocalLift.Families
/-! # Changing an allowed family

The two constructions are a time-dependent pullback (periodic right
factor and smooth left factor) and descent of a fibre-constant family
to a quotient. Neither construction adds any break points.
-/

noncomputable section
noncomputable section

namespace Chowla.LocalLift

open LocalSieve

variable {X Y : Type*} {N Q Q' r K : ℕ} {d : X → X → ℝ} {e : Y → Y → ℝ}
  {F : ℕ → X → ℂ}

private lemma recode (h : Q ≤ Q') (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) :
    ∃ c' : ℕ → Fin Q', (∀ i, (c' ⁻¹' {i}).OrdConnected) ∧
      ∀ n m, c' n = c' m → c n = c m := by
  let c' (n : ℕ) := (c n).castLE h
  have hinj : ∀ n m, c' n = c' m → c n = c m :=
    fun _ _ he => Fin.ext (congrArg (fun z : Fin Q' => z.val) he)
  refine ⟨c',fun i => ⟨?_⟩,hinj⟩
  intro n hn m hm k hk
  have eq : c n = c m := hinj n m (Eq.trans hn (Eq.symm hm))
  have hh : c k = c m := (hc (c m)).out (show c n = c m from eq) rfl hk
  change (c k).castLE h = i
  rw [hh]
  exact hm

/-- Uniform distortion on any fixed residue, measured on the original
real-parameter scale. No continuity is needed across different residues. -/
def Distortion (N r K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ)
    (φ : ℕ → Y → X) : Prop :=
  ∀ n < N, ∀ m < N, n % r = m % r → ∀ x y,
    d (φ n x) (φ m y) ≤ K * (|(n : ℝ) / N - (m : ℝ) / N| + e x y)

theorem pullback (hF : Allowed N Q d F) (φ : ℕ → Y → X)
    (hr : 0 < r) (he : ∀ x y, 0 ≤ e x y) (hφ : Distortion N r K d e φ)
    (hsize : Q * r ≤ Q') (hLip : Q * (K+1) ≤ Q') :
    Allowed N Q' e (fun n x => F n (φ n x)) := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q hr).trans hsize
  obtain ⟨c',hc',hEq⟩ := recode hQQ c hc
  refine ⟨fun n hn x => hu n hn _, q*r, Nat.mul_pos hq hr,
    (Nat.mul_le_mul_right r hqQ).trans hsize,c',hc',?_⟩
  intro n hn m hm hnm hres x y
  have hqr : n % q = m % q := Nat.ModEq.of_dvd (dvd_mul_right _ _) hres
  have hrr : n % r = m % r := Nat.ModEq.of_dvd (dvd_mul_left _ _) hres
  refine (h n hn m hm (hEq n m hnm) hqr (φ n x) (φ m y)).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have ht : (Q:ℝ) * (K+1) ≤ Q' := by exact_mod_cast hLip
  calc
    _ ≤ (Q:ℝ) * ((K+1) * (u + e x y)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hd : d (φ n x) (φ m y) ≤ K * (u + e x y) := hφ n hn m hm hrr x y
      change u + _ ≤ _
      linarith only [hd, he x y]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (add_nonneg (abs_nonneg _) (he x y))

theorem enlarge (hF : Allowed N Q d F) (he : ∀ x y, 0 ≤ d x y)
    (hQ : Q ≤ Q') : Allowed N Q' d F := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  obtain ⟨c',hc',hEq⟩ := recode hQ c hc
  refine ⟨hu,q,hq,hqQ.trans hQ,c',hc',?_⟩
  intro n hn m hm hnm hres x y
  exact (h n hn m hm (hEq n m hnm) hres x y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) (add_nonneg (abs_nonneg _) (he x y)))

/-- Quantitative lifting of two nearby points. The representatives
may depend on both points and an arbitrary positive slack. -/
def QuotientMetric (K : ℕ) (d : X → X → ℝ) (e : Y → Y → ℝ) (π : X → Y) : Prop :=
  ∀ x y, ∀ δ : ℝ, 0 < δ → ∃ a b, π a = x ∧ π b = y ∧ d a b ≤ K * e x y + δ

theorem quotient (π : X → Y) (G : ℕ → Y → ℂ)
    (hF : Allowed N Q d F) (hag : ∀ n < N, ∀ x, G n (π x) = F n x)
    (hd : QuotientMetric K d e π) (he : ∀ x y, 0 ≤ e x y)
    (hLip : Q * (K+1) ≤ Q') :
    Allowed N Q' e G := by
  obtain ⟨hu,q,hq,hqQ,c,hc,h⟩ := hF
  have hQQ : Q ≤ Q' := (Nat.le_mul_of_pos_right Q (Nat.succ_pos K)).trans hLip
  obtain ⟨c',hc',hEq⟩ := recode hQQ c hc
  refine ⟨?_,q,hq,hqQ.trans hQQ,c',hc',?_⟩
  · intro n hn x
    obtain ⟨a,_,rfl,_,_⟩ := hd x x 1 zero_lt_one
    rw [hag _ hn]
    exact hu _ hn _
  intro n hn m hm hnm hres x y
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (hq.trans_le hqQ)
  have ht : (Q:ℝ) * (K+1) ≤ Q' := by exact_mod_cast hLip
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨a,b,rfl,rfl,hab⟩ := hd x y (δ / Q) (div_pos hδ hQ)
  rw [hag _ hn, hag _ hm]
  refine (h n hn m hm (hEq n m hnm) hres a b).trans ?_
  let u := |(n : ℝ) / N - (m : ℝ) / N|
  have hu₀ : 0 ≤ u := abs_nonneg _
  calc
    _ ≤ (Q:ℝ) * ((K+1) * (u + e (π a) (π b)) + δ / Q) := by
      refine mul_le_mul_of_nonneg_left ?_ hQ.le
      change u + _ ≤ _
      linarith only [hab, he (π a) (π b), mul_nonneg (Nat.cast_nonneg K) hu₀]
    _ ≤ _ := by
      rw [mul_add, mul_div_cancel₀ _ hQ.ne', ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (add_nonneg hu₀ (he _ _))) le_rfl

end Chowla.LocalLift
end
end

-- Chowla.Vertical.Fibre
/-! # A long subprogression with a large mean -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Vertical

/-- Retaining half of a bounded mean costs at most the reciprocal
of the number of cells times one quarter of that mean. -/
theorem dense_fibre {Ω K : Type*} [Fintype K] [DecidableEq K] {S : Finset Ω}
    (hs : S.Nonempty) (c : Ω → K) (g : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i ∈ S, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ S, g i) :
    ∃ k : K, let U := S.filter (fun i => c i = k)
      U.Nonempty ∧ δ * S.card ≤ 4 * (Fintype.card K:ℝ) * U.card ∧
      δ/2 ≤ 𝔼 i ∈ U, g i := by
  have hS : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hK : Nonempty K := ⟨c hs.choose⟩
  have hk : (0:ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_eq_sum_div_card, le_div_iff₀ hS] at havg
  let t := (δ * S.card / 2) / Fintype.card K
  have ht : 0 < t := by unfold t; positivity
  have hmap : ∀ i ∈ S, c i ∈ univ := fun _ _ => mem_univ _
  have hsum : (∑ _k : K, t) ≤
      ∑ k : K, ∑ i ∈ S.filter (fun i => c i = k), (g i - δ/2) := by
    rw [sum_fiberwise_of_maps_to hmap, sum_const, card_univ, nsmul_eq_mul,
      show (Fintype.card K:ℝ)*t = δ*S.card/2 from mul_div_cancel₀ _ hk.ne',
      sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨k,_,h⟩ := exists_le_of_sum_le univ_nonempty hsum
  let U := S.filter (fun i => c i = k)
  change t ≤ ∑ i ∈ U, (g i - δ/2) at h
  have hu : t ≤ (U.card:ℝ)*2 := calc
    t ≤ _ := h
    _ ≤ ∑ _i ∈ U, (2:ℝ) := sum_le_sum fun i hi =>
      (sub_le_self _ (by positivity)).trans (hg i (mem_filter.mp hi).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp : (0:ℝ) < U.card := by linarith
  refine ⟨k,card_pos.mp (Nat.cast_pos.mp hp),?_,?_⟩
  · unfold t at hu
    linarith only [(div_le_iff₀ hk).mp hu]
  · rw [expect_eq_sum_div_card, le_div_iff₀ hp]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h,ht]

/-- An interval inside a fixed residue class has no holes on that class. -/
theorem progression_of_mid {S : Finset ℕ} {q : ℕ} (hs : S.Nonempty) (hq : 0 < q)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i % q = j % q)
    (hm : ∀ i ∈ S, ∀ j ∈ S, ∀ t, i ≤ t → t ≤ j → t % q = i % q → t ∈ S) :
    ∃ a M : ℕ, 0 < M ∧ S = (range M).image (fun t => a + q*t) := by
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := S.min'_mem hs
  have hb : b ∈ S := S.max'_mem hs
  have hab : a ≤ b := S.min'_le _ hb
  refine ⟨a,(b-a)/q+1, Nat.succ_pos _, ?_⟩
  ext i
  constructor
  · intro hi
    have hai : a ≤ i := S.min'_le _ hi
    have hib : i ≤ b := S.le_max' _ hi
    have hd : q ∣ i - a := (Nat.modEq_iff_dvd' hai).mp (hc a ha i hi)
    refine mem_image.mpr ⟨(i-a)/q, mem_range.mpr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hib a))
    · exact (congrArg (a+·) (Nat.mul_div_cancel' hd)).trans (Nat.add_sub_of_le hai)
  · intro hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    have htb : q*t ≤ b-a := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ (mem_range.mp ht))
    exact hm a ha b hb _ (Nat.le_add_right _ _) (by omega) (Nat.add_mul_mod_self_left ..)

theorem ap_injective {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Function.Injective (fun i : ℕ => a + q*i) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)

end Chowla.Vertical
end
end

-- Chowla.Vertical.Summand
/-! # Extracting one summand from a uniformly approximated average -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {Ω J : Type*} [Fintype J] {S : Finset Ω} {δ M : ℝ}

theorem one_norm (S : Finset Ω) (g : Ω → ℂ) :
    ‖finiteCorrelation S (fun _ => 1) g‖ = ‖𝔼 t ∈ S, g t‖ := by
  have h : (𝔼 t ∈ S, star (g t)) = star (𝔼 t ∈ S, g t) := by
    simp [Finset.expect, star_sum]
  simp only [finiteCorrelation, one_mul, h, norm_star]

theorem biased_summand (hS : S.Nonempty) (f : Ω → ℂ) (v : J → Ω → ℂ)
    (hδ : 0 < δ) (hM : 0 < M) (hcard : (Fintype.card J : ℝ) ≤ M)
    (herr : ∀ t ∈ S, ‖(∑ j, v j t) - f t‖ ≤ δ / 2)
    (hbias : δ ≤ ‖𝔼 t ∈ S, f t‖) :
    ∃ j, δ / (2*M) ≤ ‖𝔼 t ∈ S, v j t‖ := by
  have h := exists_correlating_summand hS (fun _ => 1) f v hδ hM hcard
    (fun _ _ => by simp) herr
  simpa only [one_norm] using h (by rwa [one_norm])

end Chowla.Vertical
end
end

-- Chowla.Vertical.Top
/-! # Quantitative top-layer selection with a prescribed transformation law -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

theorem top_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
    p + 1 + verticalDecompositionBudget (p + 1) ≤ (p+C)^C := by
  obtain ⟨a,_,ha⟩ := exists_verticalDecompositionBudget_bound
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + (Polynomial.X + 1 + Polynomial.C a)^a)
  refine ⟨C,hC,fun p hp => ?_⟩
  exact (add_le_add le_rfl (ha (p+1) (by linarith))).trans
    (by simpa [Polynomial.eval₂_pow] using hcost p hp)

theorem half_inv_budget (p : ℝ) :
    (Real.exp (-p)/2)⁻¹ ≤ Real.exp (p+1) := by
  rw [inv_div,Real.exp_neg,div_inv_eq_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)

theorem select_top {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
    {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : p + 1 + q ≤ r)
    (S : Finset (Unit → ℤ)) (hs : S.Nonempty) (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖)
    {J : Type*} [Fintype J] (η : J → L →ₗ[ℚ] ℚ) (V : J → D.Niltest (fun _ : Unit => 1))
    (hcard : (Fintype.card J : ℝ) ≤ Real.exp q)
    (hh : ∀ j i, rationalLogHeight (η j (D.basis i)) ≤ q)
    (hV : ∀ j, (V j).ComplexityLE (p+1) ∧ (V j).orbit = T.orbit)
    (hη : ∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
      (V j).observable (z • x) =
        character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x)
    (hz : ∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
      ∀ j x, (V j).observable (z • x) = c*(V j).observable x)
    (herr : ∀ x, ‖(∑ j, (V j).eval x) - T.eval x‖ ≤ Real.exp (-p)/2) :
    ∃ (U : D.Niltest (fun _ : Unit => 1)) (ξ : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE r ∧
      (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ r) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
        ∀ x, U.observable (z • x) = c*U.observable x) ∧
      Real.exp (-r) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨j,hj⟩ := biased_summand hs T.eval (fun j => (V j).eval) (Real.exp_pos (-p))
    (Real.exp_pos q) hcard (fun x _ => herr x) hbias
  refine ⟨V j, η j, (hV j).2, (hV j).1.mono (by linarith),
    (fun i => (hh j i).trans (show q ≤ _ by linarith)), hη j, fun z c h => hz z c h j, ?_⟩
  refine le_trans ?_ hj
  rw [le_div_iff₀ (by positivity)]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (-r) * (Real.exp 1 * Real.exp q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
        (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith

end Chowla.Vertical
end
end

-- Chowla.Vertical.Native
/-! # Top-layer frequency extraction preserving every existing equivariance -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

/-- A biased test on any nonempty finite set of integers admits a biased
top-layer component with the same orbit. Every existing transformation
law, in particular the character on a designated central line, survives. -/
theorem top_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
      Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
      ∃ (U : D.Niltest (fun _ : Unit => 1)) (η : L →ₗ[ℚ] ℚ),
        U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
          U.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
          ∀ x, U.observable (z • x) = c*U.observable x) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨C,hC,hcost⟩ := top_budget
  refine ⟨C,hC,?_⟩
  intro L _ _ s d _ _ _ _ D T p hp ht S hs hbias
  obtain ⟨J,inst,η,V,hcard,hh,hV,hη,_,hz,_,herr⟩ :=
    T.exists_controlled_vertical_decomposition (by linarith : 0 ≤ p+1)
      (ht.mono (by linarith)) (Real.exp (-p)/2) (by positivity) (half_inv_budget p)
  exact select_top D T hp (verticalDecompositionBudget_nonneg (by linarith : 0 ≤ p+1))
    (hcost p hp) S hs hbias η V hcard hh hV hη hz herr

end Chowla.Vertical
end
end

-- Chowla.LocalLift.Data
/-! # Geometric bounds for lift comparisons

The target can remain fixed throughout the induction. The source
projection need only preserve filtration layers, as long as the
specified trajectory belongs to the actual projected image.
-/

noncomputable section
noncomputable section
open OAI.Erdos3 Module

namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

/-- The dimensions, grids, structure constants and layer bases use
the intrinsic logarithmic complexity convention. A basis adapted to all
layers is unnecessary at the input. -/
structure Data (D : RationalFilteredNilmanifold L s d)
    (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (k : ℕ) (p : ℝ) : Prop where
  source : D.GeometryComplexityLE p
  target : B.GeometryComplexityLE p
  height : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis j)) i) ≤ p
  layers : ∀ j x, x ∈ D.filtration.layer j → π x ∈ B.filtration.layer j
  kernel : finrank ℚ (LinearMap.ker π.toLinearMap) ≤ k

theorem Data.mono {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
    {π : L →ₗ⁅ℚ⁆ M} (h : Data D B π k p) {k' : ℕ} {p' : ℝ}
    (hk : k ≤ k') (hp : p ≤ p') : Data D B π k' p' :=
  ⟨h.source.mono _ hp,h.target.mono _ hp,fun i j => (h.height i j).trans hp,
    h.layers,h.kernel.trans hk⟩

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Growth
/-! # Composing bounds on the logarithmic scale -/

noncomputable section
noncomputable section

open OAI.Erdos3 Polynomial
namespace Chowla.LocalLift

def Cost (f : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ u : ℝ, f u = P.eval₂ (Nat.castRingHom ℝ) u

namespace Cost
variable {f g : ℝ → ℝ}

theorem var : Cost (fun u => u) :=
  ⟨X,fun _ => by simp⟩
theorem nat (a : ℕ) : Cost (fun _ => (a:ℝ)) :=
  ⟨C a,fun _ => by simp⟩
theorem one : Cost (fun _ => (1:ℝ)) := by simpa using nat 1
theorem two : Cost (fun _ => (2:ℝ)) := by simpa using nat 2
theorem three : Cost (fun _ => (3:ℝ)) := by simpa using nat 3
theorem four : Cost (fun _ => (4:ℝ)) := by simpa using nat 4
theorem fortyThree : Cost (fun _ => (43:ℝ)) := by simpa using nat 43

theorem add (hf : Cost f) (hg : Cost g) : Cost (fun u => f u + g u) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P+Q,fun u => by simp only [hP,hQ,eval₂_add]⟩

theorem mul (hf : Cost f) (hg : Cost g) : Cost (fun u => f u * g u) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P*Q,fun u => by simp only [hP,hQ,eval₂_mul]⟩

theorem pow (hf : Cost f) (a : ℕ) : Cost (fun u => (f u)^a) := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P^a,fun u => by simp only [hP,eval₂_pow]⟩

theorem bound (hf : Cost f) : ∃ C : ℕ, 2 ≤ C ∧ ∀ u, 0 ≤ u → f u ≤ (u+C)^C := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨C,hC,hc⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C,hC,fun u hu => ?_⟩
  rw [hP]
  exact hc u hu

end Cost
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Kernel
/-! # A bounded central rational direction in a nonzero kernel

The filtration produces a nonzero central vector. For the height
bound, impose the projection equations and centrality equations in
a single rational matrix. This avoids any height loss from iterating
brackets or extracting bases.
-/

noncomputable section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e H : ℕ}

theorem central_in_kernel (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ M)
    (hker : ∃ x ≠ (0:L), π x = 0) :
    ∃ z ≠ (0:L), π z = 0 ∧ ∀ y : L, ⁅z,y⁆ = 0 := by
  classical
  by_contra h
  have hx (i : ℕ) : ∃ x ≠ (0:L), π x = 0 ∧ x ∈ F.layer (i+1) := by
    induction i with
    | zero =>
      obtain ⟨x,hne,hx⟩ := hker
      exact ⟨x,hne,hx,by simp [F.one_eq_top]⟩
    | succ i ih =>
      obtain ⟨x,hne,hx,hmem⟩ := ih
      have hh : ¬ ∀ y : L, ⁅x,y⁆ = 0 := fun h' => h ⟨x,hne,hx,h'⟩
      obtain ⟨y,hy⟩ := not_forall.mp hh
      have hym : y ∈ F.layer 1 := by simp [F.one_eq_top]
      exact ⟨⁅x,y⁆,hy,by rw [LieHom.map_lie,hx,zero_lie],F.lie_mem hmem hym⟩
  obtain ⟨x,hne,_,hx⟩ := hx s
  exact hne (by simpa [F.terminal] using hx)

section Equations
variable (b : Basis (Fin d) ℚ L) (c : Basis (Fin e) ℚ M) (π : L →ₗ⁅ℚ⁆ M)

private def equations : L →ₗ[ℚ] ((Fin e ⊕ Fin d × Fin d) → ℚ) where
  toFun x := Sum.elim (fun i => c.repr (π x) i) (fun jk => b.repr ⁅x,b jk.1⁆ jk.2)
  map_add' x y := by
    ext i
    cases i <;> simp [add_lie]
  map_smul' a x := by
    ext i
    cases i <;> simp [smul_lie]

private theorem equations_eq (x : L) :
    equations b c π x = 0 ↔ π x = 0 ∧ ∀ y : L, ⁅x,y⁆ = 0 := by
  constructor
  · intro h
    have h₁ : π x = 0 := by
      apply c.repr.injective
      rw [map_zero]
      ext i
      exact congrFun h (.inl i)
    have h₂ (i : Fin d) : ⁅x,b i⁆ = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext j
      exact congrFun h (.inr (i,j))
    refine ⟨h₁,fun y => ?_⟩
    rw [← b.sum_repr y,lie_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [lie_smul,h₂,smul_zero]
  · rintro ⟨hp,hz⟩
    ext i
    cases i <;> simp [equations,hp,hz]

private theorem bounded_equations {H : ℕ}
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∀ i j, RationalHeightLE
      (LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap) i j) H := by
  intro i j
  have h : b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext k
    simp [Pi.single_apply,Basis.equivFun_self,eq_comm]
  rw [LinearMap.toMatrix'_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,h]
  cases i with
  | inl i => exact hπ _ _
  | inr ik => exact hb j ik.1 ik.2

theorem bounded_central_in_kernel (F : NilpotentLieFiltration L s)
    (hker : ∃ x ≠ (0:L), π x = 0) (hH : 1 ≤ H)
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∃ r ≤ e+d*d, ∃ z ≠ (0:L), π z = 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      ∀ i, RationalHeightLE (b.repr z i) (rationalKernelHeight r H) := by
  classical
  let A := LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap)
  have he (u : Fin d → ℚ) :
      u ∈ LinearMap.ker A.mulVecLin ↔
        π (b.equivFun.symm u) = 0 ∧ ∀ y : L, ⁅b.equivFun.symm u,y⁆ = 0 := by
    rw [← equations_eq b c π,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    simp only [A,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearEquiv.coe_coe]
  obtain ⟨x,hx,hπx,hz⟩ := central_in_kernel F π hker
  obtain ⟨r,hr,v,_,hv,hh⟩ := exists_bounded_rational_kernel_family A hH
    (bounded_equations b c π hπ hb)
  have exists_ne : ∃ i, v i ≠ 0 := by
    by_contra hn
    have hzero : Submodule.span ℚ (Set.range v) ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      have h : v i = 0 := Classical.byContradiction fun hn' => hn ⟨i,hn'⟩
      simp [h]
    rw [hv] at hzero
    have hmem : b.equivFun x ∈ LinearMap.ker A.mulVecLin :=
      (he _).mpr (by rw [LinearEquiv.symm_apply_apply]; exact ⟨hπx,hz⟩)
    exact hx (b.equivFun.map_eq_zero_iff.mp (by simpa using hzero hmem))
  obtain ⟨i,hi⟩ := exists_ne
  have hm : v i ∈ LinearMap.ker A.mulVecLin := by
    rw [← hv]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨hp,hz'⟩ := (he _).mp hm
  refine ⟨r,by simpa using hr,b.equivFun.symm (v i),?_,hp,hz',fun j => ?_⟩
  · exact fun h => hi (b.equivFun.symm.map_eq_zero_iff.mp h)
  · rw [← Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
    exact hh i j

end Equations
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Line
/-! # The central line and the two strict decreases in kernel dimension -/

noncomputable section
noncomputable section

open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def centralIdeal (v : L) (hv : ∀ w : L, ⁅v,w⁆ = 0) : LieIdeal ℚ L :=
  { Submodule.span ℚ {v} with
    lie_mem := by
      intro x y hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul,← lie_skew,hv,neg_zero,smul_zero]
      exact Submodule.zero_mem _ }

theorem central_mem (v : L) (hv : ∀ w : L, ⁅v,w⁆ = 0) :
    v ∈ centralIdeal v hv := Submodule.subset_span (Set.mem_singleton _)

theorem central_vanish {v : L} (hv : ∀ w : L, ⁅v,w⁆ = 0)
    (hp : π v = 0) : ∀ x ∈ centralIdeal v hv, π x = 0 := by
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℚ {v} from hx)
  rw [map_smul,hp,smul_zero]

theorem Data.central (h : Data D B π k p) (hp : 0 ≤ p)
    (hne : ¬ Function.Injective π) :
    ∃ z ≠ (0:L), π z = 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      ∀ i, rationalLogHeight (D.basis.repr z i) ≤ ((p+1)^2 + 2)^7 := by
  classical
  have hker : ∃ x ≠ (0:L), π x = 0 := by
    contrapose! hne
    intro a b hab
    by_contra hn
    exact hne (a-b) (sub_ne_zero.mpr hn) (by rw [map_sub,hab,sub_self])
  obtain ⟨r,hr,z,hz,hzπ,hc,hh⟩ :=
    bounded_central_in_kernel D.basis B.basis π D.filtration hker (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (h.height i j))
      (fun i j k => rationalHeightLE_ceil_exp (h.source.2.2.1 i j k))
  have hrp : (r:ℝ) ≤ (p+1)^2 := by
    calc
      _ ≤ (e:ℝ)+d*d := by exact_mod_cast hr
      _ ≤ p+p*p := add_le_add h.target.1
        (mul_le_mul h.source.1 h.source.1 (Nat.cast_nonneg _) hp)
      _ ≤ _ := by nlinarith
  have hc' : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p+1)^2) :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by nlinarith))
  exact ⟨z,hz,hzπ,hc,fun i => rationalLogHeight_le_of_height (hh i)
    (rationalKernelHeight_le_budget _ _ (sq_nonneg _) hrp hc')⟩

theorem Data.quotient_drop (h : Data D B π (k+1) p)
    (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0) {v : L} (hv : v ∈ I) (hne : v ≠ 0) :
    finrank ℚ (LinearMap.ker (lieQuotientDescend I π hI).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let φ := lieQuotientDescend I π hI
  have hq : LinearMap.range φ.toLinearMap = LinearMap.range π.toLinearMap := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨u,rfl⟩ := lieQuotientMap_surjective I u
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨lieQuotientMap I u,rfl⟩
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := hv
    rw [he] at hm
    exact hne (by simpa using hm)
  have hr := φ.toLinearMap.finrank_range_add_finrank_ker
  rw [hq] at hr
  have hq' : finrank ℚ (L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ L :=
    I.toSubmodule.finrank_quotient_add_finrank
  change finrank ℚ (LinearMap.ker φ.toLinearMap) ≤ k
  have hh := π.toLinearMap.finrank_range_add_finrank_ker
  have hb := h.kernel
  omega

theorem Data.restrict_drop (h : Data D B π (k+1) p)
    (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0) :
    finrank ℚ (LinearMap.ker (π.comp K.incl).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let S : Submodule ℚ K.toSubmodule := LinearMap.ker (π.comp K.incl).toLinearMap
  have hlt : S.map K.toSubmodule.subtype < LinearMap.ker π.toLinearMap := by
    refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
    · rintro x ⟨u,hu,rfl⟩
      exact hu
    · intro he
      obtain ⟨u,_,hu⟩ := he (show v ∈ LinearMap.ker π.toLinearMap from hπ)
      exact hv (hu ▸ u.property)
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  rw [Submodule.finrank_map_subtype_eq] at hlt'
  exact Nat.le_of_lt_succ (hlt'.trans_le h.kernel)

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.QuotientModel
/-! # A intrinsic quotient by a central line of arbitrary filtration weight

We use the matrix presentation of a rational Lie quotient and push
each layer basis forward separately. No change of the original basis
or of the degree is required.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

private theorem basis_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {S : Set V} {U : Submodule ℚ V} (h : Submodule.span ℚ S = U)
    [FiniteDimensional ℚ V] :
    ∃ b : Basis (Fin (finrank ℚ U)) ℚ U, ∀ i, (b i : V) ∈ S := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [h] at hex
  obtain ⟨w,hw,hspan,hli⟩ := hex
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan),?_⟩
  intro i
  simpa only [Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.coe_span_apply] using hw i

/-- The quotient convention fixes the degree even when a whole top
layer is killed. -/
def quotientFiltration (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L) :=
  F.quotientLie (t := s) I (by rw [F.terminal]; exact bot_le)

def quotientHeight (p : ℝ) : ℝ := ((p+3)^51+2)^9

theorem quotientHeight_ge (hp : 0 ≤ p) : p ≤ quotientHeight p := by
  have h := le_power_budget (by linarith : 0 ≤ p+1) (by decide : 1 ≤ 51)
  rw [show p+1+2 = p+3 by ring] at h
  exact ((le_add_of_nonneg_right zero_le_one).trans h).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 9))


theorem quotient_model (D : RationalFilteredNilmanifold L s d)
    (v : L) (I : LieIdeal ℚ L) (hI : I.toSubmodule = Submodule.span ℚ {v})
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    ∃ n ≤ d, ∃ E : RationalFilteredNilmanifold (L ⧸ I) s n,
      E.filtration = quotientFiltration D.filtration I ∧
      E.lattice = D.lattice.map (NilpotentLieBCHGroup.mapOfSteps
        (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)) ∧
      E.GeometryComplexityLE (quotientHeight p) ∧
      ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤
        quotientHeight p := by
  classical
  let q := (p+3)^51
  let H := ⌈Real.exp p⌉₊
  let G := quotientFiltration D.filtration I
  let φ := lieQuotientMap I
  have hp₁ : 0 ≤ p+1 := by positivity
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hpq : p+1 ≤ q := by
    simpa only [show p+1+2 = p+3 by ring,q] using
      le_power_budget hp₁ (by decide : 1 ≤ 51)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p+1 := by
    rw [Fintype.card_fin]; exact hD.1.trans (by linarith)
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hspan : Submodule.span ℚ (Set.range (fun _ : Unit => v)) = I.toSubmodule := by
    rw [hI]; simp
  obtain ⟨t,ht,n,hn,b,D₀,S,hmat,_,hmat',_,hstr⟩ :=
    exists_bounded_lie_quotient_with_structure D.basis I (fun _ : Unit => v) hspan hH
      (fun i _ => rationalHeightLE_ceil_exp (hv i))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have ht' : (t:ℝ) ≤ p+1 := (Nat.cast_le.mpr ht).trans (by simp [hp])
  have hn' := (Nat.cast_le.mpr hn : (n:ℝ) ≤ Fintype.card (Fin d)).trans hd
  have hproj (i j) :
      RationalHeightLE (LinearMap.toMatrix D.basis b φ.toLinearMap i j) (rationalKernelHeight t H) := by
    rw [hmat]; exact hmat' i j
  have hden : (rationalKernelHeight t H : ℝ) ≤ Real.exp q := by
    refine (rationalKernelHeight_le_budget _ _ hp₁ ht' (ceil_exp_le_exp_add_one hp)).trans ?_
    rw [show p+1+2 = p+3 by ring]
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p+3) (by decide : 7 ≤ 51))
  have hφ (i j) : rationalLogHeight (b.repr (φ (D.basis i)) j) ≤ q := by
    have h := hproj j i
    rw [LinearMap.toMatrix_apply] at h
    exact rationalLogHeight_le_of_height h hden
  have hp' : p ≤ q := (le_add_of_nonneg_right zero_le_one).trans hpq
  have hqn : (Fintype.card (Fin n) : ℝ) ≤ q := by rw [Fintype.card_fin]; exact hn'.trans hpq
  obtain ⟨l,hl,hlq,hin,hout⟩ := exists_bchSubgroup_map_grid_exp_bound
    (hM := G.lowerCentralSeries_eq_bot) D.basis b φ (lieQuotientMap_surjective I)
    D.lattice (rationalKernelHeight_pos _ hH) D.grid_pos hproj D.inner_grid D.outer_grid
    hq₀ (hd.trans hpq) hqn hden (hD.2.1.trans (Real.exp_le_exp.mpr hp'))
  have hq : q ≤ quotientHeight p := le_power_budget hq₀ (by decide : 1 ≤ 9)
  have : Module.Finite ℚ (L ⧸ I) := Module.Finite.of_basis b
  have layer (i : Fin (s+1)) :
      ∃ f : Basis (Fin (finrank ℚ (G.layer (i.val+1)))) ℚ (G.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (f j : L ⧸ I) k) ≤ quotientHeight p := by
    let U := D.filtration.layer (i.val+1)
    let m := φ.toLinearMap.comp U.subtype
    have hs : Submodule.span ℚ (m '' Set.range (D.layerBasis i)) = G.layer (i.val+1) := by
      rw [← Submodule.map_span,(D.layerBasis i).span_eq]
      rw [show m = _ from (rfl : m = φ.toLinearMap.comp U.subtype),
        Submodule.map_comp,Submodule.map_top,Submodule.range_subtype]
      rfl
    obtain ⟨f,hf⟩ := basis_of_span hs
    refine ⟨f,fun j k => ?_⟩
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hf j
    rw [← ha]
    exact (linearMap_coordinate_logHeight D.basis b φ.toLinearMap hq₀ (hd.trans hpq)
      hφ (D.layerBasis i a) (fun l => (hD.2.2.2 i a l).trans hp') k).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ q+2) (by decide : 4 ≤ 9))
  choose f hf using layer
  let E : RationalFilteredNilmanifold (L ⧸ I) s n :=
    ⟨G,b,f,D.lattice.map (NilpotentLieBCHGroup.map φ),l,hl,hin,hout⟩
  refine ⟨n,by simpa using hn,E,rfl,rfl,
    ⟨hn'.trans (hpq.trans hq),hlq,?_,hf⟩,fun i j => (hφ i j).trans hq⟩
  intro i j k
  have hm := rationalLieQuotientStructureHeight_le_exp _ _ _ _ hp₁ hd ht' hn'
    (ceil_exp_le_exp_add_one hp)
  rw [show p+1+2 = p+3 by ring] at hm
  exact (rationalLogHeight_le_of_height (hstr i j k) hm).trans hq

end Chowla.LocalLift
end
end

-- Chowla.LinearForms.VonNeumann
/-! # Generalized von Neumann inequality by invariant directions

An unbounded distinguished function is tested against a product of bounded
functions on a finite abelian group. Each test function is invariant under
a family of translations giving arbitrary increments of the distinguished
argument. The other test functions need not be independent of one another.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

variable {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G]

/-- Jensen's inequality for powers of two, by repeated Cauchy–Schwarz. -/
private theorem mean_pow_two {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (𝔼 x, F x) ^ (2 ^ n) ≤ 𝔼 x, F x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg fun x _ => hF x) _) ih 2).trans
      (expect_square_le _)

/-- Bound the average of the lower Gowers norms of the derivatives. -/
theorem mean_derivative (n : ℕ) (f : G → ℂ) :
    (𝔼 h, gowersNorm (n + 1) (multiplicativeDerivative f h)) ≤
      gowersNorm (n + 2) f ^ 2 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (n + 1) (by decide : (2 : ℕ) ≠ 0))
    (sq_nonneg _)
  rw [← pow_mul, ← pow_succ', gowersNorm_derivative]
  exact mean_pow_two _ _ (fun _ => gowersNorm_nonneg _ _)

/-- Insert the translation average while keeping an invariant factor fixed. -/
theorem average_invariant (T : G →+ V) (B F : V → ℂ)
    (hi : ∀ x h, B (x + T h) = B x) :
    (𝔼 x, B x * F x) = 𝔼 x, B x * (𝔼 h, F (x + T h)) := by
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  conv_lhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, B x * F x)]
  apply Finset.expect_congr rfl
  intro h _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, hi]

/-- Eliminate one invariant factor and leave a uniform difference step. -/
theorem cauchy_invariant (T : G →+ V) (B F : V → ℂ)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * F x‖ ^ 2 ≤ 𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖ := by
  rw [average_invariant T B F hi]
  have hcs := finite_family_cauchy_schwarz B (fun h x => F (x + T h)) hB
  rw [one_pow, one_mul] at hcs
  refine hcs.trans_eq ?_
  conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖)]
  apply Finset.expect_congr rfl
  intro h _
  apply Fintype.expect_equiv (Equiv.subRight h)
  intro k
  congr 1
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, Equiv.subRight_apply, multiplicativeDerivative, map_sub]
  rw [show x + T h + (T k - T h) = x + T k by abel]

/-- A product tested against one invariant factor is bounded by the
    absolute mean of the distinguished function. -/
theorem norm_one (T : G →+ V) (L : V → G) (f : G → ℂ) (B : V → ℂ)
    (hL : ∀ x h, L (x + T h) = L x + h)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * f (L x)‖ ≤ gowersNorm 1 f := by
  rw [average_invariant T B (fun x => f (L x)) hi, gowersNorm_one]
  simp_rw [hL, expect_translate]
  rw [← Finset.expect_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun x _ => hB x))

omit [Fintype V] [Fintype G] in
/-- Differencing keeps the product structure and preserves all invariances
    of the remaining bounded factors. -/
theorem derivative_product {k : ℕ} (T : G →+ V) (L : V → G) (f : G → ℂ)
    (B : Fin k → V → ℂ) (hL : ∀ x h, L (x + T h) = L x + h) (h : G) (x : V) :
    multiplicativeDerivative (fun y => f (L y) * ∏ i, B i y) (T h) x =
      multiplicativeDerivative f h (L x) * ∏ i, multiplicativeDerivative (B i) (T h) x := by
  simp only [multiplicativeDerivative, hL, star_mul, Finset.prod_mul_distrib]
  rw [← starRingEnd_apply, map_prod]
  simp only [starRingEnd_apply]
  ring

/-- Generalized von Neumann bound over finite abelian groups.
    The factor indexed by i is invariant under its own translations.
    Each translation adds its parameter to the distinguished argument.
    The function f has no pointwise bound hypothesis. -/
theorem invariant_bound {k : ℕ} (hk : 0 < k) (L : V → G) (f : G → ℂ)
    (T : Fin k → G →+ V) (B : Fin k → V → ℂ)
    (hL : ∀ i x h, L (x + T i h) = L x + h)
    (hB : ∀ i x, ‖B i x‖ ≤ 1)
    (hi : ∀ i x h, B i (x + T i h) = B i x) :
    ‖𝔼 x, f (L x) * ∏ i, B i x‖ ≤ gowersNorm k f := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ n =>
    clear hk
    induction n generalizing f with
    | zero =>
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_comm (f _)]
      exact norm_one (T 0) L f (B 0) (hL 0) (hB 0) (hi 0)
    | succ n ih =>
      let C : Fin (n + 1) → V → ℂ := fun i => B i.succ
      let F : V → ℂ := fun x => f (L x) * ∏ i, C i x
      have he (x : V) : f (L x) * (∏ i, B i x) = B 0 x * F x := by
        rw [Fin.prod_univ_succ]
        exact mul_left_comm _ _ _
      simp only [he]
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (gowersNorm_nonneg _ _)
      refine (cauchy_invariant (T 0) (B 0) F (hB 0) (hi 0)).trans ?_
      refine le_trans ?_ (mean_derivative n f)
      apply Finset.expect_le_expect
      intro h _
      have hder := derivative_product (T 0) L f C (hL 0) h
      simp only [F, hder]
      apply ih (multiplicativeDerivative f h) (fun i => T i.succ)
        (fun i => multiplicativeDerivative (C i) (T 0 h)) (fun i => hL i.succ)
      · exact fun i => multiplicativeDerivative_norm_le_one (C i) (hB i.succ) (T 0 h)
      · intro i x t
        simp only [multiplicativeDerivative, C, hi,
          (add_right_comm) x (T i.succ t)]

/-- The special case of additive forms. It suffices that the distinguished
    map split along a subgroup of the kernel of each other form. -/
theorem additive_bound {k : ℕ} (hk : 0 < k) (L : V →+ G) (M : Fin k → V →+ G)
    (T : Fin k → G →+ V) (hL : ∀ i h, L (T i h) = h)
    (hM : ∀ i h, M i (T i h) = 0)
    (f : G → ℂ) (g : Fin k → G → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, f (L x) * ∏ i, g i (M i x)‖ ≤ gowersNorm k f := by
  apply invariant_bound hk L f T (fun i x => g i (M i x))
  · intro i x h
    rw [map_add, hL]
  · exact fun i x => hg i _
  · intro i x h
    rw [map_add, hM, add_zero]

/-- The Gowers bounds may be weakened to any higher order. -/
theorem gowersNorm_mono {k s : ℕ} (hk : 0 < k) (hks : k ≤ s) (f : G → ℂ) :
    gowersNorm k f ≤ gowersNorm s f := by
  induction s, hks using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    cases s with
    | zero => exact absurd hs (Nat.not_le_of_gt hk)
    | succ s => exact ih.trans (gowersNorm_le_succ s f)

end Chowla.LinearForms
end

-- Chowla.LinearForms.Field
/-! # The two-variable generalized von Neumann inequality

The direction version works already over finite commutative rings. Over a
field the directions are supplied by the nonzero cross determinants.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Ring

variable {R : Type*} [CommRing R] [Fintype R]

/-- Each direction has value one under the distinguished form and zero
    under the corresponding test form. -/
theorem of_directions {k : ℕ} (hk : 0 < k) (A B : R) (a b u v : Fin k → R)
    (hL : ∀ i, A * u i + B * v i = 1) (hM : ∀ i, a i * u i + b i * v i = 0)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let T : Fin k → R →+ R × R := fun i =>
    { toFun := fun h => (u i * h, v i * h)
      map_zero' := by simp
      map_add' := by intro h t; exact Prod.ext (mul_add _ _ _) (mul_add _ _ _) }
  let L : R × R → R := fun z => A * z.1 + B * z.2
  let C : Fin k → R × R → ℂ := fun i z => g i (a i * z.1 + b i * z.2)
  have h₁ (i : Fin k) (z : R × R) (h : R) : L (z + T i h) = L z + h := by
    change A * (z.1 + u i * h) + B * (z.2 + v i * h) = A * z.1 + B * z.2 + h
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hL, one_mul]
  have h₂ (i : Fin k) (z : R × R) (h : R) : C i (z + T i h) = C i z := by
    change g i (a i * (z.1 + u i * h) + b i * (z.2 + v i * h)) =
      g i (a i * z.1 + b i * z.2)
    rw [mul_add, mul_add, add_add_add_comm, ← mul_assoc, ← mul_assoc,
      ← add_mul, hM, zero_mul, add_zero]
  have h := invariant_bound hk L f T C h₁ (fun i z => hg i _) h₂
  simpa only [← Finset.univ_product_univ, Finset.expect_product, L, C] using h

/-- Distinguished variable p in the forms p and v + hᵢ p.
    The slopes may coincide. No field inverses or bound on f are needed. -/
theorem progression_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    (f : R → ℂ) (g : Fin k → R → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_directions hk 1 0 h (fun _ => 1) (fun _ => 1) (fun i => -h i)
    (by simp) (by simp) f g hg
  simpa only [one_mul, zero_mul, add_zero, add_comm (_ * _)] using he

end Ring

section Field

variable {K : Type*} [Field K] [Fintype K]

/-- Generalized von Neumann inequality for nonproportional forms over a
    finite field. Only the determinants with the distinguished form occur. -/
theorem of_determinants {k : ℕ} (hk : 0 < k) (A B : K) (a b : Fin k → K)
    (hd : ∀ i, A * b i - B * a i ≠ 0)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, f (A * x + B * y) * ∏ i, g i (a i * x + b i * y)‖ ≤
      gowersNorm k f := by
  let D := fun i => A * b i - B * a i
  apply of_directions hk A B a b (fun i => b i / D i) (fun i => -a i / D i) _ _ f g hg
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, ← sub_eq_add_neg]
    exact div_self (hd i)
  · intro i
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm (b i), add_neg_cancel,
      zero_div]

/-- Choose any distinguished index in a family of at least two forms.
    Nonproportionality and boundedness are required only relative to d. -/
theorem generalized_von_neumann {k : ℕ} (hk : 0 < k)
    (a b : Fin (k + 1) → K) (d : Fin (k + 1))
    (hd : ∀ i, i ≠ d → a d * b i - b d * a i ≠ 0)
    (g : Fin (k + 1) → K → ℂ) (hg : ∀ i, i ≠ d → ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, 𝔼 y, ∏ i, g i (a i * x + b i * y)‖ ≤ gowersNorm k (g d) := by
  have he (x y : K) := Fin.prod_univ_succAbove (fun i => g i (a i * x + b i * y)) d
  simp only [he]
  exact of_determinants hk (a d) (b d) (fun i => a (d.succAbove i))
    (fun i => b (d.succAbove i)) (fun i => hd _ (d.succAbove_ne i))
    (g d) (fun i => g (d.succAbove i)) (fun i => hg _ (d.succAbove_ne i))

/-- Distinguish v + r p after removing the separate function of p.
    The special case r = 0 distinguishes the starting value v. -/
theorem progression_start_bound {k : ℕ} (hk : 0 < k) (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f (v + r * p) * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f := by
  have he := of_determinants hk r 1 h (fun _ => 1)
    (fun i => by simpa only [mul_one, one_mul] using sub_ne_zero.mpr (hr i)) f g hg
  simpa only [one_mul, add_comm (_ * _)] using he

/-- Distinguish v + r p when the factor depending on p is still present.
    Here k may be zero, corresponding to the two forms p and v + r p. -/
theorem progression_weighted_bound {k : ℕ} (r : K) (h : Fin k → K)
    (hr : ∀ i, r ≠ h i) (f w : K → ℂ) (g : Fin k → K → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, w p * (f (v + r * p) * ∏ i, g i (v + h i * p))‖ ≤
      gowersNorm (k + 1) f := by
  let a : Fin (k + 1) → K := Fin.cons 1 h
  let b : Fin (k + 1) → K := Fin.cons 0 (fun _ => 1)
  let G : Fin (k + 1) → K → ℂ := Fin.cons w g
  have hd (i : Fin (k + 1)) : r * b i - 1 * a i ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [a, b]
    | succ i => simpa [a, b] using sub_ne_zero.mpr (hr i)
  have hG (i : Fin (k + 1)) (x : K) : ‖G i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact hw x
    | succ i => exact hg i x
  have he := of_determinants (Nat.succ_pos k) r 1 a b hd f G hG
  have hprod (p v : K) :
      (∏ i, G i (a i * p + b i * v)) = w p * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [a, b, G, Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul, add_zero,
      (add_comm) (_ * _)]
  have hpoint (p v : K) :
      w p * (f (v + r * p) * ∏ i, g i (v + h i * p)) =
        f (r * p + 1 * v) * ∏ i, G i (a i * p + b i * v) := by
    rw [hprod, one_mul, add_comm (r * p), mul_left_comm]
  simp only [hpoint]
  exact he

end Field

/-- Prime-field instance for the prime variable in the ordinary Chowla argument. -/
theorem zmod_progression_bound {q k : ℕ} [Fact q.Prime] (hk : 0 < k)
    (h : Fin k → ZMod q) (f : ZMod q → ℂ) (g : Fin k → ZMod q → ℂ)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, f p * ∏ i, g i (v + h i * p)‖ ≤ gowersNorm k f :=
  progression_bound hk h f g hg

end Chowla.LinearForms
end
