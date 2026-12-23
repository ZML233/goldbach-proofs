import Mathlib
import Conjectures.Goldbach.ExplorepBRatioEvenCancellation
namespace RatioWindow

open Finset Complex

lemma polar_sum (h : ℕ) (t : ℝ) :
    (∑ j ∈ range h, Real.cos ((j : ℝ)*t))^2 + (∑ j ∈ range h, Real.sin ((j : ℝ)*t))^2 =
      ‖∑ j ∈ range h, exp (t*I) ^ j‖^2 := by
  have aux (j : ℕ) : exp ((t:ℂ)*I)^j =
      ↑(Real.cos (j*t)) + ↑(Real.sin (j*t)) * I := by
    rw [← exp_nat_mul, ← mul_assoc, exp_mul_I]
    simp
  simp only [aux, Complex.sq_norm, normSq_apply, re_sum, im_sum, add_re, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, add_im, mul_im]
  simp [sq]

lemma chord (t : ℝ) (ht : 0 < t) (ht' : t ≤ Real.pi) :
    2*t / Real.pi ≤ ‖exp (↑t*I) - 1‖ := by
  have E : ‖exp (↑t*I) - 1‖^2 = (2 * Real.sin (t/2))^2 := by
    rw [Complex.sq_norm, normSq_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have e := Real.sin_sq_eq_half_sub (t/2)
    rw [show 2*(t/2) = t by ring] at e
    nlinarith [Real.sin_sq_add_cos_sq t]
  have a := Real.mul_le_sin (x := t/2) (by linarith) (by linarith)
  have b : 2*t / Real.pi ≤ 2 * Real.sin (t/2) := by
    convert mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 2 by norm_num) using 1
    ring
  have c : 0 ≤ 2*t / Real.pi := by positivity
  nlinarith [norm_nonneg (exp (↑t*I) - 1)]

end RatioWindow

namespace RatioWindow

open Finset Complex

lemma arc (h : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ Real.pi) :
    (∑ j ∈ range h, Real.cos ((j : ℝ)*t))^2 + (∑ j ∈ range h, Real.sin ((j : ℝ)*t))^2 ≤
      (Real.pi / t)^2 := by
  rw [polar_sum]
  let z := exp (↑t*I)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have E : ‖∑ j ∈ range h, z ^ j‖ * (2 * t / Real.pi) ≤ 2 := by
    calc
      _ ≤ ‖∑ j ∈ range h, z ^ j‖ * ‖z - 1‖ :=
        mul_le_mul_of_nonneg_left (chord t ht ht') (norm_nonneg _)
      _ = ‖z ^ h - 1‖ := by rw [← norm_mul, geom_sum_mul]
      _ ≤ ‖z ^ h‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [le_div_iff₀ ht]
  rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos] at E
  change ‖∑ j ∈ range h, z ^ j‖ * t ≤ Real.pi
  nlinarith

lemma floor_test {c : ℕ} {h y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (hy' : y < h) :
    ⌊(h * (c:ℝ) + y) / h⌋₊ = ⌊(c:ℝ)⌋₊ := by
  rw [Nat.floor_natCast, Nat.floor_eq_iff (by positivity), le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor <;> nlinarith

end RatioWindow

theorem Conjectures.Goldbach.ExplorepBRatioTailCertificate : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let K : ℕ → ℝ → ℝ := fun h t => (∑ j ∈ Finset.range h, Real.cos ((j : ℝ)*t))^2 + (∑ j ∈ Finset.range h, Real.sin ((j : ℝ)*t))^2
    let B := S.filter (fun a => a.2^2 ≤ N * a.1^2)
    let U := S \ B
    ∀ h : ℕ, 0 < h → Even h →
      let L := ((h : ℝ)/2)^2 * (∑ a ∈ B, (Real.pi - x a)^2) + ∑ a ∈ U, (Real.pi / x a)^2
      L < (h : ℝ)^2 → ⌊((h : ℝ)^2 * G + ∑ a ∈ S, K h (x a)) / (h : ℝ)^2⌋₊ = ⌊G⌋₊) := by
  classical
  intro N hN hE S G x K B U h hh he L hL
  have bal : (∑ a ∈ B, K h (x a)) ≤ ((h : ℝ)/2)^2 * ∑ a ∈ B, (Real.pi - x a)^2 :=
    Conjectures.Goldbach.ExplorepBRatioEvenCancellation N hN hE h he
  have hx (a : ℕ × ℕ) (ha : a ∈ U) : 0 < x a ∧ x a ≤ Real.pi := by
    obtain ⟨ha, _⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hac, p, p', ord, _⟩ := Finset.mem_filter.mp ha
    have ha2 : a.2 < N := Finset.mem_range.mp (Finset.mem_product.mp hac).2
    have hn : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have ho := Real.log_le_log (by exact_mod_cast p.pos : (0:ℝ) < a.1) (by exact_mod_cast ord : (a.1:ℝ) ≤ a.2)
    have hl := Real.log_lt_log (by exact_mod_cast p'.pos : (0:ℝ) < a.2) (by exact_mod_cast ha2 : (a.2:ℝ) < N)
    have h1 := Real.log_nonneg (by exact_mod_cast p.pos : (1:ℝ) ≤ a.1)
    dsimp [x]
    have hd : 0 ≤ |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) := by positivity
    have ht : |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ) < 1 := by
      rw [div_lt_one hn, abs_of_nonneg (sub_nonneg.mpr ho)]
      linarith
    exact ⟨mul_pos Real.pi_pos (by linarith), mul_le_of_le_one_right Real.pi_pos.le (by linarith)⟩
  have hU : (∑ a ∈ U, K h (x a)) ≤ ∑ a ∈ U, (Real.pi / x a)^2 :=
    Finset.sum_le_sum fun a ha => RatioWindow.arc h _ (hx a ha).1 (hx a ha).2
  have hsum : (∑ a ∈ S, K h (x a)) < (h : ℝ)^2 := by
    rw [← Finset.sum_sdiff (show B ⊆ S from Finset.filter_subset _ _)]
    exact lt_of_le_of_lt ((add_le_add hU bal).trans_eq (add_comm _ _)) hL
  refine RatioWindow.floor_test (by positivity) ?_ hsum
  exact Finset.sum_nonneg fun a _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
