import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- MarkerRef

open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 900000 in

theorem Score5Ref.DswRowMomentSeparation : (by
  classical
  exact ∀ (n : ℕ) (m : ℕ → ℂ) (ζ : ℂ), 1 ≤ n →
    IsPrimitiveRoot ζ (2*n+1) → (∀ k ∈ Finset.Icc 1 n, ‖m k‖ ≤ 1) →
    ∃ p : ℕ → ℝ, (∑ i ∈ Finset.range (2*n+1), p i) = 1 ∧
      (∀ i ∈ Finset.range (2*n+1), 1 / (2 * (2 * (n : ℝ) + 1)) ≤ p i) ∧
      ∀ k ∈ Finset.Icc 1 n, (∑ i ∈ Finset.range (2*n+1), (p i : ℂ) * (5 * ζ ^ i) ^ k) = m k) := by
  intro n m ζ hn hz hm
  let N := 2*n+1
  have hn' : 0 < (N : ℝ) := by unfold N; positivity
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by unfold N; omega)
  have hζ : ‖ζ‖ = 1 := hz.norm'_eq_one (by omega)
  let J := Icc 1 n
  let t (j : ℕ) := m j / 5^j
  let c (i : ℕ) := ∑ j ∈ J, t j * (conj (ζ^j))^i
  let p (i : ℕ) := (1 + 2*(c i).re) / (N : ℝ)
  have hp (i : ℕ) : (p i : ℂ) = (1 + (c i + conj (c i))) / N := by
    rw [Complex.add_conj]
    simp [p]
  have ortho (x : ℂ) (hx : x^N = 1) :
      ∑ i ∈ range N, x^i = if x = 1 then (N : ℂ) else 0 := by
    split
    · subst x; simp
    · rename_i h
      rw [geom_sum_eq h, hx, sub_self, zero_div]
  have hpow (l : ℕ) : (ζ^l)^N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show ζ^N = 1 from hz.pow_eq_one, one_pow]
  have hu (l : ℕ) : conj (ζ^l) * ζ^l = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hζ]
    simp
  have main (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range N, (p i : ℂ) * (ζ^k)^i = if k = 0 then 1 else t k := by
    have h0 : ζ^k = 1 ↔ k = 0 := by
      constructor
      · contrapose!
        intro h
        exact hz.pow_ne_one_of_pos_of_lt h (by omega)
      · rintro rfl; simp
    have term (j : ℕ) (hj : j ∈ J) :
        ∑ i ∈ range N,
          ((t j * conj (ζ^j)^i) * (ζ^k)^i + (conj (t j) * (ζ^j)^i) * (ζ^k)^i)
          = if j = k then t j * N else 0 := by
      have ⟨h1,h2⟩ := mem_Icc.mp hj
      have h1' : conj (ζ^j) * ζ^k = 1 ↔ j = k := by
        constructor
        · intro h
          have he : ζ^j = ζ^k := mul_left_cancel₀
            (show conj (ζ^j) ≠ 0 from left_ne_zero_of_mul (by rw [hu]; exact one_ne_zero))
            ((hu j).trans h.symm)
          exact hz.pow_inj (by omega) (by omega) he
        · rintro rfl; exact hu _
      have h2' : ζ^j * ζ^k ≠ 1 := by
        rw [← pow_add]
        exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      rw [sum_add_distrib]
      simp only [mul_assoc, ← mul_pow, ← mul_sum]
      rw [ortho _ (by rw [mul_pow, ← map_pow, hpow, hpow, map_one, one_mul]),
        ortho _ (by rw [mul_pow, hpow, hpow, one_mul]), ite_eq_right h2']
      simp only [h1']
      split <;> simp
    simp only [hp, div_mul_eq_mul_div, ← sum_div, add_mul, one_mul, sum_add_distrib]
    rw [ortho _ (hpow k)]
    simp only [h0]
    unfold c
    simp only [map_sum, map_mul, map_pow, starRingEnd_apply, star_star, sum_mul]
    simp only [← sum_add_distrib]
    rw [sum_comm]
    have ht := sum_congr rfl term
    simp only [starRingEnd_apply, star_pow] at ht
    rw [ht]
    simp only [sum_ite_eq', mem_Icc, J]
    by_cases h : k = 0
    · subst k; simp [hN]
    · simp [h, show 1 ≤ k by omega, hk, hN]
  refine ⟨p, ?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    simpa [Complex.ofReal_sum, N] using main 0 (by omega)
  · intro i _
    have hle : ‖c i‖ ≤ 1/4 := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ j ∈ J, (1/5 : ℝ)^j := by
          apply sum_le_sum
          intro j hj
          simp only [t, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, RCLike.norm_conj,
            hζ, one_pow, mul_one, div_pow]
          exact div_le_div_of_nonneg_right (hm j hj) (by positivity)
        _ ≤ 1/4 := by
          unfold J
          rw [← Ico_add_one_right_eq_Icc]
          exact (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
            (by norm_num)).trans (by norm_num)
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hle)).1
    change 1 / (2 * (2 * (n : ℝ) + 1)) ≤ (1 + 2*(c i).re) / N
    have hcast : (N : ℝ) = 2*(n:ℝ)+1 := by simp [N]
    rw [← hcast, show (1:ℝ) / (2 * N) = 1 / 2 / N by ring]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · intro k hk
    obtain ⟨hl,hu'⟩ := mem_Icc.mp hk
    calc
      _ = (∑ i ∈ range N, (p i : ℂ) * (ζ^k)^i) * 5^k := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_pow, ← pow_mul, ← pow_mul ζ k i, mul_comm i k]
        ring
      _ = m k := by rw [main k hu', ite_eq_right (by omega)]; exact div_mul_cancel₀ _ (by norm_num)
end
