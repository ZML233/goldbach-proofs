import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.Marks

namespace AxisProof

open Finset Polynomial OddCarrier OddGoldbach OddGoldbach.Pattern
open OddGoldbach.Pattern.Degree OddGoldbach.Pattern.Degree.Assembly DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

private lemma kernel_bound {n y : ℕ} {c : ℝ} (hc : 0 < c) (h F : Poly)
    (hF : F ∈ rawSet y n) :
    |Assembly.lift y n (kernel n c h) F| ≤ (2 : ℝ)^(n/(y+1)) := by
  have hs : ∀ S, |scalar (normDeg n) (φ c) S| ≤ 1 := by
    intro S
    simpa only [scalar, OddGoldbach.Pattern.sign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      using φ_bound c hc (mass (normDeg n) S)
  have hk : Assembly.Bounded y n (kernel n c h) 1 := twist_bounded hs y n h
  simpa only [mul_one] using lift_le hk (by norm_num) (le_refl (n/(y+1))) hF

private lemma lift_eq_B {n y : ℕ} (c : ℝ) {a : 𝓚} {h F : Poly}
    (hm : F ∈ monics n) (hr : OddGoldbach.rough y F)
    (hs : Squarefree (F * dswG a h F)) :
    Assembly.lift y n (kernel n c h) F = B n c (EmptyPair.typ F) := by
  obtain ⟨hrel, hsq, _⟩ := squarefree_mul_iff.mp hs
  have hcop : IsCoprime h F := by
    obtain ⟨u, v, huv⟩ := hrel.isCoprime
    change u * F + v * (C a * F + h) = 1 at huv
    exact ⟨v, u + v * C a, by linear_combination huv⟩
  obtain ⟨hmon, hdeg⟩ := mem_monics.mp hm
  have hmodel : F ∈ modelSet y n :=
    mem_modelSet.mpr ⟨hmon, hdeg, hr,
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mp hsq⟩
  rw [B_typ n c F hsq hmon.ne_zero]
  exact twist_lift y n h (scalar (normDeg n) (φ c)) F hmodel hcop

theorem lift_bound {n y : ℕ} {c : ℝ} (hc : 0 < c) {a : 𝓚} (ha : a ≠ 0)
    {h : Poly} (ht : h - C (1-a) * X^n ∈ vectors n) :
    |rawB n y c a h - ∑ v ∈ range (n+1), row n y c a h v| ≤ badCap n y a h := by
  have hrows : (∑ v ∈ range (n+1), row n y c a h v) =
      ∑ F ∈ monics n, if OddGoldbach.rough y F then
        Assembly.lift y n (kernel n c h) F * response y a h F else 0 := by
    rw [← sum_filter]
    exact (grade_lift y n (kernel n c h) (response y a h)).symm
  have hcap : badCap n y a h =
      ∑ F ∈ monics n, if OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧
        ¬ Squarefree (F * dswG a h F) then (2 : ℝ)^(n/(y+1)) else 0 := by
    rw [badCap, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [rawB, hrows, ← sum_sub_distrib, hcap]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun F hF => ?_)
  rw [DswRoughEmpty.dswRough_iff, rough_mult, response]
  by_cases hr : OddGoldbach.rough y F
  · by_cases hg : OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, ite_eq_left hg]
      by_cases hs : Squarefree (F * dswG a h F)
      · simp [hs, hr, hg, lift_eq_B c hF hr hs]
      · simp only [hs, hr, hg, false_and, not_false_eq_true, and_self, ite_false, ite_true,
          zero_sub, abs_neg, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (mu_le _)).trans
          (kernel_bound (n := n) (y := y) hc h F (mem_filter.mpr ⟨hF, hr⟩))
    · simp [hg]
  · simp [hr]

end AxisProof
