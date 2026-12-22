import Mathlib

open Finset in
theorem Conjectures.Goldbach.RoughSmoothDivisorDifferencesWithArbitraryFrozenFactors : (by
  classical
  exact
    ∀ (P S : Finset ℕ) (h : ℕ → ℝ) (a : ℕ → ℂ) (x B : ℝ) (w : ℝ → ℂ),
    S ⊆ P → (∀ i ∈ P, 0 ≤ h i) → (∀ i ∈ S, a i = -1) →
    0 ≤ B → ContDiff ℝ S.card w →
    (∀ y ∈ Set.Icc x (x + ∑ i ∈ P, h i), ‖iteratedDeriv S.card w y‖ ≤ B) →
    ‖∑ T ∈ P.powerset, (∏ i ∈ T, a i) * w (x + ∑ i ∈ T, h i)‖ ≤
      B * (∏ i ∈ S, h i) * ∏ i ∈ P \ S, (1 + ‖a i‖)) := by
  intro P S h a x B w sub hn ha b hw bd
  induction S using Finset.induction_on generalizing P B w with
  | empty =>
    simp only [card_empty,iteratedDeriv_zero] at bd
    rw [prod_empty,mul_one,sdiff_empty,prod_one_add, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun T ht => ?_)
    rw [norm_mul,norm_prod,mul_comm B]
    have inc := mem_powerset.mp ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply bd
    exact ⟨le_add_of_nonneg_right (sum_nonneg fun i hi => hn i (inc hi)),
      by exact add_le_add_right (sum_le_sum_of_subset_of_nonneg inc (fun i hi _ => hn i hi)) _⟩
  | @insert p S hp ih =>
    have pin := sub (mem_insert_self p S)
    have pp := hn p pin
    have inc : S ⊆ P.erase p := fun i hi => mem_erase.mpr
      ⟨by rintro rfl; contradiction,sub (mem_insert_of_mem hi)⟩
    rw [card_insert_of_notMem hp,Nat.cast_succ] at hw
    rw [card_insert_of_notMem hp,iteratedDeriv_succ, ← add_sum_erase _ _ pin] at bd
    let g : ℝ → ℂ := w - (fun t => w (t+h p))
    have low : ContDiff ℝ S.card w := hw.of_le (by simp)
    have tr : ContDiff ℝ S.card (fun t => w (t+h p)) :=
      low.comp (contDiff_id.add contDiff_const)
    have bound (y) (hy : y ∈ Set.Icc x (x + ∑ i ∈ P.erase p, h i)) :
        ‖iteratedDeriv S.card g y‖ ≤ B*h p := by
      unfold g
      rw [iteratedDeriv_sub low.contDiffAt tr.contDiffAt, iteratedDeriv_comp_add_const,
        norm_sub_rev]
      have key := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc y (y+h p))
        (fun t _ => hw.differentiable_iteratedDeriv' S.card t)
        (fun t ht => bd t ⟨hy.1.trans ht.1, by linarith [ht.2,hy.2]⟩)
        (convex_Icc ..) (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      simpa [Real.norm_of_nonneg pp] using key
    have r := ih (P.erase p) (B*h p) g inc (fun i hi => hn i (mem_of_mem_erase hi))
      (fun i hi => ha i (mem_insert_of_mem hi)) (mul_nonneg b pp) (low.sub tr) bound
    have diff : P.erase p \ S = P \ insert p S := by ext; simp; tauto
    rw [diff,mul_assoc B] at r
    rw [prod_insert hp, ← insert_erase pin, sum_powerset_insert (notMem_erase p P),← sum_add_distrib]
    rw [insert_erase pin]
    convert r using 2
    apply sum_congr rfl
    intro T ht
    have nt : p ∉ T := fun h => notMem_erase p P (mem_powerset.mp ht h)
    rw [prod_insert nt, sum_insert nt, ha _ (mem_insert_self ..)]
    simp only [g,Pi.sub_apply, show x+(h p + ∑ i ∈ T, h i) = x+(∑ i ∈ T, h i)+h p by ring]
    ring
