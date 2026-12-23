import Conjectures.TriangleLogSaving.Bi02.Defs

noncomputable section
namespace VariationBI
open scoped Classical
open MeasureTheory Set

/-! The gap in the possible weights is crucial: an L² estimate then controls
the total variation without losing a factor of sqrt N. -/

private lemma logTwo_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log 2 ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)

private lemma mangoldt_gap (n : ℕ) :
    ArithmeticFunction.vonMangoldt n = 0 ∨
      Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split
  next h => exact Or.inr (logTwo_le (Nat.minFac_prime h.ne_one).two_le)
  next => exact Or.inl rfl

private lemma excess_gap (n : ℕ) (hn : 2 ≤ n) :
    Real.log n - ArithmeticFunction.vonMangoldt n = 0 ∨
      Real.log 2 ≤ Real.log n - ArithmeticFunction.vonMangoldt n := by
  by_cases hp : n.Prime
  · left
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
  right
  rw [ArithmeticFunction.vonMangoldt_apply]
  split
  next h =>
    have hfac : 2 ≤ n.minFac := (Nat.minFac_prime h.ne_one).two_le
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hprod : 2 * n.minFac ≤ n :=
      (Nat.mul_le_mul_right _ hfac).trans (by simpa [sq] using hsq)
    have hf : (0:ℝ) < n.minFac := by exact_mod_cast (show 0 < n.minFac by omega)
    rw [le_sub_iff_add_le, ← Real.log_mul (by norm_num) hf.ne']
    apply Real.log_le_log (by positivity)
    exact_mod_cast hprod
  next => simpa using logTwo_le hn

private lemma sum_gap (s : Finset ℕ) (hs : ∀ n ∈ s, 2 ≤ n) :
    (∑ n ∈ s, Real.log (n : ℝ)) = 0 ∨ Real.log 2 ≤ ∑ n ∈ s, Real.log (n : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact Or.inl (by simp)
  right
  exact (logTwo_le (hs p hp)).trans (Finset.single_le_sum (f := fun n : ℕ => Real.log (n : ℝ))
    (fun n hn => (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (logTwo_le (hs n hn))) hp)

theorem gapBI (P : ℕ → Bool) (n : ℕ) :
    Real.log 2 * |delta P n| ≤ (delta P n)^2 := by
  let S := (Finset.Icc 2 n).filter fun p => P p ∧
    ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0
  have hw : weight P n = ∑ p ∈ S, Real.log (p : ℝ) := by
    unfold weight S
    rw [Finset.sum_filter]
  have hs : ∀ p ∈ S, 2 ≤ p :=
    fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hgap : delta P n = 0 ∨ Real.log 2 ≤ |delta P n| := by
    unfold delta
    rw [hw]
    rcases S.eq_empty_or_nonempty with hempty | ⟨p,hp⟩
    · rw [hempty, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg
        ArithmeticFunction.vonMangoldt_nonneg]
      simpa using mangoldt_gap n
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hp).2.2
    obtain ⟨hkn,hpow⟩ := Finset.mem_filter.mp hk
    have hM : ArithmeticFunction.vonMangoldt n = ArithmeticFunction.vonMangoldt p :=
      hpow ▸ ArithmeticFunction.vonMangoldt_apply_pow
        (n := p) (k := k) (Nat.ne_of_gt (Finset.mem_Icc.mp hkn).1)
    rw [← Finset.add_sum_erase _ _ hp, hM, add_sub_right_comm]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases excess_gap p (hs p hp) with he | he <;>
      rcases sum_gap (S.erase p) (fun q hq => hs q (Finset.mem_of_mem_erase hq)) with hr | hr
    · left
      rw [he, hr, add_zero]
    all_goals right; exact le_trans (by linarith) (le_abs_self _)
  rcases hgap with hz | hh
  · simp [hz]
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

end VariationBI
end
