import QuarterUnique
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- It suffices to pay the entire model mass on omitted rows.
    This holds for arbitrary subsets, including cutoffs depending on N. -/
theorem truncate_energy (T U : Finset ℕ) (hu : U ⊆ T)
    (a b : ℕ → ℝ) (ha : ∀ d ∈ T, 0 ≤ a d) (hb : ∀ d ∈ T, 0 < b d) :
    energy T a b ≤ energy U a b + ∑ d ∈ T \ U, b d := by
  unfold energy
  rw [← sum_sdiff hu, add_comm]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro d hd
  have ht := (mem_sdiff.mp hd).1
  have h := hb d ht
  have hx : max (b d - a d) 0 ≤ b d :=
    max_le (sub_le_self _ (ha d ht)) h.le
  rw [div_le_iff₀ h, ← sq]
  exact pow_le_pow_left₀ (le_max_right _ _) hx _

theorem truncated_deficit (S : BoundingSieve) (N D : ℕ)
    (hm : 0 < S.totalMass) (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (U : Finset ℕ) :
    let w := lowerRosserWeight S.prodPrimes D
    let T := S.prodPrimes.divisors.filter fun d => loss w d ≠ 0
    let a := fun d => loss w d * row S N d
    let b := fun d => loss w d * canonical S d
    U ⊆ T →
    energy U a b + ∑ d ∈ T \ U, b d ≤
      0.17^2 * (canonical S 1 - S.totalMass * S.mainSum w) →
    deficitBound S N D := by
  intro w T a b hu he
  have hw := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero hd
  have hl : ∀ d ∈ T, 0 < loss w d := by
    intro d ht
    obtain ⟨h,hne⟩ := mem_filter.mp ht
    exact lt_of_le_of_ne (sub_nonneg.mpr (hw d (Nat.dvd_of_mem_divisors h))) (Ne.symm hne)
  refine le_trans (truncate_energy T U hu a b ?_ ?_) he
  · exact fun d h => mul_nonneg (hl d h).le (sum_nonneg fun _ _ => S.weights_nonneg _)
  · exact fun d h => mul_pos (hl d h) (canonical_pos S hm (mem_filter.mp h).1)
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.truncated_deficit
