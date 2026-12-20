import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisQuarticCyclotomicNonresidue
import Conjectures.EmberEdisonNumberTheory.OeisQuarticHeilbronnWitness.Witness
import Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/norm_euclidean_real_cyclic_quartic.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisQuarticSmallPrimeConductorCases : (∀ (m : ℕ), m ∈ ({97, 137, 193, 233, 241, 257} : Finset ℕ) →
    ∀ (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {m} ℚ L]
      (K : IntermediateField ℚ L), Module.finrank ℚ K = 4 →
      ¬ QuarticWitness.IsNormEuclidean K) := by
  intro m hm L _ _ _ K hK
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · refine Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion 97 (by norm_num) L K hK 8 22 2 3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨85, -7, by norm_num⟩
    all_goals decide
  · refine Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion 137 (by norm_num) L K hK 8 123 3 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨120, -7, by norm_num⟩
    all_goals decide
  · refine Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion 193 (by norm_num) L K hK 6 138 2 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨161, -5, by norm_num⟩
    all_goals decide
  · refine Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion 233 (by norm_num) L K hK 16 63 7 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨102, -7, by norm_num⟩
    all_goals decide
  · refine Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion 241 (by norm_num) L K hK 4 15 3 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨181, -3, by norm_num⟩
    all_goals decide
  · refine Conjectures.EmberEdisonNumberTheory.OeisQuarticPrimeConductorCriterion 257 (by norm_num) L K hK 27 222 3 5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨238, -25, by norm_num⟩
    all_goals decide
