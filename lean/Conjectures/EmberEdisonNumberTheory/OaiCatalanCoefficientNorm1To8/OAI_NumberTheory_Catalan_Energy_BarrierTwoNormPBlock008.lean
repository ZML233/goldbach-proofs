import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPBlock008.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_1 :
    barrierP2MainBase ^ 1 = barrierComplex (23 / 250) (23 / 25) := by
  rw [barrierP2_power_of_gaussian 1 (23) (230) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_1 :
    barrierP2 1 ^ 2 / 1 < (32841741 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 1 (by norm_num), barrierP2_exact_power_1]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_2 :
    barrierP2MainBase ^ 2 = barrierComplex (-52371 / 62500) (529 / 3125) := by
  rw [barrierP2_power_of_gaussian 2 (-52371) (10580) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_2 :
    barrierP2 2 ^ 2 / 2 < (17124183 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 2 (by norm_num), barrierP2_exact_power_2]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_3 :
    barrierP2MainBase ^ 3 = barrierComplex (-3637933 / 15625000) (-1180199 / 1562500) := by
  rw [barrierP2_power_of_gaussian 3 (-3637933) (-11801990) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_3 :
    barrierP2 3 ^ 2 / 3 < (1386970 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 3 (by norm_num), barrierP2_exact_power_3]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_4 :
    barrierP2MainBase ^ 4 = barrierComplex (2630785241 / 3906250000) (-27704259 / 97656250) := by
  rw [barrierP2_power_of_gaussian 4 (2630785241) (-1108170360) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_4 :
    barrierP2 4 ^ 2 / 4 < (7952514 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 4 (by norm_num), barrierP2_exact_power_4]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_5 :
    barrierP2MainBase ^ 5 = barrierComplex (315387243343 / 976562500000) (11591853743 / 19531250000) := by
  rw [barrierP2_power_of_gaussian 5 (315387243343) (579592687150) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_5 :
    barrierP2 5 ^ 2 / 5 < (334056 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 5 (by norm_num), barrierP2_exact_power_5]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_6 :
    barrierP2MainBase ^ 6 = barrierComplex (-126052411447611 / 244140625000000) (4293484888667 / 12207031250000) := by
  rw [barrierP2_power_of_gaussian 6 (-126052411447611) (85869697773340) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_6 :
    barrierP2 6 ^ 2 / 6 < (1082946 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 6 (by norm_num), barrierP2_exact_power_6]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_7 :
    barrierP2MainBase ^ 7 = barrierComplex (-22649235951163253 / 61035156250000000) (-2701705158416371 / 6103515625000000) := by
  rw [barrierP2_power_of_gaussian 7 (-22649235951163253) (-27017051584163710) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_7 :
    barrierP2 7 ^ 2 / 7 < (202802 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 7 (by norm_num), barrierP2_exact_power_7]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_8 :
    barrierP2MainBase ^ 8 = barrierComplex (5692989437480898481 / 15258789062500000000) (-72883955690041419 / 190734863281250000) := by
  rw [barrierP2_power_of_gaussian 8 (5692989437480898481) (-5830716455203313520) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_8 :
    barrierP2 8 ^ 2 / 8 < (3030164 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 8 (by norm_num), barrierP2_exact_power_8]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_block_8 :
    (∑ k ∈ Finset.range 8,
      barrierP2 (0 + k + 1) ^ 2 / ((0 + k + 1 : ℕ) : ℝ)) ≤
      (63955376 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierP2_norm_term_1.le) barrierP2_norm_term_2.le) barrierP2_norm_term_3.le) barrierP2_norm_term_4.le) barrierP2_norm_term_5.le) barrierP2_norm_term_6.le) barrierP2_norm_term_7.le) barrierP2_norm_term_8.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
