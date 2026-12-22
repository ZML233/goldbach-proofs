import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPBlock024.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_17 :
    barrierP2MainBase ^ 17 = barrierComplex (15232831418661202718948831984229097325303 / 58207660913467407226562500000000000000000) (-189197242936446432045728519207393620249 / 5820766091346740722656250000000000000000) := by
  rw [barrierP2_power_of_gaussian 17 (15232831418661202718948831984229097325303) (-1891972429364464320457285192073936202490) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_17 :
    barrierP2 17 ^ 2 / 17 < (10260 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 17 (by norm_num), barrierP2_exact_power_17]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_18 :
    barrierP2MainBase ^ 18 = barrierComplex (785508781383034456240998729814274565054669 / 14551915228366851806640625000000000000000000) (173001793020834697299385689847749592608121 / 727595761418342590332031250000000000000000) := by
  rw [barrierP2_power_of_gaussian 18 (785508781383034456240998729814274565054669) (3460035860416693945987713796954991852162420) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_18 :
    barrierP2 18 ^ 2 / 18 < (48895 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 18 (by norm_num), barrierP2_exact_power_18]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_19 :
    barrierP2MainBase ^ 19 = barrierComplex (-777741545924029815083631202513919811001099213 / 3637978807091712951660156250000000000000000000) (26024784450768188569314712518724796256230953 / 363797880709171295166015625000000000000000000) := by
  rw [barrierP2_power_of_gaussian 19 (-777741545924029815083631202513919811001099213) (260247844507681885693147125187247962562309530) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_19 :
    barrierP2 19 ^ 2 / 19 < (6325 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 19 (by norm_num), barrierP2_exact_power_19]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_20 :
    barrierP2MainBase ^ 20 = barrierComplex (-77745059793019519456347356450887187042356473799 / 909494701772928237915039062500000000000000000000) (-864474275694250870491463963494474266956598499 / 4547473508864641189575195312500000000000000000) := by
  rw [barrierP2_power_of_gaussian 20 (-77745059793019519456347356450887187042356473799) (-172894855138850174098292792698894853391319699800) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_20 :
    barrierP2 20 ^ 2 / 20 < (82159 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 20 (by norm_num), barrierP2_exact_power_20]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_21 :
    barrierP2MainBase ^ 21 = barrierComplex (37977680306696091095111353122375410978029332056623 / 227373675443232059478759765625000000000000000000000) (-2185794542058804347922062621577863464774234206917 / 22737367544323205947875976562500000000000000000000) := by
  rw [barrierP2_power_of_gaussian 21 (37977680306696091095111353122375410978029332056623) (-21857945420588043479220626215778634647742342069170) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_21 :
    barrierP2 21 ^ 2 / 21 < (3715 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 21 (by norm_num), barrierP2_exact_power_21]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_22 :
    barrierP2MainBase ^ 22 = barrierComplex (5900814093789260095408305151443720421475413313211429 / 56843418860808014869689941406250000000000000000000000) (411606686293328797592676840759171796402433625271619 / 2842170943040400743484497070312500000000000000000000) := by
  rw [barrierP2_power_of_gaussian 22 (5900814093789260095408305151443720421475413313211429) (8232133725866575951853536815183435928048672505432380) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_22 :
    barrierP2 22 ^ 2 / 22 < (7755 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 22 (by norm_num), barrierP2_exact_power_22]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_23 :
    barrierP2MainBase ^ 23 = barrierComplex (-1757672032792159486731922449008984693757260170045584533 / 14210854715202003717422485351562500000000000000000000000) (154652631726646106883654153158127472328446452966357341 / 1421085471520200371742248535156250000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 23 (-1757672032792159486731922449008984693757260170045584533) (1546526317266461068836541531581274723284464529663573410) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_23 :
    barrierP2 23 ^ 2 / 23 < (2457 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 23 (by norm_num), barrierP2_exact_power_23]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_24 :
    barrierP2MainBase ^ 24 = barrierComplex (-396127509725505714027238768590899834311843825733670328559 / 3552713678800500929355621337890625000000000000000000000000) (-4608680778063350967063771350571214511607839436602778177 / 44408920985006261616945266723632812500000000000000000000) := by
  rw [barrierP2_power_of_gaussian 24 (-396127509725505714027238768590899834311843825733670328559) (-368694462245068077365101708045697160928627154928222254160) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_24 :
    barrierP2 24 ^ 2 / 24 < (16454 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 24 (by norm_num), barrierP2_exact_power_24]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_block_24 :
    (∑ k ∈ Finset.range 8,
      barrierP2 (16 + k + 1) ^ 2 / ((16 + k + 1 : ℕ) : ℝ)) ≤
      (178020 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierP2_norm_term_17.le) barrierP2_norm_term_18.le) barrierP2_norm_term_19.le) barrierP2_norm_term_20.le) barrierP2_norm_term_21.le) barrierP2_norm_term_22.le) barrierP2_norm_term_23.le) barrierP2_norm_term_24.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
