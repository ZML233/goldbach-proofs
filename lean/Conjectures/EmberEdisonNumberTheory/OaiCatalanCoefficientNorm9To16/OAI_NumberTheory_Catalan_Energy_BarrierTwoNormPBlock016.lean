import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPBlock016.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_9 :
    barrierP2MainBase ^ 9 = barrierComplex (1472003541758822774663 / 3814697265625000000000) (117528109215093043967 / 381469726562500000000) := by
  rw [barrierP2_power_of_gaussian 9 (1472003541758822774663) (1175281092150930439670) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_9 :
    barrierP2 9 ^ 2 / 9 < (106660 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 9 (by norm_num), barrierP2_exact_power_9]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_10 :
    barrierP2MainBase ^ 10 = barrierComplex (-236458569734261077306851 / 953674316406250000000000) (3655922797240006382849 / 9536743164062500000000) := by
  rw [barrierP2_power_of_gaussian 10 (-236458569734261077306851) (365592279724000638284900) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_10 :
    barrierP2 10 ^ 2 / 10 < (490838 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 10 (by norm_num), barrierP2_exact_power_10]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_11 :
    barrierP2MainBase ^ 11 = barrierComplex (-89524771440408151583584573 / 238418579101562500000000000) (-4597684860522803310002303 / 23841857910156250000000000) := by
  rw [barrierP2_power_of_gaussian 11 (-89524771440408151583584573) (-45976848605228033100023030) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_11 :
    barrierP2 11 ^ 2 / 11 < (59971 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 11 (by norm_num), barrierP2_exact_power_11]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_12 :
    barrierP2MainBase ^ 12 = barrierComplex (8515605436073060126582851721 / 59604644775390625000000000000) (-541204123730352990638124537 / 1490116119384765625000000000) := by
  rw [barrierP2_power_of_gaussian 12 (8515605436073060126582851721) (-21648164949214119625524981480) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_12 :
    barrierP2 12 ^ 2 / 12 < (962373 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 12 (by norm_num), barrierP2_exact_power_12]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_13 :
    barrierP2MainBase ^ 13 = barrierComplex (5174936863348927896782151329983 / 14901161193847656250000000000000) (146068145646487907772698132179 / 1490116119384765625000000000000) := by
  rw [barrierP2_power_of_gaussian 13 (5174936863348927896782151329983) (1460681456464879077726981321790) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_13 :
    barrierP2 13 ^ 2 / 13 < (33139 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 13 (by norm_num), barrierP2_exact_power_13]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_14 :
    barrierP2MainBase ^ 14 = barrierComplex (-216933187129896846251216223422091 / 3725290298461914062500000000000000) (61191557603447281752380768814863 / 186264514923095703125000000000000) := by
  rw [barrierP2_power_of_gaussian 14 (-216933187129896846251216223422091) (1223831152068945635047615376297260) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_14 :
    barrierP2 14 ^ 2 / 14 < (174740 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 14 (by norm_num), barrierP2_exact_power_14]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_15 :
    barrierP2MainBase ^ 15 = barrierComplex (-286470628279845123524729509687077893 / 931322574615478515625000000000000000) (-434930330845810500633691554644879 / 18626451492309570312500000000000000) := by
  rw [barrierP2_power_of_gaussian 15 (-286470628279845123524729509687077893) (-21746516542290525031684577732243950) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_15 :
    barrierP2 15 ^ 2 / 15 < (18967 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 15 (by norm_num), barrierP2_exact_power_15]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_16 :
    barrierP2MainBase ^ 16 = barrierComplex (-1587125645709617083781325844386683039 / 232830643653869628906250000000000000000) (-414927589905231628040103328224184539 / 1455191522836685180664062500000000000) := by
  rw [barrierP2_power_of_gaussian 16 (-1587125645709617083781325844386683039) (-66388414384837060486416532515869526240) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_16 :
    barrierP2 16 ^ 2 / 16 < (297779 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 16 (by norm_num), barrierP2_exact_power_16]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_block_16 :
    (∑ k ∈ Finset.range 8,
      barrierP2 (8 + k + 1) ^ 2 / ((8 + k + 1 : ℕ) : ℝ)) ≤
      (2144467 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierP2_norm_term_9.le) barrierP2_norm_term_10.le) barrierP2_norm_term_11.le) barrierP2_norm_term_12.le) barrierP2_norm_term_13.le) barrierP2_norm_term_14.le) barrierP2_norm_term_15.le) barrierP2_norm_term_16.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
