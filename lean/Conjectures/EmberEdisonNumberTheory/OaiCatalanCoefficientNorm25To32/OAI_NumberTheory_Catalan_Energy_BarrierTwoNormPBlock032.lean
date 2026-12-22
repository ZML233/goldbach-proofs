import Conjectures.EmberEdisonNumberTheory.OaiCatalanConjugateCoefficientFormula.OAI_NumberTheory_Catalan_Energy_BarrierTwoNormPFormula

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTwoNormPBlock032.lean
-/

namespace OAI.InternalCatalan

noncomputable section
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_25 :
    barrierP2MainBase ^ 25 = barrierComplex (75688793592679026371346901172919650824411837641616700899943 / 888178419700125232338905334472656250000000000000000000000000) (-398357199474011520022649024243831986372330017928373149657 / 3552713678800500929355621337890625000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 25 (75688793592679026371346901172919650824411837641616700899943) (-99589299868502880005662256060957996593082504482093287414250) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_25 :
    barrierP2 25 ^ 2 / 25 < (1416 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 25 (by norm_num), barrierP2_exact_power_25]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_26 :
    barrierP2MainBase ^ 26 = barrierComplex (24646381222387280007843297620997491185370448296638640225976189 / 222044604925031308084726333618164062500000000000000000000000000) (755893431467030491263977769018474288398691252724184779822957 / 11102230246251565404236316680908203125000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 26 (24646381222387280007843297620997491185370448296638640225976189) (15117868629340609825279555380369485767973825054483695596459140) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_26 :
    barrierP2 26 ^ 2 / 26 < (35 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 26 (by norm_num), barrierP2_exact_power_26]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_27 :
    barrierP2MainBase ^ 27 = barrierComplex (-2910243016633432819633901892202039429370459451708561261988149853 / 55511151231257827021181583404541015625000000000000000000000000000) (601637865962390842778538822657792114529860108448001225069308369 / 5551115123125782702118158340454101562500000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 27 (-2910243016633432819633901892202039429370459451708561261988149853) (6016378659623908427785388226577921145298601084480012250693083690) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_27 :
    barrierP2 27 ^ 2 / 27 < (1122 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 27 (by norm_num), barrierP2_exact_power_27]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_28 :
    barrierP2MainBase ^ 28 = barrierComplex (-1450702681096067893242219035633568770294198816819699726685136695319 / 13877787807814456755295395851135253906250000000000000000000000000000) (-13274479616358491366918337649879422060333446223748220212283338533 / 346944695195361418882384896278381347656250000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 28 (-1450702681096067893242219035633568770294198816819699726685136695319) (-530979184654339654676733505995176882413337848949928808491333541320) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_28 :
    barrierP2 28 ^ 2 / 28 < (1398 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 28 (by norm_num), barrierP2_exact_power_28]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_29 :
    barrierP2MainBase ^ 29 = barrierComplex (88759050805288559031077668559318601238301132471630532239248570511263 / 3469446951953614188823848962783813476562500000000000000000000000000000) (-34587413789914542750327524883360988546317249839437929973288211137373 / 346944695195361418882384896278381347656250000000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 29 (88759050805288559031077668559318601238301132471630532239248570511263) (-345874137899145427503275248833609885463172498394379299732882111373730) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_29 :
    barrierP2 29 ^ 2 / 29 < (550 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 29 (by norm_num), barrierP2_exact_power_29]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_30 :
    barrierP2MainBase ^ 30 = barrierComplex (81592509885325085183468093608594601485010600677554741180065602737716949 / 867361737988403547205962240695953369140625000000000000000000000000000000) (124594765135360237445725330454702509191562930054042985211708826559947 / 8673617379884035472059622406959533691406250000000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 30 (81592509885325085183468093608594601485010600677554741180065602737716949) (12459476513536023744572533045470250919156293005404298521170882655994700) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_30 :
    barrierP2 30 ^ 2 / 30 < (1356 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 30 (by norm_num), barrierP2_exact_power_30]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_31 :
    barrierP2MainBase ^ 31 = barrierComplex (-989051870750808502031916447460481877250703575659229612727794147911291173 / 216840434497100886801490560173988342285156250000000000000000000000000000000) (1905284523343609813832282979002257411269303289496188933740201893076277637 / 21684043449710088680149056017398834228515625000000000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 31 (-989051870750808502031916447460481877250703575659229612727794147911291173) (19052845233436098138322829790022574112693032894961889337402018930762776370) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_31 :
    barrierP2 31 ^ 2 / 31 < (577 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 31 (by norm_num), barrierP2_exact_power_31]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_exact_power_32 :
    barrierP2MainBase ^ 32 = barrierComplex (-4404902596717571167360984929996783129096163748081396828695203619477398262079 / 54210108624275221700372640043497085571289062500000000000000000000000000000000) (658542219051075942856513444545651165075868544320314511977668066837334021 / 169406589450860067813664500135928392410278320312500000000000000000000000000) := by
  rw [barrierP2_power_of_gaussian 32 (-4404902596717571167360984929996783129096163748081396828695203619477398262079) (210733510096344301714084302254608372824277934182500643832853781387946886720) (by decide +kernel)]
  apply Complex.ext <;> norm_num [barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_term_32 :
    barrierP2 32 ^ 2 / 32 < (69 / 1000000000 : ℝ) := by
  rw [barrierP2_eq_coefficientFormula 32 (by norm_num), barrierP2_exact_power_32]
  norm_num [barrierP2CoefficientFormula, barrierFiniteCoeff,
    barrierP2Finite, barrierAxisPhase, barrierComplex]

set_option maxRecDepth 4096 in
theorem barrierP2_norm_block_32 :
    (∑ k ∈ Finset.range 8,
      barrierP2 (24 + k + 1) ^ 2 / ((24 + k + 1 : ℕ) : ℝ)) ≤
      (6523 / 1000000000 : ℝ) := by
  have h := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (0 : ℝ)) barrierP2_norm_term_25.le) barrierP2_norm_term_26.le) barrierP2_norm_term_27.le) barrierP2_norm_term_28.le) barrierP2_norm_term_29.le) barrierP2_norm_term_30.le) barrierP2_norm_term_31.le) barrierP2_norm_term_32.le)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

end

end OAI.InternalCatalan
