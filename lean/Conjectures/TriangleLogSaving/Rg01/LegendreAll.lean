import Mathlib
import Conjectures.TriangleLogSaving.Rg01.LegPart0
import Conjectures.TriangleLogSaving.Rg01.LegPart1
import Conjectures.TriangleLogSaving.Rg01.LegPart2

namespace Conjectures.TriangleLogSaving.Rg01Aux

lemma legRow_all_ok (i : ℕ) (hi : i < 171) :
    ∀ j < 169,
      (if ¬ ∃ x : ℕ, x < qList.getD i 0 ∧ (x * x) % qList.getD i 0 = (Nat.nth Nat.Prime j) % qList.getD i 0 then (1 : ℕ) else 0) =
      (if (mRows.getD i 0).testBit j then 1 else 0) := by
  have hqmem : qList.getD i 0 ∈ qList := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [qList_len]; exact hi), Option.getD_some]
    exact List.getElem_mem _
  obtain ⟨_, hqlt, hqp, hqodd, _, _⟩ := q_mem_check _ hqmem
  intro j hj
  rw [nth_prime_eq j hj]
  have hchk : ∀ q mask, qList.getD i 0 = q → mRows.getD i 0 = mask →
      (Nat.Prime q → Odd q → q < 16814 → ∀ k < 169,
        (if ¬ ∃ x : ℕ, x < q ∧ (x * x) % q = (primesList.getD k 0) % q then (1 : ℕ) else 0) =
        (if mask.testBit k then 1 else 0)) →
      (if ¬ ∃ x : ℕ, x < qList.getD i 0 ∧ (x * x) % qList.getD i 0 = (primesList.getD j 0) % qList.getD i 0 then (1 : ℕ) else 0) =
      (if (mRows.getD i 0).testBit j then 1 else 0) := by
    rintro q mask rfl rfl hf; exact hf hqp hqodd hqlt j hj
  interval_cases i
  · exact hchk _ _ rfl rfl legRow_0_ok
  · exact hchk _ _ rfl rfl legRow_1_ok
  · exact hchk _ _ rfl rfl legRow_2_ok
  · exact hchk _ _ rfl rfl legRow_3_ok
  · exact hchk _ _ rfl rfl legRow_4_ok
  · exact hchk _ _ rfl rfl legRow_5_ok
  · exact hchk _ _ rfl rfl legRow_6_ok
  · exact hchk _ _ rfl rfl legRow_7_ok
  · exact hchk _ _ rfl rfl legRow_8_ok
  · exact hchk _ _ rfl rfl legRow_9_ok
  · exact hchk _ _ rfl rfl legRow_10_ok
  · exact hchk _ _ rfl rfl legRow_11_ok
  · exact hchk _ _ rfl rfl legRow_12_ok
  · exact hchk _ _ rfl rfl legRow_13_ok
  · exact hchk _ _ rfl rfl legRow_14_ok
  · exact hchk _ _ rfl rfl legRow_15_ok
  · exact hchk _ _ rfl rfl legRow_16_ok
  · exact hchk _ _ rfl rfl legRow_17_ok
  · exact hchk _ _ rfl rfl legRow_18_ok
  · exact hchk _ _ rfl rfl legRow_19_ok
  · exact hchk _ _ rfl rfl legRow_20_ok
  · exact hchk _ _ rfl rfl legRow_21_ok
  · exact hchk _ _ rfl rfl legRow_22_ok
  · exact hchk _ _ rfl rfl legRow_23_ok
  · exact hchk _ _ rfl rfl legRow_24_ok
  · exact hchk _ _ rfl rfl legRow_25_ok
  · exact hchk _ _ rfl rfl legRow_26_ok
  · exact hchk _ _ rfl rfl legRow_27_ok
  · exact hchk _ _ rfl rfl legRow_28_ok
  · exact hchk _ _ rfl rfl legRow_29_ok
  · exact hchk _ _ rfl rfl legRow_30_ok
  · exact hchk _ _ rfl rfl legRow_31_ok
  · exact hchk _ _ rfl rfl legRow_32_ok
  · exact hchk _ _ rfl rfl legRow_33_ok
  · exact hchk _ _ rfl rfl legRow_34_ok
  · exact hchk _ _ rfl rfl legRow_35_ok
  · exact hchk _ _ rfl rfl legRow_36_ok
  · exact hchk _ _ rfl rfl legRow_37_ok
  · exact hchk _ _ rfl rfl legRow_38_ok
  · exact hchk _ _ rfl rfl legRow_39_ok
  · exact hchk _ _ rfl rfl legRow_40_ok
  · exact hchk _ _ rfl rfl legRow_41_ok
  · exact hchk _ _ rfl rfl legRow_42_ok
  · exact hchk _ _ rfl rfl legRow_43_ok
  · exact hchk _ _ rfl rfl legRow_44_ok
  · exact hchk _ _ rfl rfl legRow_45_ok
  · exact hchk _ _ rfl rfl legRow_46_ok
  · exact hchk _ _ rfl rfl legRow_47_ok
  · exact hchk _ _ rfl rfl legRow_48_ok
  · exact hchk _ _ rfl rfl legRow_49_ok
  · exact hchk _ _ rfl rfl legRow_50_ok
  · exact hchk _ _ rfl rfl legRow_51_ok
  · exact hchk _ _ rfl rfl legRow_52_ok
  · exact hchk _ _ rfl rfl legRow_53_ok
  · exact hchk _ _ rfl rfl legRow_54_ok
  · exact hchk _ _ rfl rfl legRow_55_ok
  · exact hchk _ _ rfl rfl legRow_56_ok
  · exact hchk _ _ rfl rfl legRow_57_ok
  · exact hchk _ _ rfl rfl legRow_58_ok
  · exact hchk _ _ rfl rfl legRow_59_ok
  · exact hchk _ _ rfl rfl legRow_60_ok
  · exact hchk _ _ rfl rfl legRow_61_ok
  · exact hchk _ _ rfl rfl legRow_62_ok
  · exact hchk _ _ rfl rfl legRow_63_ok
  · exact hchk _ _ rfl rfl legRow_64_ok
  · exact hchk _ _ rfl rfl legRow_65_ok
  · exact hchk _ _ rfl rfl legRow_66_ok
  · exact hchk _ _ rfl rfl legRow_67_ok
  · exact hchk _ _ rfl rfl legRow_68_ok
  · exact hchk _ _ rfl rfl legRow_69_ok
  · exact hchk _ _ rfl rfl legRow_70_ok
  · exact hchk _ _ rfl rfl legRow_71_ok
  · exact hchk _ _ rfl rfl legRow_72_ok
  · exact hchk _ _ rfl rfl legRow_73_ok
  · exact hchk _ _ rfl rfl legRow_74_ok
  · exact hchk _ _ rfl rfl legRow_75_ok
  · exact hchk _ _ rfl rfl legRow_76_ok
  · exact hchk _ _ rfl rfl legRow_77_ok
  · exact hchk _ _ rfl rfl legRow_78_ok
  · exact hchk _ _ rfl rfl legRow_79_ok
  · exact hchk _ _ rfl rfl legRow_80_ok
  · exact hchk _ _ rfl rfl legRow_81_ok
  · exact hchk _ _ rfl rfl legRow_82_ok
  · exact hchk _ _ rfl rfl legRow_83_ok
  · exact hchk _ _ rfl rfl legRow_84_ok
  · exact hchk _ _ rfl rfl legRow_85_ok
  · exact hchk _ _ rfl rfl legRow_86_ok
  · exact hchk _ _ rfl rfl legRow_87_ok
  · exact hchk _ _ rfl rfl legRow_88_ok
  · exact hchk _ _ rfl rfl legRow_89_ok
  · exact hchk _ _ rfl rfl legRow_90_ok
  · exact hchk _ _ rfl rfl legRow_91_ok
  · exact hchk _ _ rfl rfl legRow_92_ok
  · exact hchk _ _ rfl rfl legRow_93_ok
  · exact hchk _ _ rfl rfl legRow_94_ok
  · exact hchk _ _ rfl rfl legRow_95_ok
  · exact hchk _ _ rfl rfl legRow_96_ok
  · exact hchk _ _ rfl rfl legRow_97_ok
  · exact hchk _ _ rfl rfl legRow_98_ok
  · exact hchk _ _ rfl rfl legRow_99_ok
  · exact hchk _ _ rfl rfl legRow_100_ok
  · exact hchk _ _ rfl rfl legRow_101_ok
  · exact hchk _ _ rfl rfl legRow_102_ok
  · exact hchk _ _ rfl rfl legRow_103_ok
  · exact hchk _ _ rfl rfl legRow_104_ok
  · exact hchk _ _ rfl rfl legRow_105_ok
  · exact hchk _ _ rfl rfl legRow_106_ok
  · exact hchk _ _ rfl rfl legRow_107_ok
  · exact hchk _ _ rfl rfl legRow_108_ok
  · exact hchk _ _ rfl rfl legRow_109_ok
  · exact hchk _ _ rfl rfl legRow_110_ok
  · exact hchk _ _ rfl rfl legRow_111_ok
  · exact hchk _ _ rfl rfl legRow_112_ok
  · exact hchk _ _ rfl rfl legRow_113_ok
  · exact hchk _ _ rfl rfl legRow_114_ok
  · exact hchk _ _ rfl rfl legRow_115_ok
  · exact hchk _ _ rfl rfl legRow_116_ok
  · exact hchk _ _ rfl rfl legRow_117_ok
  · exact hchk _ _ rfl rfl legRow_118_ok
  · exact hchk _ _ rfl rfl legRow_119_ok
  · exact hchk _ _ rfl rfl legRow_120_ok
  · exact hchk _ _ rfl rfl legRow_121_ok
  · exact hchk _ _ rfl rfl legRow_122_ok
  · exact hchk _ _ rfl rfl legRow_123_ok
  · exact hchk _ _ rfl rfl legRow_124_ok
  · exact hchk _ _ rfl rfl legRow_125_ok
  · exact hchk _ _ rfl rfl legRow_126_ok
  · exact hchk _ _ rfl rfl legRow_127_ok
  · exact hchk _ _ rfl rfl legRow_128_ok
  · exact hchk _ _ rfl rfl legRow_129_ok
  · exact hchk _ _ rfl rfl legRow_130_ok
  · exact hchk _ _ rfl rfl legRow_131_ok
  · exact hchk _ _ rfl rfl legRow_132_ok
  · exact hchk _ _ rfl rfl legRow_133_ok
  · exact hchk _ _ rfl rfl legRow_134_ok
  · exact hchk _ _ rfl rfl legRow_135_ok
  · exact hchk _ _ rfl rfl legRow_136_ok
  · exact hchk _ _ rfl rfl legRow_137_ok
  · exact hchk _ _ rfl rfl legRow_138_ok
  · exact hchk _ _ rfl rfl legRow_139_ok
  · exact hchk _ _ rfl rfl legRow_140_ok
  · exact hchk _ _ rfl rfl legRow_141_ok
  · exact hchk _ _ rfl rfl legRow_142_ok
  · exact hchk _ _ rfl rfl legRow_143_ok
  · exact hchk _ _ rfl rfl legRow_144_ok
  · exact hchk _ _ rfl rfl legRow_145_ok
  · exact hchk _ _ rfl rfl legRow_146_ok
  · exact hchk _ _ rfl rfl legRow_147_ok
  · exact hchk _ _ rfl rfl legRow_148_ok
  · exact hchk _ _ rfl rfl legRow_149_ok
  · exact hchk _ _ rfl rfl legRow_150_ok
  · exact hchk _ _ rfl rfl legRow_151_ok
  · exact hchk _ _ rfl rfl legRow_152_ok
  · exact hchk _ _ rfl rfl legRow_153_ok
  · exact hchk _ _ rfl rfl legRow_154_ok
  · exact hchk _ _ rfl rfl legRow_155_ok
  · exact hchk _ _ rfl rfl legRow_156_ok
  · exact hchk _ _ rfl rfl legRow_157_ok
  · exact hchk _ _ rfl rfl legRow_158_ok
  · exact hchk _ _ rfl rfl legRow_159_ok
  · exact hchk _ _ rfl rfl legRow_160_ok
  · exact hchk _ _ rfl rfl legRow_161_ok
  · exact hchk _ _ rfl rfl legRow_162_ok
  · exact hchk _ _ rfl rfl legRow_163_ok
  · exact hchk _ _ rfl rfl legRow_164_ok
  · exact hchk _ _ rfl rfl legRow_165_ok
  · exact hchk _ _ rfl rfl legRow_166_ok
  · exact hchk _ _ rfl rfl legRow_167_ok
  · exact hchk _ _ rfl rfl legRow_168_ok
  · exact hchk _ _ rfl rfl legRow_169_ok
  · exact hchk _ _ rfl rfl legRow_170_ok

end Conjectures.TriangleLogSaving.Rg01Aux
