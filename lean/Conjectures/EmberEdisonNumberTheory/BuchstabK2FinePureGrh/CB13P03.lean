import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk13

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem b_58 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 58).take 1) [] = true := by decide +kernel
private theorem b_59 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 59).take 1) [] = true := by decide +kernel
private theorem b_60 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 60).take 1) [] = true := by decide +kernel
private theorem b_61 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 61).take 1) [] = true := by decide +kernel
private theorem b_62 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 62).take 1) [] = true := by decide +kernel
private theorem b_63 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 63).take 1) [] = true := by decide +kernel
private theorem b_64 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 64).take 1) [] = true := by decide +kernel
private theorem b_65 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 65).take 1) [] = true := by decide +kernel
private theorem b_66 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 66).take 1) [] = true := by decide +kernel
private theorem b_67 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 67).take 1) [] = true := by decide +kernel
private theorem b_68 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 68).take 1) [] = true := by decide +kernel
private theorem b_69 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 69).take 1) [] = true := by decide +kernel
private theorem b_70 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 70).take 1) [] = true := by decide +kernel
private theorem b_71 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 71).take 1) [] = true := by decide +kernel
private theorem b_72 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 72).take 1) [] = true := by decide +kernel
private theorem b_73 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 73).take 1) [] = true := by decide +kernel
private theorem b_74 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 74).take 1) [] = true := by decide +kernel
private theorem b_75 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 75).take 1) [] = true := by decide +kernel
private theorem b_76 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 76).take 1) [] = true := by decide +kernel
private theorem b_77 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 77).take 1) [] = true := by decide +kernel
private theorem b_78 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 78).take 1) [] = true := by decide +kernel
private theorem b_79 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 79).take 1) [] = true := by decide +kernel
private theorem b_80 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 80).take 1) [] = true := by decide +kernel
private theorem b_81 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 81).take 1) [] = true := by decide +kernel
private theorem b_82 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 82).take 1) [] = true := by decide +kernel
private theorem b_83 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 83).take 1) [] = true := by decide +kernel
private theorem b_84 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 84).take 1) [] = true := by decide +kernel
private theorem b_85 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 85).take 1) [] = true := by decide +kernel
private theorem b_86 : checkCellBothSlice inv128Val 13 8 8 ((chunk13.certs.drop 86).take 1) [] = true := by decide +kernel

theorem cellBoth_13_p03_ok : ∀ c ∈ (chunk13.certs.drop 58).take 29, CellCheckValid inv128Val 13 c ∧ CellSmoothedF1RoundedValid inv128Val 13 c :=
  (list_take_mem_split 58 14 15 (list_take_mem_split 58 7 7 (list_take_mem_split 58 3 4 (list_take_mem_split 58 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_58) (list_take_mem_split 59 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_59) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_60))) (list_take_mem_split 61 2 2 (list_take_mem_split 61 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_61) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_62)) (list_take_mem_split 63 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_63) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_64)))) (list_take_mem_split 65 3 4 (list_take_mem_split 65 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_65) (list_take_mem_split 66 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_66) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_67))) (list_take_mem_split 68 2 2 (list_take_mem_split 68 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_68) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_69)) (list_take_mem_split 70 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_70) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_71))))) (list_take_mem_split 72 7 8 (list_take_mem_split 72 3 4 (list_take_mem_split 72 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_72) (list_take_mem_split 73 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_73) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_74))) (list_take_mem_split 75 2 2 (list_take_mem_split 75 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_75) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_76)) (list_take_mem_split 77 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_77) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_78)))) (list_take_mem_split 79 4 4 (list_take_mem_split 79 2 2 (list_take_mem_split 79 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_79) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_80)) (list_take_mem_split 81 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_81) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_82))) (list_take_mem_split 83 2 2 (list_take_mem_split 83 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_83) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_84)) (list_take_mem_split 85 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_85) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_86))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
