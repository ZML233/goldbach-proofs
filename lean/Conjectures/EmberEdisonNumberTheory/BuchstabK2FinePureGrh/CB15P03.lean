import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem b_49 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 49).take 1) [] = true := by decide +kernel
private theorem b_50 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 50).take 1) [] = true := by decide +kernel
private theorem b_51 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 51).take 1) [] = true := by decide +kernel
private theorem b_52 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 52).take 1) [] = true := by decide +kernel
private theorem b_53 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 53).take 1) [] = true := by decide +kernel
private theorem b_54 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 54).take 1) [] = true := by decide +kernel
private theorem b_55 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 55).take 1) [] = true := by decide +kernel
private theorem b_56 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 56).take 1) [] = true := by decide +kernel
private theorem b_57 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 57).take 1) [] = true := by decide +kernel
private theorem b_58 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 58).take 1) [] = true := by decide +kernel
private theorem b_59 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 59).take 1) [] = true := by decide +kernel
private theorem b_60 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 60).take 1) [] = true := by decide +kernel
private theorem b_61 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 61).take 1) [] = true := by decide +kernel
private theorem b_62 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 62).take 1) [] = true := by decide +kernel
private theorem b_63 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 63).take 1) [] = true := by decide +kernel
private theorem b_64 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 64).take 1) [] = true := by decide +kernel
private theorem b_65 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 65).take 1) [] = true := by decide +kernel
private theorem b_66 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 66).take 1) [] = true := by decide +kernel
private theorem b_67 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 67).take 1) [] = true := by decide +kernel
private theorem b_68 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 68).take 1) [] = true := by decide +kernel
private theorem b_69 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 69).take 1) [] = true := by decide +kernel
private theorem b_70 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 70).take 1) [] = true := by decide +kernel
private theorem b_71 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 71).take 1) [] = true := by decide +kernel
private theorem b_72 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 72).take 1) [] = true := by decide +kernel
private theorem b_73 : checkCellBothSlice inv128Val 15 8 4 ((chunk15.certs.drop 73).take 1) [] = true := by decide +kernel

theorem cellBoth_15_p03_ok : ∀ c ∈ (chunk15.certs.drop 49).take 25, CellCheckValid inv128Val 15 c ∧ CellSmoothedF1RoundedValid inv128Val 15 c :=
  (list_take_mem_split 49 12 13 (list_take_mem_split 49 6 6 (list_take_mem_split 49 3 3 (list_take_mem_split 49 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_49) (list_take_mem_split 50 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_50) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_51))) (list_take_mem_split 52 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_52) (list_take_mem_split 53 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_53) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_54)))) (list_take_mem_split 55 3 3 (list_take_mem_split 55 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_55) (list_take_mem_split 56 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_56) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_57))) (list_take_mem_split 58 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_58) (list_take_mem_split 59 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_59) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_60))))) (list_take_mem_split 61 6 7 (list_take_mem_split 61 3 3 (list_take_mem_split 61 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_61) (list_take_mem_split 62 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_62) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_63))) (list_take_mem_split 64 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_64) (list_take_mem_split 65 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_65) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_66)))) (list_take_mem_split 67 3 4 (list_take_mem_split 67 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_67) (list_take_mem_split 68 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_68) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_69))) (list_take_mem_split 70 2 2 (list_take_mem_split 70 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_70) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_71)) (list_take_mem_split 72 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_72) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ b_73))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
