import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk15

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem b_0 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 0).take 1) [] = true := by decide +kernel
private theorem b_1 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 1).take 1) [] = true := by decide +kernel
private theorem b_2 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 2).take 1) [] = true := by decide +kernel
private theorem b_3 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 3).take 1) [] = true := by decide +kernel
private theorem b_4 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 4).take 1) [] = true := by decide +kernel
private theorem b_5 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 5).take 1) [] = true := by decide +kernel
private theorem b_6 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 6).take 1) [] = true := by decide +kernel
private theorem b_7 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 7).take 1) [] = true := by decide +kernel
private theorem b_8 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 8).take 1) [] = true := by decide +kernel
private theorem b_9 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 9).take 1) [] = true := by decide +kernel
private theorem b_10 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 10).take 1) [] = true := by decide +kernel
private theorem b_11 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 11).take 1) [] = true := by decide +kernel
private theorem b_12 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 12).take 1) [] = true := by decide +kernel
private theorem b_13 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 13).take 1) [] = true := by decide +kernel
private theorem b_14 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 14).take 1) [] = true := by decide +kernel
private theorem b_15 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 15).take 1) [] = true := by decide +kernel
private theorem b_16 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 16).take 1) [] = true := by decide +kernel
private theorem b_17 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 17).take 1) [] = true := by decide +kernel
private theorem b_18 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 18).take 1) [] = true := by decide +kernel
private theorem b_19 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 19).take 1) [] = true := by decide +kernel
private theorem b_20 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 20).take 1) [] = true := by decide +kernel
private theorem b_21 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 21).take 1) [] = true := by decide +kernel
private theorem b_22 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 22).take 1) [] = true := by decide +kernel
private theorem b_23 : checkCellBothSlice inv128Val 15 8 8 ((chunk15.certs.drop 23).take 1) [] = true := by decide +kernel

theorem cellBoth_15_p01_ok : ∀ c ∈ (chunk15.certs.drop 0).take 24, CellCheckValid inv128Val 15 c ∧ CellSmoothedF1RoundedValid inv128Val 15 c :=
  (list_take_mem_split 0 12 12 (list_take_mem_split 0 6 6 (list_take_mem_split 0 3 3 (list_take_mem_split 0 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_0) (list_take_mem_split 1 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_1) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_2))) (list_take_mem_split 3 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_3) (list_take_mem_split 4 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_4) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_5)))) (list_take_mem_split 6 3 3 (list_take_mem_split 6 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_6) (list_take_mem_split 7 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_7) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_8))) (list_take_mem_split 9 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_9) (list_take_mem_split 10 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_10) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_11))))) (list_take_mem_split 12 6 6 (list_take_mem_split 12 3 3 (list_take_mem_split 12 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_12) (list_take_mem_split 13 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_13) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_14))) (list_take_mem_split 15 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_15) (list_take_mem_split 16 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_16) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_17)))) (list_take_mem_split 18 3 3 (list_take_mem_split 18 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_18) (list_take_mem_split 19 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_19) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_20))) (list_take_mem_split 21 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_21) (list_take_mem_split 22 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_22) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ b_23))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
