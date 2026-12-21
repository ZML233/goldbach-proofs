import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk16

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_0 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 0).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_1 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 1).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_2 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 2).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_3 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 3).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_4 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 4).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_5 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 5).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_6 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 6).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_7 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 7).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_8 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 8).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_9 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 9).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_10 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 10).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_11 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 11).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_12 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 12).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_13 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 13).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_14 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 14).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_15 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 15).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_16 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 16).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_17 : checkCellBothSlice inv128Val 16 4 8 ((chunk16.certs.drop 17).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_18 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 18).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_19 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 19).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_20 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 20).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_21 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 21).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_22 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 22).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_23 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 23).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_24 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 24).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_25 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 25).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_26 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 26).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_27 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 27).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_28 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 28).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_29 : checkCellBothSlice inv128Val 16 4 2 ((chunk16.certs.drop 29).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_16_p01_ok : ∀ c ∈ (chunk16.certs.drop 0).take 30, CellCheckValid inv128Val 16 c ∧ CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 0 15 15 (list_take_mem_split 0 7 8 (list_take_mem_split 0 3 4 (list_take_mem_split 0 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_0) (list_take_mem_split 1 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_1) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_2))) (list_take_mem_split 3 2 2 (list_take_mem_split 3 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_3) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_4)) (list_take_mem_split 5 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_5) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_6)))) (list_take_mem_split 7 4 4 (list_take_mem_split 7 2 2 (list_take_mem_split 7 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_7) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_8)) (list_take_mem_split 9 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_9) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_10))) (list_take_mem_split 11 2 2 (list_take_mem_split 11 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_11) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_12)) (list_take_mem_split 13 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_13) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_14))))) (list_take_mem_split 15 7 8 (list_take_mem_split 15 3 4 (list_take_mem_split 15 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_15) (list_take_mem_split 16 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_16) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ b_17))) (list_take_mem_split 18 2 2 (list_take_mem_split 18 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_18) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_19)) (list_take_mem_split 20 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_20) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_21)))) (list_take_mem_split 22 4 4 (list_take_mem_split 22 2 2 (list_take_mem_split 22 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_22) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_23)) (list_take_mem_split 24 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_24) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_25))) (list_take_mem_split 26 2 2 (list_take_mem_split 26 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_26) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_27)) (list_take_mem_split 28 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_28) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ b_29))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
