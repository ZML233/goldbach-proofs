import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_0 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 0).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_1 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 1).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_2 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 2).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_3 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 3).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_4 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 4).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_5 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 5).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p01_ok : ∀ c ∈ (chunk18.certs.drop 0).take 6, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 0 3 3 (list_take_mem_split 0 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_0) (list_take_mem_split 1 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_1) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_2))) (list_take_mem_split 3 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_3) (list_take_mem_split 4 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_4) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_5))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
