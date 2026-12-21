import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_6 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 6).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_7 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 7).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_8 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 8).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_9 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 9).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_10 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 10).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_11 : checkCellBothSlice inv128Val 18 2 4 ((chunk18.certs.drop 11).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p02_ok : ∀ c ∈ (chunk18.certs.drop 6).take 6, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 6 3 3 (list_take_mem_split 6 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_6) (list_take_mem_split 7 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_7) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_8))) (list_take_mem_split 9 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_9) (list_take_mem_split 10 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_10) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ b_11))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
