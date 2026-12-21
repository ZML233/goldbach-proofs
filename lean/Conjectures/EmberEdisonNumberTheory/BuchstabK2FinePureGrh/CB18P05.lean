import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_17 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 17).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_18 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 18).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_19 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 19).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_20 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 20).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p05_ok : ∀ c ∈ (chunk18.certs.drop 17).take 4, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 17 2 2 (list_take_mem_split 17 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_17) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_18)) (list_take_mem_split 19 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_19) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_20)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
