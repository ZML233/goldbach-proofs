import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_21 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 21).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_22 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 22).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_23 : checkCellBothSlice inv128Val 18 1 8 ((chunk18.certs.drop 23).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p06_ok : ∀ c ∈ (chunk18.certs.drop 21).take 3, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 21 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_21) (list_take_mem_split 22 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_22) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 7) ⟨128, rfl⟩ ⟨16, rfl⟩ b_23)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
