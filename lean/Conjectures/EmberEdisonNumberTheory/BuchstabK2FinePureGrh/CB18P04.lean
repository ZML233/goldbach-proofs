import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_14 : checkCellBothSlice inv128Val 18 1 16 ((chunk18.certs.drop 14).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_15 : checkCellBothSlice inv128Val 18 1 16 ((chunk18.certs.drop 15).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_16 : checkCellBothSlice inv128Val 18 1 16 ((chunk18.certs.drop 16).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p04_ok : ∀ c ∈ (chunk18.certs.drop 14).take 3, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 14 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ b_14) (list_take_mem_split 15 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ b_15) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ b_16)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
