import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_33 : checkCellBothSlice inv128Val 18 2 16 ((chunk18.certs.drop 33).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_34 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 34).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_35 : checkCellBothSlice inv128Val 18 1 2 ((chunk18.certs.drop 35).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p15_ok : ∀ c ∈ (chunk18.certs.drop 33).take 3, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 33 1 2 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ b_33) (list_take_mem_split 34 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_34) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ b_35)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
