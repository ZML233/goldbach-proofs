import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.CellBothCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedEnvCerts.BuchstabSwitchingK2.FiniteSlabs.Certs_Chunk18

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

set_option maxRecDepth 200000 in
private theorem b_31 : checkCellBothSlice inv128Val 18 2 16 ((chunk18.certs.drop 31).take 1) [] = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem b_32 : checkCellBothSlice inv128Val 18 2 16 ((chunk18.certs.drop 32).take 1) [] = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem cellBoth_18_p14_ok : ∀ c ∈ (chunk18.certs.drop 31).take 2, CellCheckValid inv128Val 18 c ∧ CellSmoothedF1RoundedValid inv128Val 18 c :=
  (list_take_mem_split 31 1 1 (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ b_31) (checkCellBothSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ b_32))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
